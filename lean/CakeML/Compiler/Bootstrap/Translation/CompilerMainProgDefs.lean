import CakeML.Compiler.Repl.ReplInitTypesDefs
import CakeML.Compiler.Bootstrap.Translation.CompilerCommonProgLast
import CakeML.Compiler.Backend.Export
import CakeML.Translator.Monadic.MlMonadTranslator

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace compiler_mainProg
open HOL
open AstProg (DEC_TYPE)
open TextIOProof (add_stdo)
open addPrintVals (type_names)
open arm8_target (arm8_config)
open asm (asm_config)
open ast (Andalso App Arith Aw8alloc CharT Compare Con Dlet Equality Eval Explode FFI FromTo Fun Handle Ident If Implode IntLit IntT Leq Let Lit Locs Log Lt Mat Opapp Orelse Pany Pcon Pvar Raise StrLit Strcat Test W64 W8 Word8 WordT arith dec exp lop op opb pat prim_type test word_size)
open backend (compile_inc_progs_for_eval config)
open cmlParse (parse_prog)
open compiler (compile_main current_build_info_str help_string)
open compiler_common (find_str has_help_flag has_version_flag locs_to_string)
open compiler_commonProg (compiler_commonProg_env_48)
open fsFFI (IO_fs)
open fsFFIProps (fastForwardFD)
open infer (inf_env)
open inferProg (INFER_INF_ENV_TYPE)
open lexer_fun (lexer_fun)
open misc (app_list append)
open ml_prog (init_env merge_env write write_cons)
open ml_translator (LIST_TYPE NUM PAIR_TYPE)
open mlstring (concat explode implode mlstring strcat)
open peg (pegresult)
open printingProg (ADDPRINTVALS_TYPE_NAMES_TYPE)
open repl_init_types (repl_init_types)
open semanticPrimitives (Closure Conv Recclosure TypeStamp sem_env stamp v)
open tokens (token)
open x64_target (x64_config)

inductive compiler_host where | HostX64 | HostArm8
  deriving Inhabited

/- HOL4: host_config HostX64 = x64_config ∧ host_config HostArm8 = arm8_config -/
def host_config : compiler_host → asm_config
  | compiler_host.HostX64 => x64_config
  | compiler_host.HostArm8 => arm8_config

/- HOL4: ∀host cl. host_args host cl = if host = HostArm8 ∧ find_str «--target=» cl = NONE then «--target=arm8»::cl else cl -/
def host_args (host : compiler_host) (cl : List mlstring) : List mlstring :=
  if host = compiler_host.HostArm8 ∧ find_str (implode (lit "--target=")) cl = none then
    implode (lit "--target=arm8") :: cl
  else cl

/- HOL4: ∀host. compiler_for_eval host = compile_inc_progs_for_eval (host_config host) -/
def compiler_for_eval (host : compiler_host) : (Nat × Nat) × config × List dec → Option (config × mlstring × List (word (Fin 64))) :=
  compile_inc_progs_for_eval (host_config host)

/- HOL4: ∀n. bitmap_to_word64 n = n2w n -/
def bitmap_to_word64 (n : Nat) : word (Fin 64) := n2w n

/- HOL4: report_exn_dec =
  [Dlet (Locs (1,2) (3,23)) Pany
     (Let (SOME « v0») (App Opapp [Var (Short «!»); Var (Long «Repl» (Short «errorMessage»))])
        (Let NONE (App Opapp [Var (Long «TextIO» (Short «print»)); Var (Short « v0»)])
           (Let (SOME « v1») (App Opapp [Var (Short «!»); Var (Long «Repl» (Short «exn»))])
              (Let (SOME « v2») (App Opapp [Var (Short «pp_exn»); Var (Short « v1»)])
                 (Let NONE (App Opapp [Var (Short «print_pp»); Var (Short « v2»)])
                    (App Opapp [Var (Short «print»); Lit (StrLit «\n»)]))))))] -/
def report_exn_dec : List dec :=
  [Dlet (Locs (int_of_num 1, int_of_num 2) (int_of_num 3, int_of_num 23)) Pany
      (Let (some (implode (lit " v0")))
        (App Opapp
          [Ident («namespace».Short (implode (lit "!"))),
            Ident («namespace».Long (implode (lit "Repl")) («namespace».Short (implode (lit "errorMessage"))))])
        (Let none
          (App Opapp
            [Ident («namespace».Long (implode (lit "TextIO")) («namespace».Short (implode (lit "print")))),
              Ident («namespace».Short (implode (lit " v0")))])
          (Let (some (implode (lit " v1")))
            (App Opapp
              [Ident («namespace».Short (implode (lit "!"))),
                Ident («namespace».Long (implode (lit "Repl")) («namespace».Short (implode (lit "exn"))))])
            (Let (some (implode (lit " v2")))
              (App Opapp
                [Ident («namespace».Short (implode (lit "pp_exn"))), Ident («namespace».Short (implode (lit " v1")))])
              (Let none
                (App Opapp
                  [Ident («namespace».Short (implode (lit "print_pp"))),
                    Ident («namespace».Short (implode (lit " v2")))])
                (App Opapp [Ident («namespace».Short (implode (lit "print"))), Lit (StrLit (implode (lit "\n")))]))))))]

/- HOL4: report_error_dec =
  [Dlet (Locs (1,2) (1,47)) Pany
     (Let (SOME « v0») (App Opapp [Var (Short «!»); Var (Long «Repl» (Short «errorMessage»))])
        (App Opapp [Var (Long «TextIO» (Short «print»)); Var (Short « v0»)]))] -/
def report_error_dec : List dec :=
  [Dlet (Locs (int_of_num 1, int_of_num 2) (int_of_num 1, int_of_num 47)) Pany
      (Let (some (implode (lit " v0")))
        (App Opapp
          [Ident («namespace».Short (implode (lit "!"))),
            Ident («namespace».Long (implode (lit "Repl")) («namespace».Short (implode (lit "errorMessage"))))])
        (App Opapp
          [Ident («namespace».Long (implode (lit "TextIO")) («namespace».Short (implode (lit "print")))),
            Ident («namespace».Short (implode (lit " v0")))]))]

/- HOL4: ∀input.
    parse_cakeml_syntax input =
    case parse_prog (lexer_fun (explode input)) of
      Success v x v2 => INR x
    | Failure l v4 => INL («Parsing failed at » ^ locs_to_string input (SOME l)) -/
def parse_cakeml_syntax (input : mlstring) : mlstring ⊕ List dec :=
  match parse_prog (lexer_fun (explode input)) with
  | .Success _ x _ => Sum.inr x
  | .Failure l _ => Sum.inl (strcat (implode (lit "Parsing failed at ")) (locs_to_string input (some l)))

/- HOL4: ∀cl. boot_marker cl = if MEM «--candle» cl then «candle» else «» -/
def boot_marker (cl : List mlstring) : mlstring :=
  if MEM (implode (lit "--candle")) cl then implode (lit "candle") else implode []

/- HOL4: ∀cl. has_repl_flag cl ⇔ MEM «--repl» cl ∨ MEM «--candle» cl -/
/- HOL4: compiler_mainProg$repl_init_types_repl_init_types_po, introduced by its property alone (a Skolem function of the evaluation of one declaration). It is the identity: `Decls_FRONT_compiler_x64_prog` and `ml_prog.Decls_preserves_oracle` leave no other value. -/
def repl_init_types_repl_init_types_po (po : Nat → Nat → Prop) : Nat → Nat → Prop := po
def has_repl_flag (cl : List mlstring) : Prop :=
  MEM (implode (lit "--repl")) cl ∨ MEM (implode (lit "--candle")) cl

/- HOL4: ∀host cl inp fs.
    full_compile_host host cl inp fs =
    if has_help_flag cl then add_stdout fs help_string
    else if has_version_flag cl then add_stdout fs current_build_info_str
    else
      (let
         (out,err) = compile_main (host_args host cl) inp
       in
         add_stderr (add_stdout (fastForwardFD fs 0) (concat (append out))) err) -/
def full_compile_host (host : compiler_host) (cl : List mlstring) (inp : List char) (fs : IO_fs) : IO_fs :=
  if has_help_flag cl then add_stdo 1 (lit "stdout") fs help_string
  else
    if has_version_flag cl then add_stdo 1 (lit "stdout") fs current_build_info_str
    else
      let (out, err) := compile_main (host_args host cl) inp;
      add_stdo 2 (lit "stderr") (add_stdo 1 (lit "stdout") (fastForwardFD fs 0) (concat (append out))) err

/- HOL4: (∀v. COMPILER_MAINPROG_COMPILER_HOST_TYPE HostX64 v ⇔ v = Conv (SOME (TypeStamp «Hostx64» 187 0)) []) ∧
  ∀v. COMPILER_MAINPROG_COMPILER_HOST_TYPE HostArm8 v ⇔ v = Conv (SOME (TypeStamp «Hostarm8» 187 1)) [] -/
def COMPILER_MAINPROG_COMPILER_HOST_TYPE : compiler_host → semanticPrimitives.v → Prop
  | compiler_host.HostX64, v => v = Conv (some (TypeStamp (implode (lit "Hostx64")) 187 0)) []
  | compiler_host.HostArm8, v => v = Conv (some (TypeStamp (implode (lit "Hostarm8")) 187 1)) []

/- HOL4: compiler_mainProg_env =
  write_cons «Hostarm8» (0,TypeStamp «Hostarm8» 187 1)
    (write_cons «Hostx64» (0,TypeStamp «Hostx64» 187 0) compiler_commonProg_env_48) -/
def compiler_mainProg_env : sem_env v :=
  write_cons (implode (lit "Hostarm8")) (0, TypeStamp (implode (lit "Hostarm8")) 187 1)
    (write_cons (implode (lit "Hostx64")) (0, TypeStamp (implode (lit "Hostx64")) 187 0) compiler_commonProg_env_48)

/- HOL4: compiler_mainprog_host_args_v =
  Closure (merge_env compiler_mainProg_env init_env) «v2»
    (Fun «v1»
       (If
          (Log Andalso (App Equality [Var (Short «v2»); Con (SOME (Short «Hostarm8»)) []])
             (App Equality
                [App Opapp
                   [App Opapp [Var (Short «compiler_common_find_str»); Lit (StrLit «--target=»)]; Var (Short «v1»)];
                 Con (SOME (Short «None»)) []]))
          (Con (SOME (Short «::»)) [Lit (StrLit «--target=arm8»); Var (Short «v1»)]) (Var (Short «v1»)))) -/
def compiler_mainprog_host_args_v : v :=
  Closure (merge_env compiler_mainProg_env init_env) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (If
        (Log Andalso
          (App Equality
            [Ident («namespace».Short (implode (lit "v2"))),
              Con (some («namespace».Short (implode (lit "Hostarm8")))) []])
          (App Equality
            [App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "compiler_common_find_str"))),
                      Lit (StrLit (implode (lit "--target=")))],
                  Ident («namespace».Short (implode (lit "v1")))],
              Con (some («namespace».Short (implode (lit "None")))) []]))
        (Con (some («namespace».Short (implode (lit "::"))))
          [Lit (StrLit (implode (lit "--target=arm8"))), Ident («namespace».Short (implode (lit "v1")))])
        (Ident («namespace».Short (implode (lit "v1"))))))

/- HOL4: compiler_mainProg_env_0 = write «host_args» compiler_mainprog_host_args_v compiler_mainProg_env -/
def compiler_mainProg_env_0 : sem_env v :=
  write (implode (lit "host_args")) compiler_mainprog_host_args_v compiler_mainProg_env

/- HOL4: compiler_mainprog_bitmap_to_word64_v =
  Closure (merge_env compiler_mainProg_env_0 init_env) «v1» (App (FromTo IntT (WordT W64)) [Var (Short «v1»)]) -/
def compiler_mainprog_bitmap_to_word64_v : v :=
  Closure (merge_env compiler_mainProg_env_0 init_env) (implode (lit "v1"))
    (App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))])

/- HOL4: compiler_mainProg_env_1 =
  write «compiler_mainprog_bitmap_to_word64» compiler_mainprog_bitmap_to_word64_v compiler_mainProg_env_0 -/
def compiler_mainProg_env_1 : sem_env v :=
  write (implode (lit "compiler_mainprog_bitmap_to_word64")) compiler_mainprog_bitmap_to_word64_v
    compiler_mainProg_env_0

/- HOL4: word_to_word_full_compile_single_for_eval_v =
  Closure (merge_env compiler_mainProg_env_1 init_env) «v35»
    (Fun «v39»
       (Fun «v38»
          (Fun «v34»
             (Fun «v36»
                (Fun «v37»
                   (Let (SOME «v33») (Var (Short «v37»))
                      (Mat (Var (Short «v33»))
                         [(Pcon NONE [Pvar «v32»; Pvar «v31»],
                           App Opapp
                             [Mat (Var (Short «v32»))
                                [(Pcon NONE [Pvar «v30»; Pvar «v29»],
                                  Mat (Var (Short «v29»))
                                    [(Pcon NONE [Pvar «v28»; Pvar «v27»],
                                      Mat (Var (Short «v27»))
                                        [(Pcon NONE [Pvar «v26»; Pvar «v25»],
                                          Fun «v24»
                                            (Let (SOME «v23»)
                                               (App Opapp
                                                  [App Opapp
                                                     [Var (Long «from_wordProg» (Short «word_simp_compile_exp»));
                                                      Var (Short «v35»)]; Var (Short «v26»)])
                                               (Let (SOME «v22»)
                                                  (App (FFI «»)
                                                     [Lit (StrLit «finished: word_simp»);
                                                      App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                                                  (Let (SOME «v21»)
                                                     (App (Arith Add IntT)
                                                        [App Opapp
                                                           [App Opapp
                                                              [Var (Long «from_wordProg» (Short «wordlang_max_var»));
                                                               Var (Short «v35»)]; Var (Short «v23»)]; Lit (IntLit 1)])
                                                     (Let (SOME «v20»)
                                                        (App Opapp
                                                           [App Opapp
                                                              [App Opapp
                                                                 [App Opapp
                                                                    [Var
                                                                       (Long «from_wordProg»
                                                                          (Short «word_inst_inst_select»));
                                                                     Var (Short «v35»)]; Var (Short «v36»)];
                                                               Var (Short «v21»)]; Var (Short «v23»)])
                                                        (Let (SOME «v19»)
                                                           (App (FFI «»)
                                                              [Lit (StrLit «finished: word_inst»);
                                                               App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                                                           (Let (SOME «v18»)
                                                              (App Opapp
                                                                 [App Opapp
                                                                    [App Opapp
                                                                       [Var
                                                                          (Long «from_wordProg»
                                                                             (Short «word_alloc_full_ssa_cc_trans»));
                                                                        Var (Short «v35»)]; Var (Short «v28»)];
                                                                  Var (Short «v20»)])
                                                              (Let (SOME «v17»)
                                                                 (App (FFI «»)
                                                                    [Lit (StrLit «finished: word_ssa»);
                                                                     App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                                                                 (Let (SOME «v16»)
                                                                    (App Opapp
                                                                       [App Opapp
                                                                          [Var
                                                                             (Long «from_wordProg»
                                                                                (Short «word_alloc_remove_dead_prog»));
                                                                           Var (Short «v35»)]; Var (Short «v18»)])
                                                                    (Let (SOME «v15»)
                                                                       (App (FFI «»)
                                                                          [Lit
                                                                             (StrLit
                                                                                «finished: word_remove_dead after word_ssa»);
                                                                           App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                                                                       (Let (SOME «v14»)
                                                                          (App Opapp
                                                                             [Var
                                                                                (Long «from_wordProg»
                                                                                   (Short
                                                                                      «word_cse_word_common_subexp_elim»));
                                                                              Var (Short «v16»)])
                                                                          (Let (SOME «v13»)
                                                                             (App (FFI «»)
                                                                                [Lit (StrLit «finished: word_cse»);
                                                                                 App Aw8alloc
                                                                                   [Lit (IntLit 0); Lit (Word8 0w)]])
                                                                             (Let (SOME «v12»)
                                                                                (App Opapp
                                                                                   [Var
                                                                                      (Long «from_wordProg»
                                                                                         (Short «word_copy_copy_prop»));
                                                                                    Var (Short «v14»)])
                                                                                (Let (SOME «v11»)
                                                                                   (App (FFI «»)
                                                                                      [Lit
                                                                                         (StrLit «finished: word_copy»);
                                                                                       App Aw8alloc
                                                                                         [Lit (IntLit 0);
                                                                                          Lit (Word8 0w)]])
                                                                                   (Let (SOME «v10»)
                                                                                      (App Opapp
                                                                                         [App Opapp
                                                                                            [Var
                                                                                               (Long «from_wordProg»
                                                                                                  (Short
                                                                                                     «word_inst_three_to_two_reg_prog»));
                                                                                             Var (Short «v39»)];
                                                                                          Var (Short «v12»)])
                                                                                      (Let (SOME «v9»)
                                                                                         (App (FFI «»)
                                                                                            [Lit
                                                                                               (StrLit
                                                                                                  «finished: word_two_reg»);
                                                                                             App Aw8alloc
                                                                                               [Lit (IntLit 0);
                                                                                                Lit (Word8 0w)]])
                                                                                         (Let (SOME «v8»)
                                                                                            (App Opapp
                                                                                               [Var
                                                                                                  (Long «from_wordProg»
                                                                                                     (Short
                                                                                                        «word_unreach_remove_unreach»));
                                                                                                Var (Short «v10»)])
                                                                                            (Let (SOME «v7»)
                                                                                               (App (FFI «»)
                                                                                                  [Lit
                                                                                                     (StrLit
                                                                                                        «finished: word_unreach»);
                                                                                                   App Aw8alloc
                                                                                                     [Lit (IntLit 0);
                                                                                                      Lit (Word8 0w)]])
                                                                                               (Let (SOME «v6»)
                                                                                                  (App Opapp
                                                                                                     [App Opapp
                                                                                                        [Var
                                                                                                           (Long
                                                                                                              «from_wordProg»
                                                                                                              (Short
                                                                                                                 «word_alloc_remove_dead_prog»));
                                                                                                         Var
                                                                                                           (Short «v35»)];
                                                                                                      Var (Short «v8»)])
                                                                                                  (Let (SOME «v5»)
                                                                                                     (App (FFI «»)
                                                                                                        [Lit
                                                                                                           (StrLit
                                                                                                              «finished: word_remove_dead»);
                                                                                                         App Aw8alloc
                                                                                                           [Lit
                                                                                                              (IntLit 0);
                                                                                                            Lit
                                                                                                              (Word8 0w)]])
                                                                                                     (Let (SOME «v4»)
                                                                                                        (App Opapp
                                                                                                           [App Opapp
                                                                                                              [App Opapp
                                                                                                                 [App
                                                                                                                    Opapp
                                                                                                                    [App
                                                                                                                       Opapp
                                                                                                                       [App
                                                                                                                          Opapp
                                                                                                                          [App
                                                                                                                             Opapp
                                                                                                                             [Var
                                                                                                                                (Long
                                                                                                                                   «from_wordProg»
                                                                                                                                   (Short
                                                                                                                                      «word_alloc_word_alloc»));
                                                                                                                              Var
                                                                                                                                (Short
                                                                                                                                   «v35»)];
                                                                                                                           Var
                                                                                                                             (Short
                                                                                                                                «v30»)];
                                                                                                                        Var
                                                                                                                          (Short
                                                                                                                             «v36»)];
                                                                                                                     Var
                                                                                                                       (Short
                                                                                                                          «v34»)];
                                                                                                                  Var
                                                                                                                    (Short
                                                                                                                       «v38»)];
                                                                                                               Var
                                                                                                                 (Short
                                                                                                                    «v6»)];
                                                                                                            Var
                                                                                                              (Short
                                                                                                                 «v24»)])
                                                                                                        (Let (SOME «v3»)
                                                                                                           (App (FFI «»)
                                                                                                              [Lit
                                                                                                                 (StrLit
                                                                                                                    «finished: word_alloc»);
                                                                                                               App
                                                                                                                 Aw8alloc
                                                                                                                 [Lit
                                                                                                                    (IntLit
                                                                                                                       0);
                                                                                                                  Lit
                                                                                                                    (Word8
                                                                                                                       0w)]])
                                                                                                           (Let
                                                                                                              (SOME «v2»)
                                                                                                              (App Opapp
                                                                                                                 [Var
                                                                                                                    (Long
                                                                                                                       «from_wordProg»
                                                                                                                       (Short
                                                                                                                          «word_remove_remove_must_terminate»));
                                                                                                                  Var
                                                                                                                    (Short
                                                                                                                       «v4»)])
                                                                                                              (Let
                                                                                                                 (SOME
                                                                                                                    «v1»)
                                                                                                                 (App
                                                                                                                    (FFI
                                                                                                                       «»)
                                                                                                                    [Lit
                                                                                                                       (StrLit
                                                                                                                          «finished: word_remove»);
                                                                                                                     App
                                                                                                                       Aw8alloc
                                                                                                                       [Lit
                                                                                                                          (IntLit
                                                                                                                             0);
                                                                                                                        Lit
                                                                                                                          (Word8
                                                                                                                             0w)]])
                                                                                                                 (Con
                                                                                                                    NONE
                                                                                                                    [Var
                                                                                                                       (Short
                                                                                                                          «v30»);
                                                                                                                     Con
                                                                                                                       NONE
                                                                                                                       [Var
                                                                                                                          (Short
                                                                                                                             «v28»);
                                                                                                                        Con
                                                                                                                          NONE
                                                                                                                          [Var
                                                                                                                             (Short
                                                                                                                                «v2»);
                                                                                                                           Var
                                                                                                                             (Short
                                                                                                                                «v25»)]]])))))))))))))))))))))))))])])];
                              Var (Short «v31»)])]))))))) -/
def word_to_word_full_compile_single_for_eval_v : v :=
  Closure (merge_env compiler_mainProg_env_1 init_env) (implode (lit "v35"))
    (Fun (implode (lit "v39"))
      (Fun (implode (lit "v38"))
        (Fun (implode (lit "v34"))
          (Fun (implode (lit "v36"))
            (Fun (implode (lit "v37"))
              (Let (some (implode (lit "v33"))) (Ident («namespace».Short (implode (lit "v37"))))
                (Mat (Ident («namespace».Short (implode (lit "v33"))))
                  [(Pcon none [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                      App Opapp
                        [Mat (Ident («namespace».Short (implode (lit "v32"))))
                            [(Pcon none [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
                                Mat (Ident («namespace».Short (implode (lit "v29"))))
                                  [(Pcon none [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
                                      Mat (Ident («namespace».Short (implode (lit "v27"))))
                                        [(Pcon none [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                                            Fun (implode (lit "v24"))
                                              (Let (some (implode (lit "v23")))
                                                (App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "from_wordProg"))
                                                            («namespace».Short
                                                              (implode (lit "word_simp_compile_exp")))),
                                                        Ident («namespace».Short (implode (lit "v35")))],
                                                    Ident («namespace».Short (implode (lit "v26")))])
                                                (Let (some (implode (lit "v22")))
                                                  (App (FFI (implode []))
                                                    [Lit (StrLit (implode (lit "finished: word_simp"))),
                                                      App Aw8alloc [Lit (IntLit (int_of_num 0)), Lit (Word8 (n2w 0))]])
                                                  (Let (some (implode (lit "v21")))
                                                    (App (Arith ast.Add IntT)
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                                    («namespace».Short
                                                                      (implode (lit "wordlang_max_var")))),
                                                                Ident («namespace».Short (implode (lit "v35")))],
                                                            Ident («namespace».Short (implode (lit "v23")))],
                                                        Lit (IntLit (int_of_num 1))])
                                                    (Let (some (implode (lit "v20")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Long
                                                                          (implode (lit "from_wordProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "word_inst_inst_select")))),
                                                                      Ident («namespace».Short (implode (lit "v35")))],
                                                                  Ident («namespace».Short (implode (lit "v36")))],
                                                              Ident («namespace».Short (implode (lit "v21")))],
                                                          Ident («namespace».Short (implode (lit "v23")))])
                                                      (Let (some (implode (lit "v19")))
                                                        (App (FFI (implode []))
                                                          [Lit (StrLit (implode (lit "finished: word_inst"))),
                                                            App Aw8alloc
                                                              [Lit (IntLit (int_of_num 0)), Lit (Word8 (n2w 0))]])
                                                        (Let (some (implode (lit "v18")))
                                                          (App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Long
                                                                          (implode (lit "from_wordProg"))
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit "word_alloc_full_ssa_cc_trans")))),
                                                                      Ident («namespace».Short (implode (lit "v35")))],
                                                                  Ident («namespace».Short (implode (lit "v28")))],
                                                              Ident («namespace».Short (implode (lit "v20")))])
                                                          (Let (some (implode (lit "v17")))
                                                            (App (FFI (implode []))
                                                              [Lit (StrLit (implode (lit "finished: word_ssa"))),
                                                                App Aw8alloc
                                                                  [Lit (IntLit (int_of_num 0)), Lit (Word8 (n2w 0))]])
                                                            (Let (some (implode (lit "v16")))
                                                              (App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Long
                                                                          (implode (lit "from_wordProg"))
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit "word_alloc_remove_dead_prog")))),
                                                                      Ident («namespace».Short (implode (lit "v35")))],
                                                                  Ident («namespace».Short (implode (lit "v18")))])
                                                              (Let (some (implode (lit "v15")))
                                                                (App (FFI (implode []))
                                                                  [Lit
                                                                      (StrLit
                                                                        (implode
                                                                          (lit
                                                                            "finished: word_remove_dead after word_ssa"))),
                                                                    App Aw8alloc
                                                                      [Lit (IntLit (int_of_num 0)),
                                                                        Lit (Word8 (n2w 0))]])
                                                                (Let (some (implode (lit "v14")))
                                                                  (App Opapp
                                                                    [Ident
                                                                        («namespace».Long
                                                                          (implode (lit "from_wordProg"))
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit
                                                                                "word_cse_word_common_subexp_elim")))),
                                                                      Ident («namespace».Short (implode (lit "v16")))])
                                                                  (Let (some (implode (lit "v13")))
                                                                    (App (FFI (implode []))
                                                                      [Lit
                                                                          (StrLit (implode (lit "finished: word_cse"))),
                                                                        App Aw8alloc
                                                                          [Lit (IntLit (int_of_num 0)),
                                                                            Lit (Word8 (n2w 0))]])
                                                                    (Let (some (implode (lit "v12")))
                                                                      (App Opapp
                                                                        [Ident
                                                                            («namespace».Long
                                                                              (implode (lit "from_wordProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "word_copy_copy_prop")))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v14")))])
                                                                      (Let (some (implode (lit "v11")))
                                                                        (App (FFI (implode []))
                                                                          [Lit
                                                                              (StrLit
                                                                                (implode (lit "finished: word_copy"))),
                                                                            App Aw8alloc
                                                                              [Lit (IntLit (int_of_num 0)),
                                                                                Lit (Word8 (n2w 0))]])
                                                                        (Let (some (implode (lit "v10")))
                                                                          (App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Long
                                                                                      (implode (lit "from_wordProg"))
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "word_inst_three_to_two_reg_prog")))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v39")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v12")))])
                                                                          (Let (some (implode (lit "v9")))
                                                                            (App (FFI (implode []))
                                                                              [Lit
                                                                                  (StrLit
                                                                                    (implode
                                                                                      (lit "finished: word_two_reg"))),
                                                                                App Aw8alloc
                                                                                  [Lit (IntLit (int_of_num 0)),
                                                                                    Lit (Word8 (n2w 0))]])
                                                                            (Let (some (implode (lit "v8")))
                                                                              (App Opapp
                                                                                [Ident
                                                                                    («namespace».Long
                                                                                      (implode (lit "from_wordProg"))
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "word_unreach_remove_unreach")))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v10")))])
                                                                              (Let (some (implode (lit "v7")))
                                                                                (App (FFI (implode []))
                                                                                  [Lit
                                                                                      (StrLit
                                                                                        (implode
                                                                                          (lit
                                                                                            "finished: word_unreach"))),
                                                                                    App Aw8alloc
                                                                                      [Lit (IntLit (int_of_num 0)),
                                                                                        Lit (Word8 (n2w 0))]])
                                                                                (Let (some (implode (lit "v6")))
                                                                                  (App Opapp
                                                                                    [App Opapp
                                                                                        [Ident
                                                                                            («namespace».Long
                                                                                              (implode
                                                                                                (lit "from_wordProg"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "word_alloc_remove_dead_prog")))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v35")))],
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v8")))])
                                                                                  (Let (some (implode (lit "v5")))
                                                                                    (App (FFI (implode []))
                                                                                      [Lit
                                                                                          (StrLit
                                                                                            (implode
                                                                                              (lit
                                                                                                "finished: word_remove_dead"))),
                                                                                        App Aw8alloc
                                                                                          [Lit (IntLit (int_of_num 0)),
                                                                                            Lit (Word8 (n2w 0))]])
                                                                                    (Let (some (implode (lit "v4")))
                                                                                      (App Opapp
                                                                                        [App Opapp
                                                                                            [App Opapp
                                                                                                [App Opapp
                                                                                                    [App Opapp
                                                                                                        [App Opapp
                                                                                                            [App Opapp
                                                                                                                [Ident
                                                                                                                    («namespace».Long
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "from_wordProg"))
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "word_alloc_word_alloc")))),
                                                                                                                  Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v35")))],
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v30")))],
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v36")))],
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v34")))],
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v38")))],
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v6")))],
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v24")))])
                                                                                      (Let (some (implode (lit "v3")))
                                                                                        (App (FFI (implode []))
                                                                                          [Lit
                                                                                              (StrLit
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "finished: word_alloc"))),
                                                                                            App Aw8alloc
                                                                                              [Lit
                                                                                                  (IntLit
                                                                                                    (int_of_num 0)),
                                                                                                Lit (Word8 (n2w 0))]])
                                                                                        (Let (some (implode (lit "v2")))
                                                                                          (App Opapp
                                                                                            [Ident
                                                                                                («namespace».Long
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "from_wordProg"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "word_remove_remove_must_terminate")))),
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v4")))])
                                                                                          (Let
                                                                                            (some (implode (lit "v1")))
                                                                                            (App (FFI (implode []))
                                                                                              [Lit
                                                                                                  (StrLit
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "finished: word_remove"))),
                                                                                                App Aw8alloc
                                                                                                  [Lit
                                                                                                      (IntLit
                                                                                                        (int_of_num 0)),
                                                                                                    Lit
                                                                                                      (Word8 (n2w 0))]])
                                                                                            (Con none
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v30"))),
                                                                                                Con none
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v28"))),
                                                                                                    Con none
                                                                                                      [Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v2"))),
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v25")))]]])))))))))))))))))))))))))])])],
                          Ident («namespace».Short (implode (lit "v31")))])])))))))

/- HOL4: compiler_mainProg_env_2 =
  write «word_to_word_full_compile_single_for_eval» word_to_word_full_compile_single_for_eval_v compiler_mainProg_env_1 -/
def compiler_mainProg_env_2 : sem_env v :=
  write (implode (lit "word_to_word_full_compile_single_for_eval")) word_to_word_full_compile_single_for_eval_v
    compiler_mainProg_env_1

/- HOL4: semanticprimitives_ws_to_chars_v =
  Recclosure (merge_env compiler_mainProg_env_2 init_env)
    [(«semanticprimitives_ws_to_chars»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App (FromTo IntT CharT) [App (FromTo (WordT W8) IntT) [Var (Short «v2»)]];
             App Opapp [Var (Short «semanticprimitives_ws_to_chars»); Var (Short «v1»)]])])]
    «semanticprimitives_ws_to_chars» -/
def semanticprimitives_ws_to_chars_v : v :=
  Recclosure (merge_env compiler_mainProg_env_2 init_env)
    [(implode (lit "semanticprimitives_ws_to_chars"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [App (FromTo IntT CharT)
                    [App (FromTo (WordT W8) IntT) [Ident («namespace».Short (implode (lit "v2")))]],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "semanticprimitives_ws_to_chars"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "semanticprimitives_ws_to_chars"))

/- HOL4: compiler_mainProg_env_3 =
  write «semanticprimitives_ws_to_chars» semanticprimitives_ws_to_chars_v compiler_mainProg_env_2 -/
def compiler_mainProg_env_3 : sem_env v :=
  write (implode (lit "semanticprimitives_ws_to_chars")) semanticprimitives_ws_to_chars_v compiler_mainProg_env_2

/- HOL4: <pretty text omitted: 111109 term nodes> -/
def compiler_mainprog_compiler_for_eval_v : v :=
  Closure (merge_env compiler_mainProg_env_3 init_env) (implode (lit "v102"))
    (Fun (implode (lit "v101"))
      (Mat (Ident («namespace».Short (implode (lit "v102"))))
        [(Pcon (some («namespace».Short (implode (lit "Hostx64")))) [],
            Mat (Ident («namespace».Short (implode (lit "v101"))))
              [(Pcon none [Pvar (implode (lit "v50")), Pvar (implode (lit "v49"))],
                  Mat (Ident («namespace».Short (implode (lit "v49"))))
                    [(Pcon none [Pvar (implode (lit "v48")), Pvar (implode (lit "v47"))],
                        Let (some (implode (lit "v46")))
                          (App Opapp
                            [Ident
                                («namespace».Long (implode (lit "from_cakeProg"))
                                  («namespace».Short (implode (lit "source_eval_init_inc_compile_decs")))),
                              Ident («namespace».Short (implode (lit "v47")))])
                          (Let (some (implode (lit "v45")))
                            (App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "from_cakeProg"))
                                    («namespace».Short (implode (lit "source_to_source_inc_compile")))),
                                Ident («namespace».Short (implode (lit "v46")))])
                            (Let (some (implode (lit "v44")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "from_cakeProg"))
                                              («namespace».Short (implode (lit "source_to_flat_inc_compile")))),
                                          Ident («namespace».Short (implode (lit "v50")))],
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short
                                                (implode (lit "backend_recordtypeconfigseldefsource_conf")))),
                                          Ident («namespace».Short (implode (lit "v48")))]],
                                  Ident («namespace».Short (implode (lit "v45")))])
                              (Mat (Ident («namespace».Short (implode (lit "v44"))))
                                [(Pcon none [Pvar (implode (lit "v43")), Pvar (implode (lit "v42"))],
                                    Let (some (implode (lit "v41")))
                                      (App (FFI (implode []))
                                        [Lit (StrLit (implode (lit "finished: source_to_flat"))),
                                          App Aw8alloc [Lit (IntLit (int_of_num 0)), Lit (Word8 (n2w 0))]])
                                      (Let (some (implode (lit "v40")))
                                        (App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "from_labProg"))
                                                    («namespace».Short
                                                      (implode
                                                        (lit "backend_recordtypeconfigseldefsource_conf_fupd")))),
                                                App Opapp
                                                  [Ident («namespace».Short (implode (lit "const"))),
                                                    Ident («namespace».Short (implode (lit "v43")))]],
                                            Ident («namespace».Short (implode (lit "v48")))])
                                        (Let (some (implode (lit "v39")))
                                          (App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "from_flatProg"))
                                                  («namespace».Short (implode (lit "flat_to_clos_inc_compile_decs")))),
                                              Ident («namespace».Short (implode (lit "v42")))])
                                          (Let (some (implode (lit "v38")))
                                            (App (FFI (implode []))
                                              [Lit (StrLit (implode (lit "finished: flat_to_clos"))),
                                                App Aw8alloc [Lit (IntLit (int_of_num 0)), Lit (Word8 (n2w 0))]])
                                            (Let (some (implode (lit "v37")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "from_closProg"))
                                                          («namespace».Short
                                                            (implode (lit "clos_to_bvl_clos_to_bvl_compile_inc")))),
                                                      App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "from_labProg"))
                                                              («namespace».Short
                                                                (implode
                                                                  (lit "backend_recordtypeconfigseldefclos_conf")))),
                                                          Ident («namespace».Short (implode (lit "v40")))]],
                                                  Ident («namespace».Short (implode (lit "v39")))])
                                              (Mat (Ident («namespace».Short (implode (lit "v37"))))
                                                [(Pcon none [Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                                                    Let (some (implode (lit "v34")))
                                                      (App (FFI (implode []))
                                                        [Lit (StrLit (implode (lit "finished: clos_to_bvl"))),
                                                          App Aw8alloc
                                                            [Lit (IntLit (int_of_num 0)), Lit (Word8 (n2w 0))]])
                                                      (Let (some (implode (lit "v33")))
                                                        (App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "from_labProg"))
                                                                    («namespace».Short
                                                                      (implode
                                                                        (lit
                                                                          "backend_recordtypeconfigseldefclos_conf_fupd")))),
                                                                App Opapp
                                                                  [Ident («namespace».Short (implode (lit "const"))),
                                                                    Ident («namespace».Short (implode (lit "v36")))]],
                                                            Ident («namespace».Short (implode (lit "v40")))])
                                                        (Let (some (implode (lit "v32")))
                                                          (App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "from_bvlProg"))
                                                                      («namespace».Short
                                                                        (implode
                                                                          (lit
                                                                            "bvl_to_bvi_bvl_to_bvi_compile_inc_all")))),
                                                                  App Opapp
                                                                    [Ident
                                                                        («namespace».Long (implode (lit "from_labProg"))
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit
                                                                                "backend_recordtypeconfigseldefbvl_conf")))),
                                                                      Ident («namespace».Short (implode (lit "v33")))]],
                                                              Ident («namespace».Short (implode (lit "v35")))])
                                                          (Mat (Ident («namespace».Short (implode (lit "v32"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v31")),
                                                                    Pvar (implode (lit "v30"))],
                                                                Let (some (implode (lit "v29")))
                                                                  (App (FFI (implode []))
                                                                    [Lit
                                                                        (StrLit (implode (lit "finished: bvl_to_bvi"))),
                                                                      App Aw8alloc
                                                                        [Lit (IntLit (int_of_num 0)),
                                                                          Lit (Word8 (n2w 0))]])
                                                                  (Let (some (implode (lit "v28")))
                                                                    (App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Long
                                                                                (implode (lit "from_labProg"))
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit
                                                                                      "backend_recordtypeconfigseldefbvl_conf_fupd")))),
                                                                            App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "const"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v31")))]],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v33")))])
                                                                    (Let (some (implode (lit "v27")))
                                                                      (App Opapp
                                                                        [Ident
                                                                            («namespace».Long
                                                                              (implode (lit "from_bviProg"))
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit "bvi_to_data_compile_prog")))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v30")))])
                                                                      (Let (some (implode (lit "v26")))
                                                                        (App (FFI (implode []))
                                                                          [Lit
                                                                              (StrLit
                                                                                (implode
                                                                                  (lit "finished: bvi_to_data"))),
                                                                            App Aw8alloc
                                                                              [Lit (IntLit (int_of_num 0)),
                                                                                Lit (Word8 (n2w 0))]])
                                                                        (Let (some (implode (lit "v25")))
                                                                          (App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Long
                                                                                      (implode (lit "from_labProg"))
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "data_to_word_recordtypeconfigseldefhas_fp_ops_fupd")))),
                                                                                  App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "const"))),
                                                                                      App (Test (Compare Leq) IntT)
                                                                                        [Lit (IntLit (int_of_num 0)),
                                                                                          Lit
                                                                                            (IntLit (int_of_num 0))]]],
                                                                              App Opapp
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Long
                                                                                          (implode (lit "from_labProg"))
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit
                                                                                                "data_to_word_recordtypeconfigseldefhas_fp_tern_fupd")))),
                                                                                      App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "const"))),
                                                                                          App (Test (Compare Lt) IntT)
                                                                                            [Lit
                                                                                                (IntLit (int_of_num 0)),
                                                                                              Lit
                                                                                                (IntLit
                                                                                                  (int_of_num 0))]]],
                                                                                  App Opapp
                                                                                    [Ident
                                                                                        («namespace».Long
                                                                                          (implode (lit "from_labProg"))
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit
                                                                                                "backend_recordtypeconfigseldefdata_conf")))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v28")))]]])
                                                                          (Let (some (implode (lit "v24")))
                                                                            (App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Long
                                                                                        (implode (lit "List"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "map")))),
                                                                                    App Opapp
                                                                                      [Ident
                                                                                          («namespace».Long
                                                                                            (implode
                                                                                              (lit "from_dataProg"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit
                                                                                                  "data_to_word_compile_part")))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v25")))]],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v27")))])
                                                                            (Let (some (implode (lit "v23")))
                                                                              (Lit (IntLit (int_of_num 9)))
                                                                              (Let (some (implode (lit "v21")))
                                                                                (App Opapp
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Long
                                                                                            (implode (lit "List"))
                                                                                            («namespace».Short
                                                                                              (implode (lit "map")))),
                                                                                        Fun (implode (lit "v22"))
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
                                                                                                                          "word_to_word_full_compile_single_for_eval"))),
                                                                                                                  App
                                                                                                                    Opapp
                                                                                                                    [Ident
                                                                                                                        («namespace».Long
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "from_labProg"))
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "asm_arch_width_bits")))),
                                                                                                                      Con
                                                                                                                        (some
                                                                                                                          («namespace».Long
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "from_labProg"))
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "Arch64")))))
                                                                                                                        []]],
                                                                                                              App
                                                                                                                (Test
                                                                                                                  (Compare
                                                                                                                    Leq)
                                                                                                                  IntT)
                                                                                                                [Lit
                                                                                                                    (IntLit
                                                                                                                      (int_of_num
                                                                                                                        0)),
                                                                                                                  Lit
                                                                                                                    (IntLit
                                                                                                                      (int_of_num
                                                                                                                        0))]],
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v23")))],
                                                                                                      App Opapp
                                                                                                        [Ident
                                                                                                            («namespace».Long
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "from_labProg"))
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "word_to_word_recordtypeconfigseldefreg_alg")))),
                                                                                                          App Opapp
                                                                                                            [Ident
                                                                                                                («namespace».Long
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "from_labProg"))
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "backend_recordtypeconfigseldefword_to_word_conf")))),
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v28")))]]],
                                                                                                  Ident
                                                                                                    («namespace».Long
                                                                                                      (implode
                                                                                                        (lit "x64Prog"))
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "x64_config"))))],
                                                                                              Con none
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v22"))),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "None"))))
                                                                                                    []]])],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v24")))])
                                                                                (Let (some (implode (lit "v20")))
                                                                                  (App (FFI (implode []))
                                                                                    [Lit
                                                                                        (StrLit
                                                                                          (implode
                                                                                            (lit
                                                                                              "finished: data_to_word"))),
                                                                                      App Aw8alloc
                                                                                        [Lit (IntLit (int_of_num 0)),
                                                                                          Lit (Word8 (n2w 0))]])
                                                                                  (Let (some (implode (lit "v19")))
                                                                                    (App Opapp
                                                                                      [Ident
                                                                                          («namespace».Long
                                                                                            (implode
                                                                                              (lit "from_labProg"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit
                                                                                                  "word_to_stack_recordtypeconfigseldefbitmaps_length")))),
                                                                                        App Opapp
                                                                                          [Ident
                                                                                              («namespace».Long
                                                                                                (implode
                                                                                                  (lit "from_labProg"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "backend_recordtypeconfigseldefword_conf")))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "v28")))]])
                                                                                    (Let (some (implode (lit "v18")))
                                                                                      (App Opapp
                                                                                        [App Opapp
                                                                                            [App Opapp
                                                                                                [App Opapp
                                                                                                    [App Opapp
                                                                                                        [Ident
                                                                                                            («namespace».Long
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "from_wordProg"))
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "word_to_stack_compile_word_to_stack")))),
                                                                                                          Ident
                                                                                                            («namespace».Long
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "x64Prog"))
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "x64_config"))))],
                                                                                                      App Opapp
                                                                                                        [Ident
                                                                                                            («namespace».Long
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "from_labProg"))
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "stack_to_lab_recordtypeconfigseldefperf_calls")))),
                                                                                                          App Opapp
                                                                                                            [Ident
                                                                                                                («namespace».Long
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "from_labProg"))
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "backend_recordtypeconfigseldefstack_conf")))),
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v28")))]]],
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v23")))],
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v21")))],
                                                                                          Con none
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Nil"))))
                                                                                                [],
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v19")))]])
                                                                                      (Mat
                                                                                        (Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v18"))))
                                                                                        [(Pcon none
                                                                                              [Pvar
                                                                                                  (implode (lit "v17")),
                                                                                                Pvar
                                                                                                  (implode
                                                                                                    (lit "v16"))],
                                                                                            Mat
                                                                                              (Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v16"))))
                                                                                              [(Pcon none
                                                                                                    [Pvar
                                                                                                        (implode
                                                                                                          (lit "v15")),
                                                                                                      Pvar
                                                                                                        (implode
                                                                                                          (lit "v14"))],
                                                                                                  Let
                                                                                                    (some
                                                                                                      (implode
                                                                                                        (lit "v13")))
                                                                                                    (App
                                                                                                      (FFI (implode []))
                                                                                                      [Lit
                                                                                                          (StrLit
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "finished: word_to_stack"))),
                                                                                                        App Aw8alloc
                                                                                                          [Lit
                                                                                                              (IntLit
                                                                                                                (int_of_num
                                                                                                                  0)),
                                                                                                            Lit
                                                                                                              (Word8
                                                                                                                (n2w
                                                                                                                  0))]])
                                                                                                    (Let
                                                                                                      (some
                                                                                                        (implode
                                                                                                          (lit "v12")))
                                                                                                      (App Opapp
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "append"))),
                                                                                                          App Opapp
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "fst"))),
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v14")))]])
                                                                                                      (Let
                                                                                                        (some
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v11")))
                                                                                                        (App Opapp
                                                                                                          [App Opapp
                                                                                                              [Ident
                                                                                                                  («namespace».Long
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "from_labProg"))
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "backend_recordtypeconfigseldefword_conf_fupd")))),
                                                                                                                App
                                                                                                                  Opapp
                                                                                                                  [Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "const"))),
                                                                                                                    App
                                                                                                                      Opapp
                                                                                                                      [App
                                                                                                                          Opapp
                                                                                                                          [Ident
                                                                                                                              («namespace».Long
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "from_labProg"))
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "word_to_stack_recordtypeconfigseldefbitmaps_length_fupd")))),
                                                                                                                            App
                                                                                                                              Opapp
                                                                                                                              [Ident
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "const"))),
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
                                                                                                                                            "v14")))]]],
                                                                                                                        App
                                                                                                                          Opapp
                                                                                                                          [Ident
                                                                                                                              («namespace».Long
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "from_labProg"))
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "backend_recordtypeconfigseldefword_conf")))),
                                                                                                                            Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "v28")))]]]],
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v28")))])
                                                                                                        (Let
                                                                                                          (some
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v10")))
                                                                                                          (Lit
                                                                                                            (IntLit
                                                                                                              (int_of_num
                                                                                                                11)))
                                                                                                          (Let
                                                                                                            (some
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v9")))
                                                                                                            (App Opapp
                                                                                                              [App Opapp
                                                                                                                  [App
                                                                                                                      Opapp
                                                                                                                      [App
                                                                                                                          Opapp
                                                                                                                          [App
                                                                                                                              Opapp
                                                                                                                              [App
                                                                                                                                  Opapp
                                                                                                                                  [Ident
                                                                                                                                      («namespace».Long
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "from_stackProg"))
                                                                                                                                        («namespace».Short
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "stack_to_lab_compile_no_stubs")))),
                                                                                                                                    Con
                                                                                                                                      (some
                                                                                                                                        («namespace».Long
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "from_labProg"))
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "Arch64")))))
                                                                                                                                      []],
                                                                                                                                App
                                                                                                                                  Opapp
                                                                                                                                  [Ident
                                                                                                                                      («namespace».Long
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "from_labProg"))
                                                                                                                                        («namespace».Short
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "stack_to_lab_recordtypeconfigseldefreg_names")))),
                                                                                                                                    App
                                                                                                                                      Opapp
                                                                                                                                      [Ident
                                                                                                                                          («namespace».Long
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "from_labProg"))
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "backend_recordtypeconfigseldefstack_conf")))),
                                                                                                                                        Ident
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "v11")))]]],
                                                                                                                            App
                                                                                                                              Opapp
                                                                                                                              [Ident
                                                                                                                                  («namespace».Long
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "from_labProg"))
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "stack_to_lab_recordtypeconfigseldefjump")))),
                                                                                                                                App
                                                                                                                                  Opapp
                                                                                                                                  [Ident
                                                                                                                                      («namespace».Long
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "from_labProg"))
                                                                                                                                        («namespace».Short
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "backend_recordtypeconfigseldefstack_conf")))),
                                                                                                                                    Ident
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "v11")))]]],
                                                                                                                        Con
                                                                                                                          none
                                                                                                                          [Lit
                                                                                                                              (IntLit
                                                                                                                                (-int_of_num
                                                                                                                                    2147483648)),
                                                                                                                            Lit
                                                                                                                              (IntLit
                                                                                                                                (int_of_num
                                                                                                                                  2147483647))]],
                                                                                                                    Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v10")))],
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
                                                                                                                (FFI
                                                                                                                  (implode
                                                                                                                    []))
                                                                                                                [Lit
                                                                                                                    (StrLit
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "finished: stack_to_lab"))),
                                                                                                                  App
                                                                                                                    Aw8alloc
                                                                                                                    [Lit
                                                                                                                        (IntLit
                                                                                                                          (int_of_num
                                                                                                                            0)),
                                                                                                                      Lit
                                                                                                                        (Word8
                                                                                                                          (n2w
                                                                                                                            0))]])
                                                                                                              (Let
                                                                                                                (some
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v7")))
                                                                                                                (App
                                                                                                                  Opapp
                                                                                                                  [App
                                                                                                                      Opapp
                                                                                                                      [App
                                                                                                                          Opapp
                                                                                                                          [Ident
                                                                                                                              («namespace».Long
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "from_labProg"))
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "lab_to_target_compile")))),
                                                                                                                            Ident
                                                                                                                              («namespace».Long
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "x64Prog"))
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "x64_config"))))],
                                                                                                                        App
                                                                                                                          Opapp
                                                                                                                          [Ident
                                                                                                                              («namespace».Long
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "from_labProg"))
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "backend_recordtypeconfigseldeflab_conf")))),
                                                                                                                            Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "v11")))]],
                                                                                                                    Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v9")))])
                                                                                                                (Let
                                                                                                                  (some
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v6")))
                                                                                                                  (App
                                                                                                                    (FFI
                                                                                                                      (implode
                                                                                                                        []))
                                                                                                                    [Lit
                                                                                                                        (StrLit
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "finished: lab_to_target"))),
                                                                                                                      App
                                                                                                                        Aw8alloc
                                                                                                                        [Lit
                                                                                                                            (IntLit
                                                                                                                              (int_of_num
                                                                                                                                0)),
                                                                                                                          Lit
                                                                                                                            (Word8
                                                                                                                              (n2w
                                                                                                                                0))]])
                                                                                                                  (Let
                                                                                                                    (some
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v2")))
                                                                                                                    (App
                                                                                                                      Opapp
                                                                                                                      [App
                                                                                                                          Opapp
                                                                                                                          [Ident
                                                                                                                              («namespace».Long
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "from_labProg"))
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "backend_recordtypeconfigseldeflab_conf_fupd")))),
                                                                                                                            Mat
                                                                                                                              (Ident
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "v7"))))
                                                                                                                              [(Pcon
                                                                                                                                    (some
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "None"))))
                                                                                                                                    [],
                                                                                                                                  Ident
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "id")))),
                                                                                                                                (Pcon
                                                                                                                                    (some
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "Some"))))
                                                                                                                                    [Pvar
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "v5"))],
                                                                                                                                  Mat
                                                                                                                                    (Ident
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "v5"))))
                                                                                                                                    [(Pcon
                                                                                                                                          none
                                                                                                                                          [Pvar
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "v4")),
                                                                                                                                            Pvar
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "v3"))],
                                                                                                                                        App
                                                                                                                                          Opapp
                                                                                                                                          [Ident
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "const"))),
                                                                                                                                            Ident
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "v3")))])])]],
                                                                                                                        Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "v11")))])
                                                                                                                    (App
                                                                                                                      Opapp
                                                                                                                      [App
                                                                                                                          Opapp
                                                                                                                          [Ident
                                                                                                                              («namespace».Long
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "Option"))
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "map")))),
                                                                                                                            Fun
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "v1"))
                                                                                                                              (Con
                                                                                                                                none
                                                                                                                                [Ident
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "v2"))),
                                                                                                                                  Con
                                                                                                                                    none
                                                                                                                                    [App
                                                                                                                                        Implode
                                                                                                                                        [App
                                                                                                                                            Opapp
                                                                                                                                            [Ident
                                                                                                                                                («namespace».Short
                                                                                                                                                  (implode
                                                                                                                                                    (lit
                                                                                                                                                      "semanticprimitives_ws_to_chars"))),
                                                                                                                                              App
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
                                                                                                                                                          "v1")))]]],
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
                                                                                                                                                      "compiler_mainprog_bitmap_to_word64")))],
                                                                                                                                          Ident
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "v12")))]]])],
                                                                                                                        Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "v7")))]))))))))))])]))))))))))))]))))]))))))]))))])]),
          (Pcon (some («namespace».Short (implode (lit "Hostarm8")))) [],
            Mat (Ident («namespace».Short (implode (lit "v101"))))
              [(Pcon none [Pvar (implode (lit "v100")), Pvar (implode (lit "v99"))],
                  Mat (Ident («namespace».Short (implode (lit "v99"))))
                    [(Pcon none [Pvar (implode (lit "v98")), Pvar (implode (lit "v97"))],
                        Let (some (implode (lit "v96")))
                          (App Opapp
                            [Ident
                                («namespace».Long (implode (lit "from_cakeProg"))
                                  («namespace».Short (implode (lit "source_eval_init_inc_compile_decs")))),
                              Ident («namespace».Short (implode (lit "v97")))])
                          (Let (some (implode (lit "v95")))
                            (App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "from_cakeProg"))
                                    («namespace».Short (implode (lit "source_to_source_inc_compile")))),
                                Ident («namespace».Short (implode (lit "v96")))])
                            (Let (some (implode (lit "v94")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "from_cakeProg"))
                                              («namespace».Short (implode (lit "source_to_flat_inc_compile")))),
                                          Ident («namespace».Short (implode (lit "v100")))],
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short
                                                (implode (lit "backend_recordtypeconfigseldefsource_conf")))),
                                          Ident («namespace».Short (implode (lit "v98")))]],
                                  Ident («namespace».Short (implode (lit "v95")))])
                              (Mat (Ident («namespace».Short (implode (lit "v94"))))
                                [(Pcon none [Pvar (implode (lit "v93")), Pvar (implode (lit "v92"))],
                                    Let (some (implode (lit "v91")))
                                      (App (FFI (implode []))
                                        [Lit (StrLit (implode (lit "finished: source_to_flat"))),
                                          App Aw8alloc [Lit (IntLit (int_of_num 0)), Lit (Word8 (n2w 0))]])
                                      (Let (some (implode (lit "v90")))
                                        (App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "from_labProg"))
                                                    («namespace».Short
                                                      (implode
                                                        (lit "backend_recordtypeconfigseldefsource_conf_fupd")))),
                                                App Opapp
                                                  [Ident («namespace».Short (implode (lit "const"))),
                                                    Ident («namespace».Short (implode (lit "v93")))]],
                                            Ident («namespace».Short (implode (lit "v98")))])
                                        (Let (some (implode (lit "v89")))
                                          (App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "from_flatProg"))
                                                  («namespace».Short (implode (lit "flat_to_clos_inc_compile_decs")))),
                                              Ident («namespace».Short (implode (lit "v92")))])
                                          (Let (some (implode (lit "v88")))
                                            (App (FFI (implode []))
                                              [Lit (StrLit (implode (lit "finished: flat_to_clos"))),
                                                App Aw8alloc [Lit (IntLit (int_of_num 0)), Lit (Word8 (n2w 0))]])
                                            (Let (some (implode (lit "v87")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "from_closProg"))
                                                          («namespace».Short
                                                            (implode (lit "clos_to_bvl_clos_to_bvl_compile_inc")))),
                                                      App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "from_labProg"))
                                                              («namespace».Short
                                                                (implode
                                                                  (lit "backend_recordtypeconfigseldefclos_conf")))),
                                                          Ident («namespace».Short (implode (lit "v90")))]],
                                                  Ident («namespace».Short (implode (lit "v89")))])
                                              (Mat (Ident («namespace».Short (implode (lit "v87"))))
                                                [(Pcon none [Pvar (implode (lit "v86")), Pvar (implode (lit "v85"))],
                                                    Let (some (implode (lit "v84")))
                                                      (App (FFI (implode []))
                                                        [Lit (StrLit (implode (lit "finished: clos_to_bvl"))),
                                                          App Aw8alloc
                                                            [Lit (IntLit (int_of_num 0)), Lit (Word8 (n2w 0))]])
                                                      (Let (some (implode (lit "v83")))
                                                        (App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "from_labProg"))
                                                                    («namespace».Short
                                                                      (implode
                                                                        (lit
                                                                          "backend_recordtypeconfigseldefclos_conf_fupd")))),
                                                                App Opapp
                                                                  [Ident («namespace».Short (implode (lit "const"))),
                                                                    Ident («namespace».Short (implode (lit "v86")))]],
                                                            Ident («namespace».Short (implode (lit "v90")))])
                                                        (Let (some (implode (lit "v82")))
                                                          (App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "from_bvlProg"))
                                                                      («namespace».Short
                                                                        (implode
                                                                          (lit
                                                                            "bvl_to_bvi_bvl_to_bvi_compile_inc_all")))),
                                                                  App Opapp
                                                                    [Ident
                                                                        («namespace».Long (implode (lit "from_labProg"))
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit
                                                                                "backend_recordtypeconfigseldefbvl_conf")))),
                                                                      Ident («namespace».Short (implode (lit "v83")))]],
                                                              Ident («namespace».Short (implode (lit "v85")))])
                                                          (Mat (Ident («namespace».Short (implode (lit "v82"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v81")),
                                                                    Pvar (implode (lit "v80"))],
                                                                Let (some (implode (lit "v79")))
                                                                  (App (FFI (implode []))
                                                                    [Lit
                                                                        (StrLit (implode (lit "finished: bvl_to_bvi"))),
                                                                      App Aw8alloc
                                                                        [Lit (IntLit (int_of_num 0)),
                                                                          Lit (Word8 (n2w 0))]])
                                                                  (Let (some (implode (lit "v78")))
                                                                    (App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Long
                                                                                (implode (lit "from_labProg"))
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit
                                                                                      "backend_recordtypeconfigseldefbvl_conf_fupd")))),
                                                                            App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "const"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v81")))]],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v83")))])
                                                                    (Let (some (implode (lit "v77")))
                                                                      (App Opapp
                                                                        [Ident
                                                                            («namespace».Long
                                                                              (implode (lit "from_bviProg"))
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit "bvi_to_data_compile_prog")))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v80")))])
                                                                      (Let (some (implode (lit "v76")))
                                                                        (App (FFI (implode []))
                                                                          [Lit
                                                                              (StrLit
                                                                                (implode
                                                                                  (lit "finished: bvi_to_data"))),
                                                                            App Aw8alloc
                                                                              [Lit (IntLit (int_of_num 0)),
                                                                                Lit (Word8 (n2w 0))]])
                                                                        (Let (some (implode (lit "v75")))
                                                                          (App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Long
                                                                                      (implode (lit "from_labProg"))
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "data_to_word_recordtypeconfigseldefhas_fp_ops_fupd")))),
                                                                                  App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "const"))),
                                                                                      App (Test (Compare Leq) IntT)
                                                                                        [Lit (IntLit (int_of_num 0)),
                                                                                          Lit
                                                                                            (IntLit (int_of_num 0))]]],
                                                                              App Opapp
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Long
                                                                                          (implode (lit "from_labProg"))
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit
                                                                                                "data_to_word_recordtypeconfigseldefhas_fp_tern_fupd")))),
                                                                                      App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "const"))),
                                                                                          App (Test (Compare Lt) IntT)
                                                                                            [Lit
                                                                                                (IntLit (int_of_num 0)),
                                                                                              Lit
                                                                                                (IntLit
                                                                                                  (int_of_num 0))]]],
                                                                                  App Opapp
                                                                                    [Ident
                                                                                        («namespace».Long
                                                                                          (implode (lit "from_labProg"))
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit
                                                                                                "backend_recordtypeconfigseldefdata_conf")))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v78")))]]])
                                                                          (Let (some (implode (lit "v74")))
                                                                            (App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Long
                                                                                        (implode (lit "List"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "map")))),
                                                                                    App Opapp
                                                                                      [Ident
                                                                                          («namespace».Long
                                                                                            (implode
                                                                                              (lit "from_dataProg"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit
                                                                                                  "data_to_word_compile_part")))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v75")))]],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v77")))])
                                                                            (Let (some (implode (lit "v73")))
                                                                              (Lit (IntLit (int_of_num 24)))
                                                                              (Let (some (implode (lit "v71")))
                                                                                (App Opapp
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Long
                                                                                            (implode (lit "List"))
                                                                                            («namespace».Short
                                                                                              (implode (lit "map")))),
                                                                                        Fun (implode (lit "v72"))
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
                                                                                                                          "word_to_word_full_compile_single_for_eval"))),
                                                                                                                  App
                                                                                                                    Opapp
                                                                                                                    [Ident
                                                                                                                        («namespace».Long
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "from_labProg"))
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "asm_arch_width_bits")))),
                                                                                                                      Con
                                                                                                                        (some
                                                                                                                          («namespace».Long
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "from_labProg"))
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "Arch64")))))
                                                                                                                        []]],
                                                                                                              App
                                                                                                                (Test
                                                                                                                  (Compare
                                                                                                                    Lt)
                                                                                                                  IntT)
                                                                                                                [Lit
                                                                                                                    (IntLit
                                                                                                                      (int_of_num
                                                                                                                        0)),
                                                                                                                  Lit
                                                                                                                    (IntLit
                                                                                                                      (int_of_num
                                                                                                                        0))]],
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v73")))],
                                                                                                      App Opapp
                                                                                                        [Ident
                                                                                                            («namespace».Long
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "from_labProg"))
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "word_to_word_recordtypeconfigseldefreg_alg")))),
                                                                                                          App Opapp
                                                                                                            [Ident
                                                                                                                («namespace».Long
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "from_labProg"))
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "backend_recordtypeconfigseldefword_to_word_conf")))),
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v78")))]]],
                                                                                                  Ident
                                                                                                    («namespace».Long
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "arm8Prog"))
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "arm8_config"))))],
                                                                                              Con none
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v72"))),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "None"))))
                                                                                                    []]])],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v74")))])
                                                                                (Let (some (implode (lit "v70")))
                                                                                  (App (FFI (implode []))
                                                                                    [Lit
                                                                                        (StrLit
                                                                                          (implode
                                                                                            (lit
                                                                                              "finished: data_to_word"))),
                                                                                      App Aw8alloc
                                                                                        [Lit (IntLit (int_of_num 0)),
                                                                                          Lit (Word8 (n2w 0))]])
                                                                                  (Let (some (implode (lit "v69")))
                                                                                    (App Opapp
                                                                                      [Ident
                                                                                          («namespace».Long
                                                                                            (implode
                                                                                              (lit "from_labProg"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit
                                                                                                  "word_to_stack_recordtypeconfigseldefbitmaps_length")))),
                                                                                        App Opapp
                                                                                          [Ident
                                                                                              («namespace».Long
                                                                                                (implode
                                                                                                  (lit "from_labProg"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "backend_recordtypeconfigseldefword_conf")))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "v78")))]])
                                                                                    (Let (some (implode (lit "v68")))
                                                                                      (App Opapp
                                                                                        [App Opapp
                                                                                            [App Opapp
                                                                                                [App Opapp
                                                                                                    [App Opapp
                                                                                                        [Ident
                                                                                                            («namespace».Long
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "from_wordProg"))
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "word_to_stack_compile_word_to_stack")))),
                                                                                                          Ident
                                                                                                            («namespace».Long
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "arm8Prog"))
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "arm8_config"))))],
                                                                                                      App Opapp
                                                                                                        [Ident
                                                                                                            («namespace».Long
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "from_labProg"))
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "stack_to_lab_recordtypeconfigseldefperf_calls")))),
                                                                                                          App Opapp
                                                                                                            [Ident
                                                                                                                («namespace».Long
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "from_labProg"))
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "backend_recordtypeconfigseldefstack_conf")))),
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v78")))]]],
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v73")))],
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v71")))],
                                                                                          Con none
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Nil"))))
                                                                                                [],
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v69")))]])
                                                                                      (Mat
                                                                                        (Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v68"))))
                                                                                        [(Pcon none
                                                                                              [Pvar
                                                                                                  (implode (lit "v67")),
                                                                                                Pvar
                                                                                                  (implode
                                                                                                    (lit "v66"))],
                                                                                            Mat
                                                                                              (Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v66"))))
                                                                                              [(Pcon none
                                                                                                    [Pvar
                                                                                                        (implode
                                                                                                          (lit "v65")),
                                                                                                      Pvar
                                                                                                        (implode
                                                                                                          (lit "v64"))],
                                                                                                  Let
                                                                                                    (some
                                                                                                      (implode
                                                                                                        (lit "v63")))
                                                                                                    (App
                                                                                                      (FFI (implode []))
                                                                                                      [Lit
                                                                                                          (StrLit
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "finished: word_to_stack"))),
                                                                                                        App Aw8alloc
                                                                                                          [Lit
                                                                                                              (IntLit
                                                                                                                (int_of_num
                                                                                                                  0)),
                                                                                                            Lit
                                                                                                              (Word8
                                                                                                                (n2w
                                                                                                                  0))]])
                                                                                                    (Let
                                                                                                      (some
                                                                                                        (implode
                                                                                                          (lit "v62")))
                                                                                                      (App Opapp
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "append"))),
                                                                                                          App Opapp
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "fst"))),
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v64")))]])
                                                                                                      (Let
                                                                                                        (some
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v61")))
                                                                                                        (App Opapp
                                                                                                          [App Opapp
                                                                                                              [Ident
                                                                                                                  («namespace».Long
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "from_labProg"))
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "backend_recordtypeconfigseldefword_conf_fupd")))),
                                                                                                                App
                                                                                                                  Opapp
                                                                                                                  [Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "const"))),
                                                                                                                    App
                                                                                                                      Opapp
                                                                                                                      [App
                                                                                                                          Opapp
                                                                                                                          [Ident
                                                                                                                              («namespace».Long
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "from_labProg"))
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "word_to_stack_recordtypeconfigseldefbitmaps_length_fupd")))),
                                                                                                                            App
                                                                                                                              Opapp
                                                                                                                              [Ident
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "const"))),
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
                                                                                                                                            "v64")))]]],
                                                                                                                        App
                                                                                                                          Opapp
                                                                                                                          [Ident
                                                                                                                              («namespace».Long
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "from_labProg"))
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "backend_recordtypeconfigseldefword_conf")))),
                                                                                                                            Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "v78")))]]]],
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v78")))])
                                                                                                        (Let
                                                                                                          (some
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v60")))
                                                                                                          (Lit
                                                                                                            (IntLit
                                                                                                              (int_of_num
                                                                                                                26)))
                                                                                                          (Let
                                                                                                            (some
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v59")))
                                                                                                            (App Opapp
                                                                                                              [App Opapp
                                                                                                                  [App
                                                                                                                      Opapp
                                                                                                                      [App
                                                                                                                          Opapp
                                                                                                                          [App
                                                                                                                              Opapp
                                                                                                                              [App
                                                                                                                                  Opapp
                                                                                                                                  [Ident
                                                                                                                                      («namespace».Long
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "from_stackProg"))
                                                                                                                                        («namespace».Short
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "stack_to_lab_compile_no_stubs")))),
                                                                                                                                    Con
                                                                                                                                      (some
                                                                                                                                        («namespace».Long
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "from_labProg"))
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "Arch64")))))
                                                                                                                                      []],
                                                                                                                                App
                                                                                                                                  Opapp
                                                                                                                                  [Ident
                                                                                                                                      («namespace».Long
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "from_labProg"))
                                                                                                                                        («namespace».Short
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "stack_to_lab_recordtypeconfigseldefreg_names")))),
                                                                                                                                    App
                                                                                                                                      Opapp
                                                                                                                                      [Ident
                                                                                                                                          («namespace».Long
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "from_labProg"))
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "backend_recordtypeconfigseldefstack_conf")))),
                                                                                                                                        Ident
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "v61")))]]],
                                                                                                                            App
                                                                                                                              Opapp
                                                                                                                              [Ident
                                                                                                                                  («namespace».Long
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "from_labProg"))
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "stack_to_lab_recordtypeconfigseldefjump")))),
                                                                                                                                App
                                                                                                                                  Opapp
                                                                                                                                  [Ident
                                                                                                                                      («namespace».Long
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "from_labProg"))
                                                                                                                                        («namespace».Short
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "backend_recordtypeconfigseldefstack_conf")))),
                                                                                                                                    Ident
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "v61")))]]],
                                                                                                                        Con
                                                                                                                          none
                                                                                                                          [Lit
                                                                                                                              (IntLit
                                                                                                                                (-int_of_num
                                                                                                                                    4351)),
                                                                                                                            Lit
                                                                                                                              (IntLit
                                                                                                                                (int_of_num
                                                                                                                                  4350))]],
                                                                                                                    Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v60")))],
                                                                                                                Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v67")))])
                                                                                                            (Let
                                                                                                              (some
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v58")))
                                                                                                              (App
                                                                                                                (FFI
                                                                                                                  (implode
                                                                                                                    []))
                                                                                                                [Lit
                                                                                                                    (StrLit
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "finished: stack_to_lab"))),
                                                                                                                  App
                                                                                                                    Aw8alloc
                                                                                                                    [Lit
                                                                                                                        (IntLit
                                                                                                                          (int_of_num
                                                                                                                            0)),
                                                                                                                      Lit
                                                                                                                        (Word8
                                                                                                                          (n2w
                                                                                                                            0))]])
                                                                                                              (Let
                                                                                                                (some
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v57")))
                                                                                                                (App
                                                                                                                  Opapp
                                                                                                                  [App
                                                                                                                      Opapp
                                                                                                                      [App
                                                                                                                          Opapp
                                                                                                                          [Ident
                                                                                                                              («namespace».Long
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "from_labProg"))
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "lab_to_target_compile")))),
                                                                                                                            Ident
                                                                                                                              («namespace».Long
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "arm8Prog"))
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "arm8_config"))))],
                                                                                                                        App
                                                                                                                          Opapp
                                                                                                                          [Ident
                                                                                                                              («namespace».Long
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "from_labProg"))
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "backend_recordtypeconfigseldeflab_conf")))),
                                                                                                                            Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "v61")))]],
                                                                                                                    Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v59")))])
                                                                                                                (Let
                                                                                                                  (some
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v56")))
                                                                                                                  (App
                                                                                                                    (FFI
                                                                                                                      (implode
                                                                                                                        []))
                                                                                                                    [Lit
                                                                                                                        (StrLit
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "finished: lab_to_target"))),
                                                                                                                      App
                                                                                                                        Aw8alloc
                                                                                                                        [Lit
                                                                                                                            (IntLit
                                                                                                                              (int_of_num
                                                                                                                                0)),
                                                                                                                          Lit
                                                                                                                            (Word8
                                                                                                                              (n2w
                                                                                                                                0))]])
                                                                                                                  (Let
                                                                                                                    (some
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v52")))
                                                                                                                    (App
                                                                                                                      Opapp
                                                                                                                      [App
                                                                                                                          Opapp
                                                                                                                          [Ident
                                                                                                                              («namespace».Long
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "from_labProg"))
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "backend_recordtypeconfigseldeflab_conf_fupd")))),
                                                                                                                            Mat
                                                                                                                              (Ident
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "v57"))))
                                                                                                                              [(Pcon
                                                                                                                                    (some
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "None"))))
                                                                                                                                    [],
                                                                                                                                  Ident
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "id")))),
                                                                                                                                (Pcon
                                                                                                                                    (some
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "Some"))))
                                                                                                                                    [Pvar
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "v55"))],
                                                                                                                                  Mat
                                                                                                                                    (Ident
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "v55"))))
                                                                                                                                    [(Pcon
                                                                                                                                          none
                                                                                                                                          [Pvar
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "v54")),
                                                                                                                                            Pvar
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "v53"))],
                                                                                                                                        App
                                                                                                                                          Opapp
                                                                                                                                          [Ident
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "const"))),
                                                                                                                                            Ident
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "v53")))])])]],
                                                                                                                        Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "v61")))])
                                                                                                                    (App
                                                                                                                      Opapp
                                                                                                                      [App
                                                                                                                          Opapp
                                                                                                                          [Ident
                                                                                                                              («namespace».Long
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "Option"))
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "map")))),
                                                                                                                            Fun
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "v51"))
                                                                                                                              (Con
                                                                                                                                none
                                                                                                                                [Ident
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "v52"))),
                                                                                                                                  Con
                                                                                                                                    none
                                                                                                                                    [App
                                                                                                                                        Implode
                                                                                                                                        [App
                                                                                                                                            Opapp
                                                                                                                                            [Ident
                                                                                                                                                («namespace».Short
                                                                                                                                                  (implode
                                                                                                                                                    (lit
                                                                                                                                                      "semanticprimitives_ws_to_chars"))),
                                                                                                                                              App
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
                                                                                                                                                          "v51")))]]],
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
                                                                                                                                                      "compiler_mainprog_bitmap_to_word64")))],
                                                                                                                                          Ident
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "v62")))]]])],
                                                                                                                        Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "v57")))]))))))))))])]))))))))))))]))))]))))))]))))])])]))

/- HOL4: compiler_mainProg_env_4 = write «compiler_for_eval» compiler_mainprog_compiler_for_eval_v compiler_mainProg_env_3 -/
def compiler_mainProg_env_4 : sem_env v :=
  write (implode (lit "compiler_for_eval")) compiler_mainprog_compiler_for_eval_v compiler_mainProg_env_3

/- HOL4: eval_init_prim_v = Closure (merge_env compiler_mainProg_env_4 init_env) «x» (App Eval [Var (Short «x»)]) -/
def eval_init_prim_v : v :=
  Closure (merge_env compiler_mainProg_env_4 init_env) (implode (lit "x"))
    (App Eval [Ident («namespace».Short (implode (lit "x")))])

/- HOL4: compiler_mainProg_env_5 = write «eval_init_prim» eval_init_prim_v compiler_mainProg_env_4 -/
def compiler_mainProg_env_5 : sem_env v :=
  write (implode (lit "eval_init_prim")) eval_init_prim_v compiler_mainProg_env_4

/- HOL4: eval_prim_v =
  Closure (merge_env compiler_mainProg_env_5 init_env) «x»
    (Mat (Var (Short «x»)) [(Pcon NONE [Pvar «env»; Pvar «decs»],App Eval [Var (Short «env»); Var (Short «decs»)])]) -/
def eval_prim_v : v :=
  Closure (merge_env compiler_mainProg_env_5 init_env) (implode (lit "x"))
    (Mat (Ident («namespace».Short (implode (lit "x"))))
      [(Pcon none [Pvar (implode (lit "env")), Pvar (implode (lit "decs"))],
          App Eval
            [Ident («namespace».Short (implode (lit "env"))), Ident («namespace».Short (implode (lit "decs")))])])

/- HOL4: compiler_mainProg_env_6 = write «eval_prim» eval_prim_v compiler_mainProg_env_5 -/
def compiler_mainProg_env_6 : sem_env v :=
  write (implode (lit "eval_prim")) eval_prim_v compiler_mainProg_env_5

/- HOL4: compiler_mainProg_env_7 =
  write_cons «Eval_exn» (1,TypeStamp «Eval_exn» 188 2)
    (write_cons «Eval_result» (1,TypeStamp «Eval_result» 188 1)
       (write_cons «Compile_error» (1,TypeStamp «Compile_error» 188 0) compiler_mainProg_env_6)) -/
def compiler_mainProg_env_7 : sem_env v :=
  write_cons (implode (lit "Eval_exn")) (1, TypeStamp (implode (lit "Eval_exn")) 188 2)
    (write_cons (implode (lit "Eval_result")) (1, TypeStamp (implode (lit "Eval_result")) 188 1)
      (write_cons (implode (lit "Compile_error")) (1, TypeStamp (implode (lit "Compile_error")) 188 0)
        compiler_mainProg_env_6))

/- HOL4: compiler_fun_v =
  Recclosure (merge_env compiler_mainProg_env_7 init_env)
    [(«compiler_fun»,«host»,
      Fun «»
        (Mat (Var (Short «»))
           [(Pcon NONE [Pvar «id»; Pvar «st»; Pvar «decs»],
             Let (SOME « v0») (Con NONE [Var (Short «st»); Var (Short «decs»)])
               (Let (SOME « v1») (Con NONE [Var (Short «id»); Var (Short « v0»)])
                  (Let (SOME « v2»)
                     (App Opapp [App Opapp [Var (Short «compiler_for_eval»); Var (Short «host»)]; Var (Short « v1»)])
                     (Mat (Var (Short « v2»))
                        [(Pcon (SOME (Short «None»)) [],
                          Let (SOME « v3») (Con (SOME (Short «Bind»)) []) (Raise (Var (Short « v3»))));
                         (Pcon (SOME (Short «Some»)) [Pcon NONE [Pvar «st2»; Pcon NONE [Pvar «bs»; Pvar «ws»]]],
                          Con NONE [Var (Short «st2»); Var (Short «bs»); Var (Short «ws»)])]))))]))] «compiler_fun» -/
def compiler_fun_v : v :=
  Recclosure (merge_env compiler_mainProg_env_7 init_env)
    [(implode (lit "compiler_fun"), implode (lit "host"),
        Fun (implode [])
          (Mat (Ident («namespace».Short (implode [])))
            [(Pcon none [Pvar (implode (lit "id")), Pvar (implode (lit "st")), Pvar (implode (lit "decs"))],
                Let (some (implode (lit " v0")))
                  (Con none
                    [Ident («namespace».Short (implode (lit "st"))), Ident («namespace».Short (implode (lit "decs")))])
                  (Let (some (implode (lit " v1")))
                    (Con none
                      [Ident («namespace».Short (implode (lit "id"))), Ident («namespace».Short (implode (lit " v0")))])
                    (Let (some (implode (lit " v2")))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "compiler_for_eval"))),
                              Ident («namespace».Short (implode (lit "host")))],
                          Ident («namespace».Short (implode (lit " v1")))])
                      (Mat (Ident («namespace».Short (implode (lit " v2"))))
                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                            Let (some (implode (lit " v3"))) (Con (some («namespace».Short (implode (lit "Bind")))) [])
                              (Raise (Ident («namespace».Short (implode (lit " v3")))))),
                          (Pcon (some («namespace».Short (implode (lit "Some"))))
                              [Pcon none
                                  [Pvar (implode (lit "st2")),
                                    Pcon none [Pvar (implode (lit "bs")), Pvar (implode (lit "ws"))]]],
                            Con none
                              [Ident («namespace».Short (implode (lit "st2"))),
                                Ident («namespace».Short (implode (lit "bs"))),
                                Ident («namespace».Short (implode (lit "ws")))])]))))]))]
    (implode (lit "compiler_fun"))

/- HOL4: compiler_mainProg_env_8 = write «compiler_fun» compiler_fun_v compiler_mainProg_env_7 -/
def compiler_mainProg_env_8 : sem_env v :=
  write (implode (lit "compiler_fun")) compiler_fun_v compiler_mainProg_env_7

/- HOL4: eval_v =
  Recclosure (merge_env compiler_mainProg_env_8 init_env)
    [(«eval»,«»,
      Mat (Var (Short «»))
        [(Pcon NONE [Pvar «env»; Pvar «decs»],
          Handle
            (Let (SOME « v0») (Con NONE [Var (Short «env»); Var (Short «decs»)])
               (Let (SOME « v1») (App Opapp [Var (Short «eval_prim»); Var (Short « v0»)])
                  (Mat (Var (Short « v1»))
                     [(Pcon NONE [Pvar «new_env»; Pvar «msg»],
                       Let (SOME « v2») (App Opapp [App Opapp [Var (Short «=»); Var (Short «msg»)]; Lit (StrLit «»)])
                         (If (Var (Short « v2»)) (Con (SOME (Short «Eval_result»)) [Var (Short «new_env»)])
                            (Con (SOME (Short «Compile_error»)) [Lit (StrLit «ERROR: failed to compile input\n»)])))])))
            [(Pvar «e»,Con (SOME (Short «Eval_exn»)) [Var (Short «e»)])])])] «eval» -/
def eval_v : v :=
  Recclosure (merge_env compiler_mainProg_env_8 init_env)
    [(implode (lit "eval"), implode [],
        Mat (Ident («namespace».Short (implode [])))
          [(Pcon none [Pvar (implode (lit "env")), Pvar (implode (lit "decs"))],
              Handle
                (Let (some (implode (lit " v0")))
                  (Con none
                    [Ident («namespace».Short (implode (lit "env"))), Ident («namespace».Short (implode (lit "decs")))])
                  (Let (some (implode (lit " v1")))
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "eval_prim"))),
                        Ident («namespace».Short (implode (lit " v0")))])
                    (Mat (Ident («namespace».Short (implode (lit " v1"))))
                      [(Pcon none [Pvar (implode (lit "new_env")), Pvar (implode (lit "msg"))],
                          Let (some (implode (lit " v2")))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "="))),
                                    Ident («namespace».Short (implode (lit "msg")))],
                                Lit (StrLit (implode []))])
                            (If (Ident («namespace».Short (implode (lit " v2"))))
                              (Con (some («namespace».Short (implode (lit "Eval_result"))))
                                [Ident («namespace».Short (implode (lit "new_env")))])
                              (Con (some («namespace».Short (implode (lit "Compile_error"))))
                                [Lit (StrLit (implode (lit "ERROR: failed to compile input\n")))])))])))
                [(Pvar (implode (lit "e")),
                    Con (some («namespace».Short (implode (lit "Eval_exn"))))
                      [Ident («namespace».Short (implode (lit "e")))])])])]
    (implode (lit "eval"))

/- HOL4: compiler_mainProg_env_9 = write «eval» eval_v compiler_mainProg_env_8 -/
def compiler_mainProg_env_9 : sem_env v := write (implode (lit "eval")) eval_v compiler_mainProg_env_8

/- HOL4: LIST_TYPE DEC_TYPE report_exn_dec compiler_mainprog_report_exn_dec_v -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def compiler_mainprog_report_exn_dec_v.spec (x : v) : Prop := LIST_TYPE DEC_TYPE report_exn_dec x
opaque compiler_mainprog_report_exn_dec_v.witness : Subtype (fun x : v => (∃ y, compiler_mainprog_report_exn_dec_v.spec y) → compiler_mainprog_report_exn_dec_v.spec x) := HOL.Aux.specPick compiler_mainprog_report_exn_dec_v.spec
def compiler_mainprog_report_exn_dec_v : v := compiler_mainprog_report_exn_dec_v.witness.val

/- HOL4: compiler_mainProg_env_10 = write «report_exn_dec» compiler_mainprog_report_exn_dec_v compiler_mainProg_env_9 -/
def compiler_mainProg_env_10 : sem_env v :=
  write (implode (lit "report_exn_dec")) compiler_mainprog_report_exn_dec_v compiler_mainProg_env_9

/- HOL4: report_exn_v =
  Recclosure (merge_env compiler_mainProg_env_10 init_env)
    [(«report_exn»,«e»,
      Let NONE (App Opapp [App Opapp [Var (Short «:=»); Var (Long «Repl» (Short «exn»))]; Var (Short «e»)])
        (Let NONE
           (App Opapp
              [App Opapp [Var (Short «:=»); Var (Long «Repl» (Short «errorMessage»))]; Lit (StrLit «EXCEPTION: »)])
           (Var (Short «report_exn_dec»))))] «report_exn» -/
def report_exn_v : v :=
  Recclosure (merge_env compiler_mainProg_env_10 init_env)
    [(implode (lit "report_exn"), implode (lit "e"),
        Let none
          (App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit ":="))),
                  Ident («namespace».Long (implode (lit "Repl")) («namespace».Short (implode (lit "exn"))))],
              Ident («namespace».Short (implode (lit "e")))])
          (Let none
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit ":="))),
                    Ident («namespace».Long (implode (lit "Repl")) («namespace».Short (implode (lit "errorMessage"))))],
                Lit (StrLit (implode (lit "EXCEPTION: ")))])
            (Ident («namespace».Short (implode (lit "report_exn_dec"))))))]
    (implode (lit "report_exn"))

/- HOL4: compiler_mainProg_env_11 = write «report_exn» report_exn_v compiler_mainProg_env_10 -/
def compiler_mainProg_env_11 : sem_env v :=
  write (implode (lit "report_exn")) report_exn_v compiler_mainProg_env_10

/- HOL4: LIST_TYPE DEC_TYPE report_error_dec compiler_mainprog_report_error_dec_v -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def compiler_mainprog_report_error_dec_v.spec (x : v) : Prop := LIST_TYPE DEC_TYPE report_error_dec x
opaque compiler_mainprog_report_error_dec_v.witness : Subtype (fun x : v => (∃ y, compiler_mainprog_report_error_dec_v.spec y) → compiler_mainprog_report_error_dec_v.spec x) := HOL.Aux.specPick compiler_mainprog_report_error_dec_v.spec
def compiler_mainprog_report_error_dec_v : v := compiler_mainprog_report_error_dec_v.witness.val

/- HOL4: compiler_mainProg_env_12 = write «report_error_dec» compiler_mainprog_report_error_dec_v compiler_mainProg_env_11 -/
def compiler_mainProg_env_12 : sem_env v :=
  write (implode (lit "report_error_dec")) compiler_mainprog_report_error_dec_v compiler_mainProg_env_11

/- HOL4: report_error_v =
  Recclosure (merge_env compiler_mainProg_env_12 init_env)
    [(«report_error»,«msg»,
      Let NONE (App Opapp [App Opapp [Var (Short «:=»); Var (Long «Repl» (Short «errorMessage»))]; Var (Short «msg»)])
        (Var (Short «report_error_dec»)))] «report_error» -/
def report_error_v : v :=
  Recclosure (merge_env compiler_mainProg_env_12 init_env)
    [(implode (lit "report_error"), implode (lit "msg"),
        Let none
          (App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit ":="))),
                  Ident («namespace».Long (implode (lit "Repl")) («namespace».Short (implode (lit "errorMessage"))))],
              Ident («namespace».Short (implode (lit "msg")))])
          (Ident («namespace».Short (implode (lit "report_error_dec")))))]
    (implode (lit "report_error"))

/- HOL4: compiler_mainProg_env_13 = write «report_error» report_error_v compiler_mainProg_env_12 -/
def compiler_mainProg_env_13 : sem_env v :=
  write (implode (lit "report_error")) report_error_v compiler_mainProg_env_12

/- HOL4: repl_check_and_tweak_roll_back_v =
  Closure (merge_env compiler_mainProg_env_13 init_env) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon NONE [Pvar «v10»; Pvar «v9»],
         Mat (Var (Short «v10»))
           [(Pcon NONE [Pvar «v8»; Pvar «v7»],
             Mat (Var (Short «v7»))
               [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                 Mat (Var (Short «v9»))
                   [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                     Mat (Var (Short «v3»))
                       [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                         Con NONE [Var (Short «v8»); Con NONE [Var (Short «v6»); Var (Short «v1»)]])])])])])]) -/
def repl_check_and_tweak_roll_back_v : v :=
  Closure (merge_env compiler_mainProg_env_13 init_env) (implode (lit "v11"))
    (Mat (Ident («namespace».Short (implode (lit "v11"))))
      [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
          Mat (Ident («namespace».Short (implode (lit "v10"))))
            [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                Mat (Ident («namespace».Short (implode (lit "v7"))))
                  [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                      Mat (Ident («namespace».Short (implode (lit "v9"))))
                        [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                            Mat (Ident («namespace».Short (implode (lit "v3"))))
                              [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v8"))),
                                      Con none
                                        [Ident («namespace».Short (implode (lit "v6"))),
                                          Ident («namespace».Short (implode (lit "v1")))]])])])])])])

/- HOL4: compiler_mainProg_env_14 = write «roll_back» repl_check_and_tweak_roll_back_v compiler_mainProg_env_13 -/
def compiler_mainProg_env_14 : sem_env v :=
  write (implode (lit "roll_back")) repl_check_and_tweak_roll_back_v compiler_mainProg_env_13

/- HOL4: repl_check_and_tweak_check_and_tweak_v =
  Closure (merge_env compiler_mainProg_env_14 init_env) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon NONE [Pvar «v10»; Pvar «v9»],
         Mat (Var (Short «v9»))
           [(Pcon NONE [Pvar «v8»; Pvar «v7»],
             Mat
               (App Opapp
                  [App Opapp [Var (Long «printingProg» (Short «printtweaks_add_print_then_read»)); Var (Short «v8»)];
                   Var (Short «v10»)])
               [(Pcon (SOME (Short «M_success»)) [Pvar «v3»],
                 Mat (Var (Short «v3»))
                   [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                     If (App Opapp [Var (Short «decs_allowed»); Var (Short «v2»)])
                       (Con (SOME (Short «Inr»)) [Con NONE [Var (Short «v2»); Var (Short «v1»)]])
                       (Con (SOME (Short «Inl»)) [Lit (StrLit «ERROR: input contains reserved constructor/FFI names»)]))]);
                (Pcon (SOME (Short «M_failure»)) [Pvar «v6»],
                 Mat (Var (Short «v6»))
                   [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                     Con (SOME (Short «Inl»))
                       [App Strcat
                          [Con (SOME (Short «::»))
                             [Lit (StrLit «ERROR: »);
                              Con (SOME (Short «::»))
                                [Var (Short «v4»);
                                 Con (SOME (Short «::»))
                                   [Lit (StrLit « at »);
                                    Con (SOME (Short «::»))
                                      [App Opapp
                                         [App Opapp
                                            [Var (Long «compilerProg» (Short «compiler_ast_locs_to_string»));
                                             Var (Short «v7»)]; Var (Short «v5»)]; Con (SOME (Short «[]»)) []]]]]]])])])])]) -/
def repl_check_and_tweak_check_and_tweak_v : v :=
  Closure (merge_env compiler_mainProg_env_14 init_env) (implode (lit "v11"))
    (Mat (Ident («namespace».Short (implode (lit "v11"))))
      [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
          Mat (Ident («namespace».Short (implode (lit "v9"))))
            [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                Mat
                  (App Opapp
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "printingProg"))
                              («namespace».Short (implode (lit "printtweaks_add_print_then_read")))),
                          Ident («namespace».Short (implode (lit "v8")))],
                      Ident («namespace».Short (implode (lit "v10")))])
                  [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v3"))],
                      Mat (Ident («namespace».Short (implode (lit "v3"))))
                        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                            If
                              (App Opapp
                                [Ident («namespace».Short (implode (lit "decs_allowed"))),
                                  Ident («namespace».Short (implode (lit "v2")))])
                              (Con (some («namespace».Short (implode (lit "Inr"))))
                                [Con none
                                    [Ident («namespace».Short (implode (lit "v2"))),
                                      Ident («namespace».Short (implode (lit "v1")))]])
                              (Con (some («namespace».Short (implode (lit "Inl"))))
                                [Lit
                                    (StrLit
                                      (implode (lit "ERROR: input contains reserved constructor/FFI names")))]))]),
                    (Pcon (some («namespace».Short (implode (lit "M_failure")))) [Pvar (implode (lit "v6"))],
                      Mat (Ident («namespace».Short (implode (lit "v6"))))
                        [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                            Con (some («namespace».Short (implode (lit "Inl"))))
                              [App Strcat
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (StrLit (implode (lit "ERROR: "))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v4"))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (StrLit (implode (lit " at "))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "compilerProg"))
                                                                («namespace».Short
                                                                  (implode (lit "compiler_ast_locs_to_string")))),
                                                            Ident («namespace».Short (implode (lit "v7")))],
                                                        Ident («namespace».Short (implode (lit "v5")))],
                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                      []]]]]]])])])])])

/- HOL4: compiler_mainProg_env_15 = write «check_and_tweak» repl_check_and_tweak_check_and_tweak_v compiler_mainProg_env_14 -/
def compiler_mainProg_env_15 : sem_env v :=
  write (implode (lit "check_and_tweak")) repl_check_and_tweak_check_and_tweak_v compiler_mainProg_env_14

/- HOL4: repl_v =
  Recclosure (merge_env compiler_mainProg_env_15 init_env)
    [(«repl»,«»,
      Mat (Var (Short «»))
        [(Pcon NONE [Pvar «parse»; Pvar «types»; Pvar «env»; Pvar «decs»; Pvar «input_str»],
          Let (SOME « v0») (Con NONE [Var (Short «types»); Var (Short «input_str»)])
            (Let (SOME « v1») (Con NONE [Var (Short «decs»); Var (Short « v0»)])
               (Let (SOME « v2») (App Opapp [Var (Short «check_and_tweak»); Var (Short « v1»)])
                  (Mat (Var (Short « v2»))
                     [(Pcon (SOME (Short «Inl»)) [Pvar «msg»],
                       Let (SOME « v3») (App Opapp [Var (Short «report_error»); Var (Short «msg»)])
                         (Let (SOME « v4»)
                            (Con NONE
                               [Var (Short «parse»); Var (Short «types»); Var (Short «env»); Var (Short « v3»);
                                Lit (StrLit «»)]) (App Opapp [Var (Short «repl»); Var (Short « v4»)])));
                      (Pcon (SOME (Short «Inr»)) [Pcon NONE [Pvar «safe_decs»; Pvar «new_types»]],
                       Let (SOME « v5») (Con NONE [Var (Short «env»); Var (Short «safe_decs»)])
                         (Let (SOME « v6») (App Opapp [Var (Short «eval»); Var (Short « v5»)])
                            (Mat (Var (Short « v6»))
                               [(Pcon (SOME (Short «Compile_error»)) [Pvar «msg»],
                                 Let (SOME « v7») (App Opapp [Var (Short «report_error»); Var (Short «msg»)])
                                   (Let (SOME « v8»)
                                      (Con NONE
                                         [Var (Short «parse»); Var (Short «types»); Var (Short «env»);
                                          Var (Short « v7»); Lit (StrLit «»)])
                                      (App Opapp [Var (Short «repl»); Var (Short « v8»)])));
                                (Pcon (SOME (Short «Eval_exn»)) [Pvar «e»],
                                 Let (SOME « v11») (App Opapp [Var (Short «report_exn»); Var (Short «e»)])
                                   (Let (SOME « v9») (Con NONE [Var (Short «types»); Var (Short «new_types»)])
                                      (Let (SOME « v10») (App Opapp [Var (Short «roll_back»); Var (Short « v9»)])
                                         (Let (SOME « v12»)
                                            (Con NONE
                                               [Var (Short «parse»); Var (Short « v10»); Var (Short «env»);
                                                Var (Short « v11»); Lit (StrLit «»)])
                                            (App Opapp [Var (Short «repl»); Var (Short « v12»)])))));
                                (Pcon (SOME (Short «Eval_result»)) [Pvar «new_env»],
                                 Let (SOME « v13») (App Opapp [Var (Short «!»); Var (Long «Repl» (Short «isEOF»))])
                                   (If (Var (Short « v13»)) (Con NONE [])
                                      (Let (SOME « v14»)
                                         (App Opapp [Var (Short «!»); Var (Long «Repl» (Short «nextInput»))])
                                         (Let (SOME « v17»)
                                            (Mat (Var (Short « v14»))
                                               [(Pcon (SOME (Short «Inl»)) [Pvar «text»],
                                                 Let (SOME « v15») (App Opapp [Var (Short «parse»); Var (Short «text»)])
                                                   (Con NONE [Var (Short « v15»); Var (Short «text»)]));
                                                (Pcon (SOME (Short «Inr»)) [Pvar «decs»],
                                                 Let (SOME « v16») (Con (SOME (Short «Inr»)) [Var (Short «decs»)])
                                                   (Con NONE [Var (Short « v16»); Lit (StrLit «»)]))])
                                            (Mat (Var (Short « v17»))
                                               [(Pcon NONE [Pvar «parsed_input»; Pvar «new_input»],
                                                 Mat (Var (Short «parsed_input»))
                                                   [(Pcon (SOME (Short «Inl»)) [Pvar «msg»],
                                                     Let (SOME « v18»)
                                                       (App Opapp [Var (Short «report_error»); Var (Short «msg»)])
                                                       (Let (SOME « v19»)
                                                          (Con NONE
                                                             [Var (Short «parse»); Var (Short «new_types»);
                                                              Var (Short «new_env»); Var (Short « v18»);
                                                              Lit (StrLit «»)])
                                                          (App Opapp [Var (Short «repl»); Var (Short « v19»)])));
                                                    (Pcon (SOME (Short «Inr»)) [Pvar «new_decs»],
                                                     Let (SOME « v20»)
                                                       (Con NONE
                                                          [Var (Short «parse»); Var (Short «new_types»);
                                                           Var (Short «new_env»); Var (Short «new_decs»);
                                                           Var (Short «new_input»)])
                                                       (App Opapp [Var (Short «repl»); Var (Short « v20»)]))])])))))])))]))))])]
    «repl» -/
def repl_v : v :=
  Recclosure (merge_env compiler_mainProg_env_15 init_env)
    [(implode (lit "repl"), implode [],
        Mat (Ident («namespace».Short (implode [])))
          [(Pcon none
                [Pvar (implode (lit "parse")), Pvar (implode (lit "types")), Pvar (implode (lit "env")),
                  Pvar (implode (lit "decs")), Pvar (implode (lit "input_str"))],
              Let (some (implode (lit " v0")))
                (Con none
                  [Ident («namespace».Short (implode (lit "types"))),
                    Ident («namespace».Short (implode (lit "input_str")))])
                (Let (some (implode (lit " v1")))
                  (Con none
                    [Ident («namespace».Short (implode (lit "decs"))), Ident («namespace».Short (implode (lit " v0")))])
                  (Let (some (implode (lit " v2")))
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "check_and_tweak"))),
                        Ident («namespace».Short (implode (lit " v1")))])
                    (Mat (Ident («namespace».Short (implode (lit " v2"))))
                      [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "msg"))],
                          Let (some (implode (lit " v3")))
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "report_error"))),
                                Ident («namespace».Short (implode (lit "msg")))])
                            (Let (some (implode (lit " v4")))
                              (Con none
                                [Ident («namespace».Short (implode (lit "parse"))),
                                  Ident («namespace».Short (implode (lit "types"))),
                                  Ident («namespace».Short (implode (lit "env"))),
                                  Ident («namespace».Short (implode (lit " v3"))), Lit (StrLit (implode []))])
                              (App Opapp
                                [Ident («namespace».Short (implode (lit "repl"))),
                                  Ident («namespace».Short (implode (lit " v4")))]))),
                        (Pcon (some («namespace».Short (implode (lit "Inr"))))
                            [Pcon none [Pvar (implode (lit "safe_decs")), Pvar (implode (lit "new_types"))]],
                          Let (some (implode (lit " v5")))
                            (Con none
                              [Ident («namespace».Short (implode (lit "env"))),
                                Ident («namespace».Short (implode (lit "safe_decs")))])
                            (Let (some (implode (lit " v6")))
                              (App Opapp
                                [Ident («namespace».Short (implode (lit "eval"))),
                                  Ident («namespace».Short (implode (lit " v5")))])
                              (Mat (Ident («namespace».Short (implode (lit " v6"))))
                                [(Pcon (some («namespace».Short (implode (lit "Compile_error"))))
                                      [Pvar (implode (lit "msg"))],
                                    Let (some (implode (lit " v7")))
                                      (App Opapp
                                        [Ident («namespace».Short (implode (lit "report_error"))),
                                          Ident («namespace».Short (implode (lit "msg")))])
                                      (Let (some (implode (lit " v8")))
                                        (Con none
                                          [Ident («namespace».Short (implode (lit "parse"))),
                                            Ident («namespace».Short (implode (lit "types"))),
                                            Ident («namespace».Short (implode (lit "env"))),
                                            Ident («namespace».Short (implode (lit " v7"))), Lit (StrLit (implode []))])
                                        (App Opapp
                                          [Ident («namespace».Short (implode (lit "repl"))),
                                            Ident («namespace».Short (implode (lit " v8")))]))),
                                  (Pcon (some («namespace».Short (implode (lit "Eval_exn"))))
                                      [Pvar (implode (lit "e"))],
                                    Let (some (implode (lit " v11")))
                                      (App Opapp
                                        [Ident («namespace».Short (implode (lit "report_exn"))),
                                          Ident («namespace».Short (implode (lit "e")))])
                                      (Let (some (implode (lit " v9")))
                                        (Con none
                                          [Ident («namespace».Short (implode (lit "types"))),
                                            Ident («namespace».Short (implode (lit "new_types")))])
                                        (Let (some (implode (lit " v10")))
                                          (App Opapp
                                            [Ident («namespace».Short (implode (lit "roll_back"))),
                                              Ident («namespace».Short (implode (lit " v9")))])
                                          (Let (some (implode (lit " v12")))
                                            (Con none
                                              [Ident («namespace».Short (implode (lit "parse"))),
                                                Ident («namespace».Short (implode (lit " v10"))),
                                                Ident («namespace».Short (implode (lit "env"))),
                                                Ident («namespace».Short (implode (lit " v11"))),
                                                Lit (StrLit (implode []))])
                                            (App Opapp
                                              [Ident («namespace».Short (implode (lit "repl"))),
                                                Ident («namespace».Short (implode (lit " v12")))]))))),
                                  (Pcon (some («namespace».Short (implode (lit "Eval_result"))))
                                      [Pvar (implode (lit "new_env"))],
                                    Let (some (implode (lit " v13")))
                                      (App Opapp
                                        [Ident («namespace».Short (implode (lit "!"))),
                                          Ident
                                            («namespace».Long (implode (lit "Repl"))
                                              («namespace».Short (implode (lit "isEOF"))))])
                                      (If (Ident («namespace».Short (implode (lit " v13")))) (Con none [])
                                        (Let (some (implode (lit " v14")))
                                          (App Opapp
                                            [Ident («namespace».Short (implode (lit "!"))),
                                              Ident
                                                («namespace».Long (implode (lit "Repl"))
                                                  («namespace».Short (implode (lit "nextInput"))))])
                                          (Let (some (implode (lit " v17")))
                                            (Mat (Ident («namespace».Short (implode (lit " v14"))))
                                              [(Pcon (some («namespace».Short (implode (lit "Inl"))))
                                                    [Pvar (implode (lit "text"))],
                                                  Let (some (implode (lit " v15")))
                                                    (App Opapp
                                                      [Ident («namespace».Short (implode (lit "parse"))),
                                                        Ident («namespace».Short (implode (lit "text")))])
                                                    (Con none
                                                      [Ident («namespace».Short (implode (lit " v15"))),
                                                        Ident («namespace».Short (implode (lit "text")))])),
                                                (Pcon (some («namespace».Short (implode (lit "Inr"))))
                                                    [Pvar (implode (lit "decs"))],
                                                  Let (some (implode (lit " v16")))
                                                    (Con (some («namespace».Short (implode (lit "Inr"))))
                                                      [Ident («namespace».Short (implode (lit "decs")))])
                                                    (Con none
                                                      [Ident («namespace».Short (implode (lit " v16"))),
                                                        Lit (StrLit (implode []))]))])
                                            (Mat (Ident («namespace».Short (implode (lit " v17"))))
                                              [(Pcon none
                                                    [Pvar (implode (lit "parsed_input")),
                                                      Pvar (implode (lit "new_input"))],
                                                  Mat (Ident («namespace».Short (implode (lit "parsed_input"))))
                                                    [(Pcon (some («namespace».Short (implode (lit "Inl"))))
                                                          [Pvar (implode (lit "msg"))],
                                                        Let (some (implode (lit " v18")))
                                                          (App Opapp
                                                            [Ident («namespace».Short (implode (lit "report_error"))),
                                                              Ident («namespace».Short (implode (lit "msg")))])
                                                          (Let (some (implode (lit " v19")))
                                                            (Con none
                                                              [Ident («namespace».Short (implode (lit "parse"))),
                                                                Ident («namespace».Short (implode (lit "new_types"))),
                                                                Ident («namespace».Short (implode (lit "new_env"))),
                                                                Ident («namespace».Short (implode (lit " v18"))),
                                                                Lit (StrLit (implode []))])
                                                            (App Opapp
                                                              [Ident («namespace».Short (implode (lit "repl"))),
                                                                Ident («namespace».Short (implode (lit " v19")))]))),
                                                      (Pcon (some («namespace».Short (implode (lit "Inr"))))
                                                          [Pvar (implode (lit "new_decs"))],
                                                        Let (some (implode (lit " v20")))
                                                          (Con none
                                                            [Ident («namespace».Short (implode (lit "parse"))),
                                                              Ident («namespace».Short (implode (lit "new_types"))),
                                                              Ident («namespace».Short (implode (lit "new_env"))),
                                                              Ident («namespace».Short (implode (lit "new_decs"))),
                                                              Ident («namespace».Short (implode (lit "new_input")))])
                                                          (App Opapp
                                                            [Ident («namespace».Short (implode (lit "repl"))),
                                                              Ident
                                                                («namespace».Short
                                                                  (implode (lit " v20")))]))])])))))])))]))))])]
    (implode (lit "repl"))

/- HOL4: compiler_mainProg_env_16 = write «repl» repl_v compiler_mainProg_env_15 -/
def compiler_mainProg_env_16 : sem_env v := write (implode (lit "repl")) repl_v compiler_mainProg_env_15

/- HOL4: PAIR_TYPE ADDPRINTVALS_TYPE_NAMES_TYPE (PAIR_TYPE INFER_INF_ENV_TYPE NUM) repl_init_types
    repl_init_types_repl_init_types_v -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def repl_init_types_repl_init_types_v.spec (x : v) : Prop := PAIR_TYPE ADDPRINTVALS_TYPE_NAMES_TYPE (PAIR_TYPE INFER_INF_ENV_TYPE NUM) repl_init_types x
opaque repl_init_types_repl_init_types_v.witness : Subtype (fun x : v => (∃ y, repl_init_types_repl_init_types_v.spec y) → repl_init_types_repl_init_types_v.spec x) := HOL.Aux.specPick repl_init_types_repl_init_types_v.spec
def repl_init_types_repl_init_types_v : v := repl_init_types_repl_init_types_v.witness.val

/- HOL4: compiler_mainProg_env_17 = write «init_types» repl_init_types_repl_init_types_v compiler_mainProg_env_16 -/
def compiler_mainProg_env_17 : sem_env v :=
  write (implode (lit "init_types")) repl_init_types_repl_init_types_v compiler_mainProg_env_16

/- HOL4: compiler_mainprog_parse_cakeml_syntax_v =
  Closure (merge_env compiler_mainProg_env_17 init_env) «v6»
    (Mat
       (App Opapp
          [Var (Long «parserProg» (Short «parse_prog»));
           App Opapp [Var (Long «lexerProg» (Short «lexer_fun»)); App Explode [Var (Short «v6»)]]])
       [(Pcon (SOME (Long «parserProg» (Short «Success»))) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
         Con (SOME (Short «Inr»)) [Var (Short «v2»)]);
        (Pcon (SOME (Long «parserProg» (Short «Failure_1»))) [Pvar «v5»; Pvar «v4»],
         Con (SOME (Short «Inl»))
           [App Opapp
              [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «Parsing failed at »)];
               App Opapp
                 [App Opapp [Var (Short «compiler_common_locs_to_string»); Var (Short «v6»)];
                  Con (SOME (Short «Some»)) [Var (Short «v5»)]]]])]) -/
def compiler_mainprog_parse_cakeml_syntax_v : v :=
  Closure (merge_env compiler_mainProg_env_17 init_env) (implode (lit "v6"))
    (Mat
      (App Opapp
        [Ident («namespace».Long (implode (lit "parserProg")) («namespace».Short (implode (lit "parse_prog")))),
          App Opapp
            [Ident («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "lexer_fun")))),
              App Explode [Ident («namespace».Short (implode (lit "v6")))]]])
      [(Pcon (some («namespace».Long (implode (lit "parserProg")) («namespace».Short (implode (lit "Success")))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "Inr")))) [Ident («namespace».Short (implode (lit "v2")))]),
        (Pcon (some («namespace».Long (implode (lit "parserProg")) («namespace».Short (implode (lit "Failure_1")))))
            [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
          Con (some («namespace».Short (implode (lit "Inl"))))
            [App Opapp
                [App Opapp
                    [Ident («namespace».Long (implode (lit "String")) («namespace».Short (implode (lit "strcat")))),
                      Lit (StrLit (implode (lit "Parsing failed at ")))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "compiler_common_locs_to_string"))),
                          Ident («namespace».Short (implode (lit "v6")))],
                      Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "v5")))]]]])])

/- HOL4: compiler_mainProg_env_18 =
  write «parse_cakeml_syntax» compiler_mainprog_parse_cakeml_syntax_v compiler_mainProg_env_17 -/
def compiler_mainProg_env_18 : sem_env v :=
  write (implode (lit "parse_cakeml_syntax")) compiler_mainprog_parse_cakeml_syntax_v compiler_mainProg_env_17

/- HOL4: compiler_mainprog_boot_marker_v =
  Closure (merge_env compiler_mainProg_env_18 init_env) «v1»
    (If (App Opapp [App Opapp [Var (Long «List» (Short «member»)); Lit (StrLit «--candle»)]; Var (Short «v1»)])
       (Lit (StrLit «candle»)) (Lit (StrLit «»))) -/
def compiler_mainprog_boot_marker_v : v :=
  Closure (merge_env compiler_mainProg_env_18 init_env) (implode (lit "v1"))
    (If
      (App Opapp
        [App Opapp
            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "member")))),
              Lit (StrLit (implode (lit "--candle")))],
          Ident («namespace».Short (implode (lit "v1")))])
      (Lit (StrLit (implode (lit "candle")))) (Lit (StrLit (implode []))))

/- HOL4: compiler_mainProg_env_19 = write «boot_marker» compiler_mainprog_boot_marker_v compiler_mainProg_env_18 -/
def compiler_mainProg_env_19 : sem_env v :=
  write (implode (lit "boot_marker")) compiler_mainprog_boot_marker_v compiler_mainProg_env_18

/- HOL4: start_repl_v =
  Recclosure (merge_env compiler_mainProg_env_19 init_env)
    [(«start_repl»,«cl»,
      Let (SOME «parse») (Var (Short «parse_cakeml_syntax»))
        (Let (SOME «types») (Var (Short «init_types»))
           (Let (SOME «env») (Var (Short «repl_init_env»))
              (Let (SOME «decs») (Con (SOME (Short «[]»)) [])
                 (Let (SOME «input_str») (Lit (StrLit «»))
                    (Let (SOME « v0») (App Opapp [Var (Short «boot_marker»); Var (Short «cl»)])
                       (Let (SOME « v1») (Con (SOME (Short «Inl»)) [Var (Short « v0»)])
                          (Let NONE
                             (App Opapp
                                [App Opapp [Var (Short «:=»); Var (Long «Repl» (Short «nextInput»))]; Var (Short « v1»)])
                             (Let (SOME « v2»)
                                (Con NONE
                                   [Var (Short «parse»); Var (Short «types»); Var (Short «env»); Var (Short «decs»);
                                    Var (Short «input_str»)]) (App Opapp [Var (Short «repl»); Var (Short « v2»)]))))))))))]
    «start_repl» -/
def start_repl_v : v :=
  Recclosure (merge_env compiler_mainProg_env_19 init_env)
    [(implode (lit "start_repl"), implode (lit "cl"),
        Let (some (implode (lit "parse"))) (Ident («namespace».Short (implode (lit "parse_cakeml_syntax"))))
          (Let (some (implode (lit "types"))) (Ident («namespace».Short (implode (lit "init_types"))))
            (Let (some (implode (lit "env"))) (Ident («namespace».Short (implode (lit "repl_init_env"))))
              (Let (some (implode (lit "decs"))) (Con (some («namespace».Short (implode (lit "[]")))) [])
                (Let (some (implode (lit "input_str"))) (Lit (StrLit (implode [])))
                  (Let (some (implode (lit " v0")))
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "boot_marker"))),
                        Ident («namespace».Short (implode (lit "cl")))])
                    (Let (some (implode (lit " v1")))
                      (Con (some («namespace».Short (implode (lit "Inl"))))
                        [Ident («namespace».Short (implode (lit " v0")))])
                      (Let none
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit ":="))),
                                Ident
                                  («namespace».Long (implode (lit "Repl"))
                                    («namespace».Short (implode (lit "nextInput"))))],
                            Ident («namespace».Short (implode (lit " v1")))])
                        (Let (some (implode (lit " v2")))
                          (Con none
                            [Ident («namespace».Short (implode (lit "parse"))),
                              Ident («namespace».Short (implode (lit "types"))),
                              Ident («namespace».Short (implode (lit "env"))),
                              Ident («namespace».Short (implode (lit "decs"))),
                              Ident («namespace».Short (implode (lit "input_str")))])
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "repl"))),
                              Ident («namespace».Short (implode (lit " v2")))]))))))))))]
    (implode (lit "start_repl"))

/- HOL4: compiler_mainProg_env_20 = write «start_repl» start_repl_v compiler_mainProg_env_19 -/
def compiler_mainProg_env_20 : sem_env v :=
  write (implode (lit "start_repl")) start_repl_v compiler_mainProg_env_19

/- HOL4: run_interactive_repl_v =
  Recclosure (merge_env compiler_mainProg_env_20 init_env)
    [(«run_interactive_repl»,«»,
      Mat (Var (Short «»))
        [(Pcon NONE [Pvar «host»; Pvar «cl»],
          Let (SOME «cs») (App Opapp [Var (Long «Repl» (Short «charsFrom»)); Lit (StrLit «config_enc_str.txt»)])
            (Let (SOME «s1») (App Opapp [Var (Long «decodeProg» (Short «decode_backend_config»)); Var (Short «cs»)])
               (Let (SOME « v0») (App Opapp [Var (Short «compiler_fun»); Var (Short «host»)])
                  (Let (SOME « v1») (Con NONE [Var (Short «s1»); Var (Short « v0»)])
                     (Let NONE (App Opapp [Var (Short «eval_init_prim»); Var (Short « v1»)])
                        (App Opapp [Var (Short «start_repl»); Var (Short «cl»)]))))))])] «run_interactive_repl» -/
def run_interactive_repl_v : v :=
  Recclosure (merge_env compiler_mainProg_env_20 init_env)
    [(implode (lit "run_interactive_repl"), implode [],
        Mat (Ident («namespace».Short (implode [])))
          [(Pcon none [Pvar (implode (lit "host")), Pvar (implode (lit "cl"))],
              Let (some (implode (lit "cs")))
                (App Opapp
                  [Ident («namespace».Long (implode (lit "Repl")) («namespace».Short (implode (lit "charsFrom")))),
                    Lit (StrLit (implode (lit "config_enc_str.txt")))])
                (Let (some (implode (lit "s1")))
                  (App Opapp
                    [Ident
                        («namespace».Long (implode (lit "decodeProg"))
                          («namespace».Short (implode (lit "decode_backend_config")))),
                      Ident («namespace».Short (implode (lit "cs")))])
                  (Let (some (implode (lit " v0")))
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "compiler_fun"))),
                        Ident («namespace».Short (implode (lit "host")))])
                    (Let (some (implode (lit " v1")))
                      (Con none
                        [Ident («namespace».Short (implode (lit "s1"))),
                          Ident («namespace».Short (implode (lit " v0")))])
                      (Let none
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "eval_init_prim"))),
                            Ident («namespace».Short (implode (lit " v1")))])
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "start_repl"))),
                            Ident («namespace».Short (implode (lit "cl")))]))))))])]
    (implode (lit "run_interactive_repl"))

/- HOL4: compiler_mainProg_env_21 = write «run_interactive_repl» run_interactive_repl_v compiler_mainProg_env_20 -/
def compiler_mainProg_env_21 : sem_env v :=
  write (implode (lit "run_interactive_repl")) run_interactive_repl_v compiler_mainProg_env_20

/- HOL4: compiler_mainprog_has_repl_flag_v =
  Closure (merge_env compiler_mainProg_env_21 init_env) «v1»
    (Log Orelse (App Opapp [App Opapp [Var (Long «List» (Short «member»)); Lit (StrLit «--repl»)]; Var (Short «v1»)])
       (App Opapp [App Opapp [Var (Long «List» (Short «member»)); Lit (StrLit «--candle»)]; Var (Short «v1»)])) -/
def compiler_mainprog_has_repl_flag_v : v :=
  Closure (merge_env compiler_mainProg_env_21 init_env) (implode (lit "v1"))
    (Log Orelse
      (App Opapp
        [App Opapp
            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "member")))),
              Lit (StrLit (implode (lit "--repl")))],
          Ident («namespace».Short (implode (lit "v1")))])
      (App Opapp
        [App Opapp
            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "member")))),
              Lit (StrLit (implode (lit "--candle")))],
          Ident («namespace».Short (implode (lit "v1")))]))

/- HOL4: compiler_mainProg_env_22 = write «compiler_has_repl_flag» compiler_mainprog_has_repl_flag_v compiler_mainProg_env_21 -/
def compiler_mainProg_env_22 : sem_env v :=
  write (implode (lit "compiler_has_repl_flag")) compiler_mainprog_has_repl_flag_v compiler_mainProg_env_21

/- HOL4: main_host_v =
  Recclosure (merge_env compiler_mainProg_env_22 init_env)
    [(«main_host»,«»,
      Mat (Var (Short «»))
        [(Pcon NONE [Pvar «host»; Pvar «u»],
          Let (SOME « v0») (Con NONE [])
            (Let (SOME «cl») (App Opapp [Var (Long «CommandLine» (Short «arguments»)); Var (Short « v0»)])
               (Let (SOME « v1») (App Opapp [Var (Short «compiler_has_repl_flag»); Var (Short «cl»)])
                  (If (Var (Short « v1»))
                     (Let (SOME « v2») (Con NONE [Var (Short «host»); Var (Short «cl»)])
                        (App Opapp [Var (Short «run_interactive_repl»); Var (Short « v2»)]))
                     (Let (SOME « v3») (App Opapp [Var (Short «compiler_common_has_help_flag»); Var (Short «cl»)])
                        (If (Var (Short « v3»)) (App Opapp [Var (Short «print»); Var (Short «compiler_help_string»)])
                           (Let (SOME « v4»)
                              (App Opapp [Var (Short «compiler_common_has_version_flag»); Var (Short «cl»)])
                              (If (Var (Short « v4»))
                                 (App Opapp [Var (Short «print»); Var (Short «compiler_current_build_info_str»)])
                                 (Let (SOME « v6») (Con NONE [])
                                    (Let (SOME « v7»)
                                       (App Opapp [Var (Long «TextIO» (Short «openStdIn»)); Var (Short « v6»)])
                                       (Let (SOME « v8»)
                                          (App Opapp [Var (Long «TextIO» (Short «inputAll»)); Var (Short « v7»)])
                                          (Let (SOME « v9»)
                                             (App Opapp [Var (Long «String» (Short «explode»)); Var (Short « v8»)])
                                             (Let (SOME « v5»)
                                                (App Opapp
                                                   [App Opapp [Var (Short «host_args»); Var (Short «host»)];
                                                    Var (Short «cl»)])
                                                (Let (SOME « v10»)
                                                   (App Opapp
                                                      [App Opapp
                                                         [Var (Short «compiler_compile_main»); Var (Short « v5»)];
                                                       Var (Short « v9»)])
                                                   (Mat (Var (Short « v10»))
                                                      [(Pcon NONE [Pvar «c»; Pvar «e»],
                                                        Let NONE
                                                          (App Opapp [Var (Short «print_app_list»); Var (Short «c»)])
                                                          (Let NONE
                                                             (App Opapp
                                                                [App Opapp
                                                                   [Var (Long «TextIO» (Short «output»));
                                                                    Var (Long «TextIO» (Short «stdErr»))];
                                                                 Var (Short «e»)])
                                                             (App Opapp
                                                                [Var
                                                                   (Short
                                                                      «compiler_commonprog_nonzero_exit_code_for_error_msg»);
                                                                 Var (Short «e»)])))])))))))))))))))])] «main_host» -/
def main_host_v : v :=
  Recclosure (merge_env compiler_mainProg_env_22 init_env)
    [(implode (lit "main_host"), implode [],
        Mat (Ident («namespace».Short (implode [])))
          [(Pcon none [Pvar (implode (lit "host")), Pvar (implode (lit "u"))],
              Let (some (implode (lit " v0"))) (Con none [])
                (Let (some (implode (lit "cl")))
                  (App Opapp
                    [Ident
                        («namespace».Long (implode (lit "CommandLine"))
                          («namespace».Short (implode (lit "arguments")))),
                      Ident («namespace».Short (implode (lit " v0")))])
                  (Let (some (implode (lit " v1")))
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "compiler_has_repl_flag"))),
                        Ident («namespace».Short (implode (lit "cl")))])
                    (If (Ident («namespace».Short (implode (lit " v1"))))
                      (Let (some (implode (lit " v2")))
                        (Con none
                          [Ident («namespace».Short (implode (lit "host"))),
                            Ident («namespace».Short (implode (lit "cl")))])
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "run_interactive_repl"))),
                            Ident («namespace».Short (implode (lit " v2")))]))
                      (Let (some (implode (lit " v3")))
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "compiler_common_has_help_flag"))),
                            Ident («namespace».Short (implode (lit "cl")))])
                        (If (Ident («namespace».Short (implode (lit " v3"))))
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "print"))),
                              Ident («namespace».Short (implode (lit "compiler_help_string")))])
                          (Let (some (implode (lit " v4")))
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "compiler_common_has_version_flag"))),
                                Ident («namespace».Short (implode (lit "cl")))])
                            (If (Ident («namespace».Short (implode (lit " v4"))))
                              (App Opapp
                                [Ident («namespace».Short (implode (lit "print"))),
                                  Ident («namespace».Short (implode (lit "compiler_current_build_info_str")))])
                              (Let (some (implode (lit " v6"))) (Con none [])
                                (Let (some (implode (lit " v7")))
                                  (App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "TextIO"))
                                          («namespace».Short (implode (lit "openStdIn")))),
                                      Ident («namespace».Short (implode (lit " v6")))])
                                  (Let (some (implode (lit " v8")))
                                    (App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "TextIO"))
                                            («namespace».Short (implode (lit "inputAll")))),
                                        Ident («namespace».Short (implode (lit " v7")))])
                                    (Let (some (implode (lit " v9")))
                                      (App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "String"))
                                              («namespace».Short (implode (lit "explode")))),
                                          Ident («namespace».Short (implode (lit " v8")))])
                                      (Let (some (implode (lit " v5")))
                                        (App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "host_args"))),
                                                Ident («namespace».Short (implode (lit "host")))],
                                            Ident («namespace».Short (implode (lit "cl")))])
                                        (Let (some (implode (lit " v10")))
                                          (App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "compiler_compile_main"))),
                                                  Ident («namespace».Short (implode (lit " v5")))],
                                              Ident («namespace».Short (implode (lit " v9")))])
                                          (Mat (Ident («namespace».Short (implode (lit " v10"))))
                                            [(Pcon none [Pvar (implode (lit "c")), Pvar (implode (lit "e"))],
                                                Let none
                                                  (App Opapp
                                                    [Ident («namespace».Short (implode (lit "print_app_list"))),
                                                      Ident («namespace».Short (implode (lit "c")))])
                                                  (Let none
                                                    (App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "TextIO"))
                                                                («namespace».Short (implode (lit "output")))),
                                                            Ident
                                                              («namespace».Long (implode (lit "TextIO"))
                                                                («namespace».Short (implode (lit "stdErr"))))],
                                                        Ident («namespace».Short (implode (lit "e")))])
                                                    (App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode
                                                              (lit
                                                                "compiler_commonprog_nonzero_exit_code_for_error_msg"))),
                                                        Ident
                                                          («namespace».Short (implode (lit "e")))])))])))))))))))))))])]
    (implode (lit "main_host"))

/- HOL4: compiler_mainProg_env_23 = write «main_host» main_host_v compiler_mainProg_env_22 -/
def compiler_mainProg_env_23 : sem_env v :=
  write (implode (lit "main_host")) main_host_v compiler_mainProg_env_22

inductive eval_res (α β γ : Type) where
  | Compile_error (_ : α)
  | Eval_result (_ : β)
  | Eval_exn (_ : γ)
  deriving Inhabited

/- HOL4: ∀a0.
    semanticprimitives_ws_to_chars_side a0 ⇔
    ∀x2_v2_ x1_v1_. a0 = x2_v2_::x1_v1_ ⇒ (T ∧ w2n x2_v2_ < 256) ∧ semanticprimitives_ws_to_chars_side x1_v1_ -/
def semanticprimitives_ws_to_chars_side (a0 : List (word (Fin 8))) : Prop :=
  ∀ (x2_v2_ : word (Fin 8)) (x1_v1_ : List (word (Fin 8))),
    a0 = x2_v2_ :: x1_v1_ → (True ∧ w2n x2_v2_ < 256) ∧ semanticprimitives_ws_to_chars_side x1_v1_

end compiler_mainProg
