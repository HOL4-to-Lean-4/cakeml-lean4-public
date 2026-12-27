import CakeML.Basis.BasisProg
import CakeML.Compiler.Backend.BackendPasses
import CakeML.Compiler.CompilerCommon
import CakeML.Compiler.Inference.Infer
import CakeML.Compiler.Parsing.CmlParse

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace compiler
open HOL
open TextIOProof (add_stdo)
open ast (NoLocs dec)
open ast_sexp (from_dec_list to_dec_list)
open backend (ffinames_to_string_list)
open backend_passes (compile_tap)
open basisProg (basis)
open cmlParse (parse_prog)
open compiler_common (add_tap_output extend_conf find_bool get_err_str has_help_flag has_version_flag locs_to_string parse_target)
open ffi (ffiname)
open fsFFI (IO_fs)
open fsFFIProps (fastForwardFD)
open infer (inf_env inf_env_to_types_string infertype_prog init_config)
open lexer_fun (lexer_fun)
open location (POSN locn)
open misc (app_list append the)
open ml_monadBase (M_failure M_success exc)
open ml_translator (MEMBER)
open mlsexp (parse sexp sexp_to_string)
open mlstring (concat empty_ffi implode mlstring strcat strlen strsub)
open peg (pegresult)
open tokens (token)

/- HOL4: current_build_info_str =
  «The CakeML compiler\n\nVersion details:\nWed Dec 16 06:31:47 2026 UTC\n\nCakeML: 080a3bdd0ff444663865436b59819714452f969d\nHOL4:   5da890e716bb47caff1dd1adb23f074a83dd9ec2\nPolyML: Poly/ML 5.9.2 Release    RTS version: X86_64-5.9.2 (Git version v5.9.2)\n» -/
def current_build_info_str : mlstring :=
  implode
    (lit
      "The CakeML compiler\n\nVersion details:\nWed Dec 16 06:31:47 2026 UTC\n\nCakeML: 080a3bdd0ff444663865436b59819714452f969d\nHOL4:   5da890e716bb47caff1dd1adb23f074a83dd9ec2\nPolyML: Poly/ML 5.9.2 Release    RTS version: X86_64-5.9.2 (Git version v5.9.2)\n")


/- HOL4: ast_locs_to_string input (SOME (Locs (r1,c1) (r2,c2))) =
  locs_to_string input (SOME (Locs (POSN (Num (ABS r1)) (Num (ABS c1))) (POSN (Num (ABS r2)) (Num (ABS c2))))) ∧
  ast_locs_to_string input NONE = locs_to_string input NONE ∧
  ast_locs_to_string input (SOME NoLocs) = locs_to_string input NONE -/
def ast_locs_to_string : mlstring → Option ast.locs → mlstring
  | input, some (ast.Locs (r1, c1) (r2, c2)) =>
    locs_to_string input (some (location.Locs (POSN (Num (ABS r1)) (Num (ABS c1))) (POSN (Num (ABS r2)) (Num (ABS c2)))))
  | input, none => locs_to_string input none
  | input, some NoLocs => locs_to_string input none

/- HOL4: ∀input.
    parse_sexp_input input =
    (let
       err = «Parsing of sexp syntax failed: »
     in
       case parse input of
         INL (perr,v3) => INL (err ^ perr)
       | INR (x,v5) => case to_dec_list x of NONE => INL (err ^ «to_dec_list returned NONE») | SOME x => INR x) -/
def parse_sexp_input (input : List char) : mlstring ⊕ List dec :=
  let err := implode (lit "Parsing of sexp syntax failed: ");
  match parse input with
  | .inl v =>
    (match v with
    | (perr, _) => Sum.inl (strcat err perr))
  | .inr v1 =>
    match v1 with
    | (x, _) =>
      match to_dec_list x with
      | none => Sum.inl (strcat err (implode (lit "to_dec_list returned NONE")))
      | some x => Sum.inr x

/- HOL4: ∀input.
    parse_cml_input input =
    case parse_prog (lexer_fun input) of
      Success v x v2 => INR x
    | Failure l v4 => INL («Parsing failed at » ^ locs_to_string (implode input) (SOME l)) -/
def parse_cml_input (input : List char) : mlstring ⊕ List dec :=
  match parse_prog (lexer_fun input) with
  | .Success _ x _ => Sum.inr x
  | .Failure l _ => Sum.inl (strcat (implode (lit "Parsing failed at ")) (locs_to_string (implode input) (some l)))

inductive compile_error where
  | ParseError (_ : mlstring)
  | TypeError (_ : mlstring)
  | AssembleError
  | ConfigError (_ : mlstring)
  deriving Inhabited

structure config where
  inferencer_config : inf_env
  backend_config : backend.config
  asm_config : asm.asm_config
  input_is_sexp : Prop
  exclude_prelude : Prop
  skip_type_inference : Prop
  only_print_types : Prop
  only_print_sexp : Prop

/- HOL4: ∀c prelude input.
    compile c prelude input =
    (let
       _0 = empty_ffi «finished: start up»
     in
       case if c.input_is_sexp then parse_sexp_input input else parse_cml_input input of
         INL msg => (M_failure (ParseError msg),Nil)
       | INR prog =>
         (let
            _1 = empty_ffi «finished: lexing and parsing»;
            full_prog = if c.exclude_prelude then prog else prelude ++ prog
          in
            case
              if c.skip_type_inference then M_success c.inferencer_config
              else infertype_prog c.inferencer_config full_prog
            of
              M_success ic =>
                (let
                   _2 = empty_ffi «finished: type inference»
                 in
                   if c.only_print_types then
                     (M_failure (TypeError (concat ([«\n»] ++ inf_env_to_types_string ic ++ [«\n»]))),Nil)
                   else if c.only_print_sexp then
                     (M_failure (TypeError («\n» ^ sexp_to_string (from_dec_list full_prog))),Nil)
                   else
                     case compile_tap c.asm_config c.backend_config full_prog of
                       (NONE,td) => (M_failure AssembleError,td)
                     | (SOME (bytes,data,c),td) => (M_success (bytes,data,c),td))
            | M_failure (locs,msg) =>
              (M_failure (TypeError (concat [msg; « at »; ast_locs_to_string (implode input) locs])),Nil))) -/
def compile (c : config) (prelude : List dec) (input : List char) : exc (List (word (Fin 8)) × List Nat × backend.config) compile_error × app_list mlstring :=
  let _0 := empty_ffi (implode (lit "finished: start up"));
  match if config.input_is_sexp c then parse_sexp_input input else parse_cml_input input with
  | .inl msg => (M_failure (compile_error.ParseError msg), app_list.Nil)
  | .inr prog =>
    let _1 := empty_ffi (implode (lit "finished: lexing and parsing"));
    let full_prog := if config.exclude_prelude c then prog else APPEND prelude prog;
    match
      if config.skip_type_inference c then M_success (config.inferencer_config c)
      else infertype_prog (config.inferencer_config c) full_prog with
    | .M_success ic =>
      (let _2 := empty_ffi (implode (lit "finished: type inference"));
      if config.only_print_types c then
        (M_failure
            (compile_error.TypeError
              (concat (APPEND (APPEND [implode (lit "\n")] (inf_env_to_types_string ic)) [implode (lit "\n")]))),
          app_list.Nil)
      else
        if config.only_print_sexp c then
          (M_failure (compile_error.TypeError (strcat (implode (lit "\n")) (sexp_to_string (from_dec_list full_prog)))),
            app_list.Nil)
        else
          match compile_tap (config.asm_config c) (config.backend_config c) full_prog with
          | (v, td) =>
            match v with
            | none => (M_failure compile_error.AssembleError, td)
            | some v2 =>
              match v2 with
              | (bytes, v4) =>
                match v4 with
                | (data, c) => (M_success (bytes, data, c), td))
    | .M_failure v3 =>
      match v3 with
      | (locs, msg) =>
        (M_failure
            (compile_error.TypeError (concat [msg, implode (lit " at "), ast_locs_to_string (implode input) locs])),
          app_list.Nil)

/- HOL4: (∀s. error_to_str (ParseError s) = concat [«### ERROR: parse error\n»; s; «\n»]) ∧
  (∀s. error_to_str (TypeError s) =
       if if strlen s = 0 then T else if strsub s 0 = #"\n" then F else T then
         concat [«### ERROR: type error\n»; s; «\n»]
       else s) ∧ (∀s. error_to_str (ConfigError s) = concat [«### ERROR: config error\n»; s; «\n»]) ∧
  error_to_str AssembleError = «### ERROR: assembly error\n» -/
def error_to_str : compile_error → mlstring
  | compile_error.ParseError s => concat [implode (lit "### ERROR: parse error\n"), s, implode (lit "\n")]
  | compile_error.TypeError s =>
    if if strlen s = 0 then True else if strsub s 0 = CHR 10 then False else True then
      concat [implode (lit "### ERROR: type error\n"), s, implode (lit "\n")]
    else s
  | compile_error.ConfigError s =>
    concat [implode (lit "### ERROR: config error\n"), s, implode (lit "\n")]
  | compile_error.AssembleError => implode (lit "### ERROR: assembly error\n")

/- HOL4: ∀ls.
    parse_top_config ls =
    (let
       sexp' = find_bool «--sexp=» ls F;
       prelude' = find_bool «--exclude_prelude=» ls F;
       typeinference' = find_bool «--skip_type_inference=» ls F;
       sexpprint = MEMBER «--print_sexp» ls;
       onlyprinttypes = MEMBER «--types» ls;
       mainreturn' = find_bool «--main_return=» ls F
     in
       case (sexp',prelude',typeinference',mainreturn') of
         (INL sexp,INL prelude'',INL typeinference,INL mainreturn) =>
           INL (sexp,prelude'',typeinference,onlyprinttypes,sexpprint,mainreturn)
       | (INL sexp,INL prelude'',INL typeinference,INR v27) =>
         INR (concat [get_err_str sexp'; get_err_str prelude'; get_err_str typeinference'; get_err_str mainreturn'])
       | (INL sexp,INL prelude'',INR v23,v19) =>
         INR (concat [get_err_str sexp'; get_err_str prelude'; get_err_str typeinference'; get_err_str mainreturn'])
       | (INL sexp,INR v15,v11) =>
         INR (concat [get_err_str sexp'; get_err_str prelude'; get_err_str typeinference'; get_err_str mainreturn'])
       | (INR v7,v3) =>
         INR (concat [get_err_str sexp'; get_err_str prelude'; get_err_str typeinference'; get_err_str mainreturn'])) -/
def parse_top_config (ls : List mlstring) : Prop × Prop × Prop × Prop × Prop × Prop ⊕ mlstring :=
  let sexp' := find_bool (implode (lit "--sexp=")) ls False;
  let prelude' := find_bool (implode (lit "--exclude_prelude=")) ls False;
  let typeinference' := find_bool (implode (lit "--skip_type_inference=")) ls False;
  let sexpprint := MEMBER (implode (lit "--print_sexp")) ls;
  let onlyprinttypes := MEMBER (implode (lit "--types")) ls;
  let mainreturn' := find_bool (implode (lit "--main_return=")) ls False;
  match (sexp', prelude', typeinference', mainreturn') with
  | (v2, v3) =>
    match v2 with
    | .inl sexp =>
      (match v3 with
      | (v10, v11) =>
        match v10 with
        | .inl prelude'' =>
          (match v11 with
          | (v18, v19) =>
            match v18 with
            | .inl typeinference =>
              (match v19 with
              | .inl mainreturn => Sum.inl (sexp, prelude'', typeinference, onlyprinttypes, sexpprint, mainreturn)
              | .inr _ =>
                Sum.inr
                  (concat
                    [get_err_str sexp', get_err_str prelude', get_err_str typeinference', get_err_str mainreturn']))
            | .inr _ =>
              Sum.inr
                (concat [get_err_str sexp', get_err_str prelude', get_err_str typeinference', get_err_str mainreturn']))
        | .inr _ =>
          Sum.inr
            (concat [get_err_str sexp', get_err_str prelude', get_err_str typeinference', get_err_str mainreturn']))
    | .inr _ =>
      Sum.inr (concat [get_err_str sexp', get_err_str prelude', get_err_str typeinference', get_err_str mainreturn'])

/- HOL4: format_compiler_result bytes_export (M_failure err) = (List [],error_to_str err) ∧
  format_compiler_result bytes_export (M_success (bytes,data,c)) =
  (bytes_export (the [] c.lab_conf.ffi_names) bytes data,«») -/
def format_compiler_result : (List ffiname → List (word (Fin 8)) → List Nat → app_list mlstring) → exc (List (word (Fin 8)) × List Nat × backend.config) compile_error → app_list mlstring × mlstring
  | bytes_export, M_failure err => (app_list.List [], error_to_str err)
  | bytes_export, M_success (bytes, data, c) =>
    (bytes_export (the [] (lab_to_target.config.ffi_names (backend.config.lab_conf c))) bytes data, implode [])

/- HOL4: ∀cl input.
    compile_main cl input =
    (let
       confexp = parse_target cl;
       topconf = parse_top_config cl
     in
       case (confexp,topconf) of
         (INL (conf,export,aconf),INL (sexp,prelude',typeinfer,onlyprinttypes,sexpprint,mainret)) =>
           (let
              ext_conf' = extend_conf cl conf
            in
              case ext_conf' of
                INL ext_conf =>
                  (let
                     compiler_conf =
                       <|inferencer_config := init_config; backend_config := ext_conf; asm_config := aconf;
                         input_is_sexp := sexp; exclude_prelude := prelude'; skip_type_inference := typeinfer;
                         only_print_types := onlyprinttypes; only_print_sexp := sexpprint|>
                   in
                     case compile compiler_conf basis input of
                       (M_success (bytes,data,c),td) =>
                         (add_tap_output td
                            (export (ffinames_to_string_list (the [] c.lab_conf.ffi_names)) bytes data c.symbols
                               c.exported mainret F),«»)
                     | (M_failure err,td) => (add_tap_output td (List []),error_to_str err))
              | INR err => (List [],error_to_str (ConfigError (get_err_str ext_conf'))))
       | (INL v9,INR v14) => (List [],error_to_str (ConfigError (concat [get_err_str confexp; get_err_str topconf])))
       | (INR v10,v6) => (List [],error_to_str (ConfigError (concat [get_err_str confexp; get_err_str topconf])))) -/
def compile_main (cl : List mlstring) (input : List char) : app_list mlstring × mlstring :=
  let confexp := parse_target cl;
  let topconf := parse_top_config cl;
  match (confexp, topconf) with
  | (v4, v6) =>
    match v4 with
    | .inl v9 =>
      (match v6 with
      | .inl v13 =>
        (match v13 with
        | (sexp, v18) =>
          match v18 with
          | (prelude', v22) =>
            match v22 with
            | (typeinfer, v26) =>
              match v26 with
              | (onlyprinttypes, v30) =>
                match v30 with
                | (sexpprint, mainret) =>
                  match v9 with
                  | (conf, v38) =>
                    match v38 with
                    | («export», aconf) =>
                      let ext_conf' := extend_conf cl conf;
                      match ext_conf' with
                      | .inl ext_conf =>
                        (let compiler_conf :=
                          {
                            only_print_sexp := sexpprint, only_print_types := onlyprinttypes,
                            skip_type_inference := typeinfer, exclude_prelude := prelude', input_is_sexp := sexp,
                            asm_config := aconf, backend_config := ext_conf, inferencer_config := init_config :
                            config };
                        match compile compiler_conf basis input with
                        | (v, td) =>
                          match v with
                          | .M_success v2 =>
                            (match v2 with
                            | (bytes, v5) =>
                              match v5 with
                              | (data, c) =>
                                (add_tap_output td
                                    («export»
                                      (ffinames_to_string_list
                                        (the [] (lab_to_target.config.ffi_names (backend.config.lab_conf c))))
                                      bytes data (backend.config.symbols c) (backend.config.exported c) mainret False),
                                  implode []))
                          | .M_failure err => (add_tap_output td (app_list.List []), error_to_str err))
                      | .inr _ => (app_list.List [], error_to_str (compile_error.ConfigError (get_err_str ext_conf'))))
      | .inr _ =>
        (app_list.List [],
          error_to_str (compile_error.ConfigError (concat [get_err_str confexp, get_err_str topconf]))))
    | .inr _ =>
      (app_list.List [], error_to_str (compile_error.ConfigError (concat [get_err_str confexp, get_err_str topconf])))


end compiler

namespace compiler
open HOL
open mlstring

/- HOL4: help_string = the same text as a string literal -/
def help_string : mlstring :=
  implode (lit "\nUsage:  cake [OPTIONS] < input_file > output_file\n\nThe cake executable is usually invoked as shown above. The different\nOPTIONS are described in the OPTIONS listing below.\n\nOne can also run the cake execuable as follows to print a listing of\nthe type of each top-level binding (including the bindings made in\nthe standard basis library).\n\nUsage:  cake --types < input_file\n\nOne can invoke the cake executable to print this help message (--help)\nor version information (--version) without an input_file:\n\nUsage:  cake --version\nUsage:  cake --help\n\nOPTIONS:\n\n  --repl        starts an interactive read-eval-print loop; all other\n                flags are ignored, when the --repl flag is present\n\n  --reg_alg=N   N is a natural number that specifies the register\n                allocation algorithm to use:\n                   0   - simple allocator, no spill heuristics\n                   1   - simple allocator, spill heuristics\n                   2   - IRC allocator, no spill heuristics (default)\n                   3   - IRC allocator, spill heuristics\n                   >=4 - linear scan allocator\n\n  --gc=G        specifies garbage collector type; here G is one of:\n                   none   - no garbage collector is used\n                   simple - a non-generational Cheney (default)\n                   genN   - a generational Cheney garbage collector is\n                            used; the size of the nursery generation is\n                            N machine words (example: --gc=gen5000)\n\n  --target=T    specifies that compilation should produce code for target\n                T, where T can be one of x64, arm8, mips, riscv, arm7\n                and ag32. The default is x64.\n\n  --sexp=B      B can be either true or false; here false means that the\n                input will be parsed as normal CakeML concrete syntax;\n                true means that the input is parsed as an s-expression.\n\n  --print_sexp  causes the cake to print the given program in\n                s-expression format; with this option, the compiler\n                does not generate machine code.\n\n  --exclude_prelude=B   here B can be either true or false; the default\n                is false; setting this to true causes the compiler not\n                to include the standard basis library.\n\n  --skip_type_inference=B   here B can be either true or false; the\n                default is false; true will make the compiler skip\n                type inference. There are no gurantees of safety if\n                the type inferencer is skipped.\n\n  --explore     outputs intermediate forms of the compiled program\n\n  --main_return=B   here B can be either true or false; the default is\n                false; setting this to true causes the main function to\n                return to caller instead of exit; this option is\n                required to use multiple entry points.\n\nADDITIONAL OPTIONS:\n\nOptimisations can be configured using the following advanced options.\n\n  --jump=B    true means conditional jumps to be used for out-of-stack checks\n  --multi=B   true means clos_to_bvl phase is to use multi optimisation\n  --known=B   true means clos_to_bvl phase is to use known optimisation\n  --call=B    true means clos_to_bvl phase is to use call optimisation\n  --tmc=B     true means tail-call modulo cons optimisations is used\n  --tailrec=B true means attempts to turn functions into tail-rec form\n  --inline_factor=N  threshold used by for ClosLang inliner in known pass\n  --max_body_size=N  threshold used by for ClosLang inliner in known pass\n  --max_app=N   max number of optimised curried applications in multi pass (1 to 1000)\n  --inline_size=N  threshold used by for BVL inliner pass\n  --exp_cut=N  threshold for when to cut large expression into subfunctions\n  --split=B  true means main expression will be split at sequencing (;)\n  --tag_bits=N  number of tag bits in every pointer\n  --len_bits=N  number of length bits in every pointer\n  --pad_bits=N  number of zero padding in every pointer\n  --len_size=N  size of length field in heap object header cells\n  --emit_empty_ffi=B  true emits debugging FFI calls for use with DEBUG_FFI\n  --hash_size=N  size of the memoization table used by instruction encoder\n  --perf_callgraph=B  unverified: emit C-stack shadowing so `perf record\n                --call-graph fp` produces correct call graphs (x64 only)\n\n")

end compiler

namespace compiler
open HOL
open TextIOProof (add_stdo)
open compiler_common (has_help_flag has_version_flag)
open fsFFI (IO_fs)
open fsFFIProps (fastForwardFD)
open misc (app_list append)
open mlstring (concat mlstring)

/- HOL4: ∀cl inp fs.
    full_compile cl inp fs =
    if has_help_flag cl then add_stdout fs help_string
    else if has_version_flag cl then add_stdout fs current_build_info_str
    else (let (out,err) = compile_main cl inp in add_stderr (add_stdout (fastForwardFD fs 0) (concat (append out))) err) -/
def full_compile (cl : List mlstring) (inp : List char) (fs : IO_fs) : IO_fs :=
  if has_help_flag cl then add_stdo 1 (lit "stdout") fs help_string
  else
    if has_version_flag cl then add_stdo 1 (lit "stdout") fs current_build_info_str
    else
      let (out, err) := compile_main cl inp;
      add_stdo 2 (lit "stderr") (add_stdo 1 (lit "stdout") (fastForwardFD fs 0) (concat (append out))) err

end compiler
