import CakeML.Compiler.Backend.Ag32.Ag32Config
import CakeML.Compiler.Backend.Ag32.ExportAg32
import CakeML.Compiler.Backend.Arm7.Arm7Config
import CakeML.Compiler.Backend.Arm7.ExportArm7
import CakeML.Compiler.Backend.Arm8.Arm8Config
import CakeML.Compiler.Backend.Arm8.ExportArm8
import CakeML.Compiler.Backend.Mips.ExportMips
import CakeML.Compiler.Backend.Mips.MipsConfig
import CakeML.Compiler.Backend.Riscv.ExportRiscv
import CakeML.Compiler.Backend.Riscv.RiscvConfig
import CakeML.Compiler.Backend.X64.ExportX64
import CakeML.Compiler.Backend.X64.X64Config
import CakeML.Compiler.Encoders.Ag32.Ag32Target
import CakeML.Compiler.Encoders.Arm7.Arm7Target
import CakeML.Compiler.Encoders.Arm8.Arm8Target
import CakeML.Compiler.Encoders.Mips.MipsTarget
import CakeML.Compiler.Encoders.Riscv.RiscvTarget
import CakeML.Compiler.Encoders.X64.X64Target
import CakeML.Compiler.Parsing.LexerImpl

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace compiler_common
open HOL
open ag32_config (ag32_backend_config)
open ag32_target (ag32_config)
open arm7_config (arm7_backend_config)
open arm7_target (arm7_config)
open arm8_config (arm8_backend_config)
open arm8_target (arm8_config)
open asm (arch_width arch_width_bits asm_config)
open backend_common (word_shift)
open clos_known (default_inline_factor default_max_body_size mk_config)
open clos_to_bvl (max_app_limit)
open data_to_word (Generational None Simple gc_kind shift_length)
open export_ag32 (ag32_export)
open export_arm7 (arm7_export)
open export_arm8 (arm8_export)
open export_mips (mips_export)
open export_riscv (riscv_export)
open export_x64 (x64_export)
open lexer_impl (num_from_dec_string_alt)
open location (Locs locn locs)
open mips_config (mips_backend_config)
open mips_target (mips_config)
open misc (app_list)
open mlint (num_to_str)
open mlstring (concat explode extract implode isPrefix mlstring strcat strlen strsub substring)
open presLang (tap_config)
open riscv_config (riscv_backend_config)
open riscv_target (riscv_config)
open x64_config (x64_backend_config)
open x64_target (x64_config)

/- HOL4: ∀h x. print_option h x = case x of NONE => «» | SOME y => h ^ « » ^ y ^ «\n» -/
def print_option (h : mlstring) (x : Option mlstring) : mlstring :=
  match x with
  | none => implode []
  | some y => strcat (strcat (strcat h (implode (lit " "))) y) (implode (lit "\n"))

/- HOL4: ∀s n.
    find_next_newline n s = if strlen s ≤ n then n else if strsub s n = #"\n" then n else find_next_newline (n + 1) s -/
def find_next_newline (n : Nat) (s : mlstring) : Nat :=
  if strlen s ≤ n then n else if strsub s n = CHR 10 then n else find_next_newline (n + 1) s

/- HOL4: ∀s n l.
    safe_substring s n l =
    (let k = strlen s in if k ≤ n then «» else if n + l ≤ k then substring s n l else substring s n (k − n)) -/
def safe_substring (s : mlstring) (n : Nat) (l : Nat) : mlstring :=
  let k := strlen s;
  if k ≤ n then implode [] else if n + l ≤ k then substring s n l else substring s n (k - n)

/- HOL4: ∀s n k.
    get_nth_line k s n =
    if k = 0 then (let n1 = find_next_newline n s in safe_substring s n (n1 − n))
    else get_nth_line (k − 1) s (find_next_newline n s + 1) -/
def get_nth_line (k : Nat) (s : mlstring) (n : Nat) : mlstring :=
  if k = 0 then
    let n1 := find_next_newline n s;
    safe_substring s n (n1 - n)
  else get_nth_line (k - 1) s (find_next_newline n s + 1)

/- HOL4: locs_to_string input NONE = «unknown location» ∧
  locs_to_string input (SOME (Locs startl endl)) =
  case startl of
    UNKNOWNpt => «unknown location»
  | EOFpt => «unknown location»
  | POSN r c =>
    (let
       line = get_nth_line r input 0;
       len = strlen line;
       stop = case endl of UNKNOWNpt => len | EOFpt => len | POSN r1 c1 => if r1 = r then c1 else len;
       underline = concat (REPLICATE c « » ++ REPLICATE (stop − c + 1) «^»)
     in
       concat [«line »; toString (r + 1); «\n\n»; line; «\n»; underline; «\n»]) -/
def locs_to_string : mlstring → Option locs → mlstring
  | input, none => implode (lit "unknown location")
  | input, some (Locs startl endl) =>
    match startl with
    | .POSN r c =>
      (let line := get_nth_line r input 0;
      let len := strlen line;
      let stop :=
        match endl with
        | .POSN r1 c1 => if r1 = r then c1 else len
        | _ => len;
      let underline := concat (APPEND (REPLICATE c (implode (lit " "))) (REPLICATE (stop - c + 1) (implode (lit "^"))));
      concat
        [implode (lit "line "), num_to_str (r + 1), implode (lit "\n\n"), line, implode (lit "\n"), underline,
          implode (lit "\n")])
    | _ => implode (lit "unknown location")

/- HOL4: ∀x. is_error_msg x ⇔ isPrefix «###» x -/
def is_error_msg (x : mlstring) : Prop := isPrefix (implode (lit "###")) x

/- HOL4: ∀str.
    parse_num str = (let str = explode str in if EVERY isDigit str then SOME (num_from_dec_string_alt str) else NONE) -/
def parse_num (str : mlstring) : Option Nat :=
  let str := explode str;
  if EVERY isDigit str then some (num_from_dec_string_alt str) else none

/- HOL4: ∀str. parse_bool str = if str = «true» then SOME T else if str = «false» then SOME F else NONE -/
def parse_bool (str : mlstring) : Option Prop :=
  if str = implode (lit "true") then some True else if str = implode (lit "false") then some False else none

/- HOL4: (∀flag. find_str flag [] = NONE) ∧
  ∀flag x xs. find_str flag (x::xs) = if isPrefix flag x then SOME (extract x (strlen flag) NONE) else find_str flag xs -/
def find_str : mlstring → List mlstring → Option mlstring
  | flag, [] => none
  | flag, x :: xs => if isPrefix flag x then some (extract x (strlen flag) none) else find_str flag xs

/- HOL4: (∀flag. find_strs flag [] = []) ∧
  ∀flag x xs.
    find_strs flag (x::xs) =
    if isPrefix flag x then extract x (strlen flag) NONE::find_strs flag xs else find_strs flag xs -/
def find_strs : mlstring → List mlstring → List mlstring
  | flag, [] => []
  | flag, x :: xs =>
    if isPrefix flag x then extract x (strlen flag) none :: find_strs flag xs else find_strs flag xs

/- HOL4: ∀flag ls default.
    find_bool flag ls default =
    case find_str flag ls of
      NONE => INL default
    | SOME rest =>
      case parse_bool rest of
        NONE => INR (concat [«Unable to parse as bool: »; rest; « for flag: »; flag])
      | SOME b => INL b -/
def find_bool (flag : mlstring) (ls : List mlstring) (default : Prop) : Prop ⊕ mlstring :=
  match find_str flag ls with
  | none => Sum.inl default
  | some rest =>
    match parse_bool rest with
    | none => Sum.inr (concat [implode (lit "Unable to parse as bool: "), rest, implode (lit " for flag: "), flag])
    | some b => Sum.inl b

/- HOL4: ∀flag ls default.
    find_num flag ls default =
    case find_str flag ls of
      NONE => INL default
    | SOME rest =>
      case parse_num rest of
        NONE => INR (concat [«Unable to parse as num: »; rest; « for flag: »; flag])
      | SOME n => INL n -/
def find_num (flag : mlstring) (ls : List mlstring) (default : Nat) : Nat ⊕ mlstring :=
  match find_str flag ls with
  | none => Sum.inl default
  | some rest =>
    match parse_num rest with
    | none => Sum.inr (concat [implode (lit "Unable to parse as num: "), rest, implode (lit " for flag: "), flag])
    | some n => Sum.inl n

/- HOL4: (∀n. get_err_str (INL n) = «») ∧ ∀n. get_err_str (INR n) = concat [n; «\n»] -/
def get_err_str {α : Type} : α ⊕ mlstring → mlstring
  | Sum.inl n => implode []
  | Sum.inr n => concat [n, implode (lit "\n")]

/- HOL4: parse_num_list [] = INL [] ∧
  ∀x xs.
    parse_num_list (x::xs) =
    case parse_num x of
      NONE => INR (concat [«Unable to parse as num: »; x])
    | SOME n => case parse_num_list xs of INL ns => INL (n::ns) | INR s => INR s -/
def parse_num_list : List mlstring → List Nat ⊕ mlstring
  | [] => Sum.inl []
  | x :: xs =>
    match parse_num x with
    | none => Sum.inr (concat [implode (lit "Unable to parse as num: "), x])
    | some n =>
      match parse_num_list xs with
      | .inl ns => Sum.inl (n :: ns)
      | .inr s => Sum.inr s

/- HOL4: (∀acc xs. comma_tokens acc xs "" = if NULL xs then acc else acc ++ [implode xs]) ∧
  ∀acc xs c cs.
    comma_tokens acc xs (STRING c cs) =
    if c = #"," then comma_tokens (acc ++ if NULL xs then [] else [implode xs]) "" cs
    else comma_tokens acc (STRCAT xs (STRING c "")) cs -/
def comma_tokens : List mlstring → List char → List char → List mlstring
  | acc, xs, [] => if NULL xs then acc else APPEND acc [implode xs]
  | acc, xs, c :: cs =>
    if c = CHR 44 then comma_tokens (APPEND acc (if NULL xs then [] else [implode xs])) [] cs
    else comma_tokens acc (APPEND xs [c]) cs

/- HOL4: ∀str. parse_nums str = parse_num_list (comma_tokens [] "" (explode str)) -/
def parse_nums (str : mlstring) : List Nat ⊕ mlstring := parse_num_list (comma_tokens [] [] (explode str))

/- HOL4: ∀ls clos.
    parse_clos_conf ls clos =
    (let
       multi = find_bool «--multi=» ls clos.do_mti;
       known = find_bool «--known=» ls (IS_SOME clos.known_conf);
       inline_factor = find_num «--inline_factor=» ls default_inline_factor;
       call = find_bool «--call=» ls clos.do_call;
       maxapp =
         case find_num «--max_app=» ls clos.max_app of
           INL n => if 0 < n ∧ n ≤ max_app_limit then INL n else INR «--max_app must be between 1 and 1000»
         | INR v3 => INR v3
     in
       case (multi,known,inline_factor,call,maxapp) of
         (INL v7,INL T,INL v23,INL v31,INL v35) =>
           (let
              max_body_size = find_num «--max_body_size=» ls (default_max_body_size v35 v23)
            in
              case max_body_size of
                INL x =>
                  INL (clos with <|do_mti := v7; known_conf := SOME (mk_config x v23); do_call := v31; max_app := v35|>)
              | INR v3 => INR (concat [get_err_str max_body_size]))
       | (INL v7,INL F,INL v23,INL v31,INL v35) =>
         INL (clos with <|do_mti := v7; known_conf := NONE; do_call := v31; max_app := v35|>)
       | (INL v7,INL v15,INL v23,INL v31,INR v36) =>
         INR
           (concat
              [get_err_str multi; get_err_str known; get_err_str inline_factor; get_err_str call; get_err_str maxapp])
       | (INL v7,INL v15,INL v23,INR v32,v28) =>
         INR
           (concat
              [get_err_str multi; get_err_str known; get_err_str inline_factor; get_err_str call; get_err_str maxapp])
       | (INL v7,INL v15,INR v24,v20) =>
         INR
           (concat
              [get_err_str multi; get_err_str known; get_err_str inline_factor; get_err_str call; get_err_str maxapp])
       | (INL v7,INR v16,v12) =>
         INR
           (concat
              [get_err_str multi; get_err_str known; get_err_str inline_factor; get_err_str call; get_err_str maxapp])
       | (INR v8,v4) =>
         INR
           (concat
              [get_err_str multi; get_err_str known; get_err_str inline_factor; get_err_str call; get_err_str maxapp])) -/
def parse_clos_conf (ls : List mlstring) (clos : clos_to_bvl.config) : clos_to_bvl.config ⊕ mlstring :=
  let multi := find_bool (implode (lit "--multi=")) ls (clos_to_bvl.config.do_mti clos);
  let known := find_bool (implode (lit "--known=")) ls (IS_SOME (clos_to_bvl.config.known_conf clos));
  let inline_factor := find_num (implode (lit "--inline_factor=")) ls default_inline_factor;
  let call := find_bool (implode (lit "--call=")) ls (clos_to_bvl.config.do_call clos);
  let maxapp :=
    match find_num (implode (lit "--max_app=")) ls (clos_to_bvl.config.max_app clos) with
    | .inl n =>
      if 0 < n ∧ n ≤ max_app_limit then Sum.inl n else Sum.inr (implode (lit "--max_app must be between 1 and 1000"))
    | .inr v3 => Sum.inr v3;
  match (multi, known, inline_factor, call, maxapp) with
  | (v2, v4) =>
    match v2 with
    | .inl v7 =>
      (match v4 with
      | (v11, v12) =>
        match v11 with
        | .inl v15 =>
          (match v12 with
          | (v19, v20) =>
            match v19 with
            | .inl v23 =>
              (match v20 with
              | (v27, v28) =>
                match v27 with
                | .inl v31 =>
                  (match v28 with
                  | .inl v35 =>
                    (if v15 then
                      let max_body_size :=
                        find_num (implode (lit "--max_body_size=")) ls (default_max_body_size v35 v23);
                      match max_body_size with
                      | .inl x =>
                        Sum.inl
                          (clos_to_bvl.config.do_mti_fupd (K v7)
                            (clos_to_bvl.config.known_conf_fupd (K (some (mk_config x v23)))
                              (clos_to_bvl.config.do_call_fupd (K v31) (clos_to_bvl.config.max_app_fupd (K v35) clos))))
                      | .inr _ => Sum.inr (concat [get_err_str max_body_size])
                    else
                      Sum.inl
                        (clos_to_bvl.config.do_mti_fupd (K v7)
                          (clos_to_bvl.config.known_conf_fupd (K none)
                            (clos_to_bvl.config.do_call_fupd (K v31) (clos_to_bvl.config.max_app_fupd (K v35) clos)))))
                  | .inr _ =>
                    Sum.inr
                      (concat
                        [get_err_str multi, get_err_str known, get_err_str inline_factor, get_err_str call,
                          get_err_str maxapp]))
                | .inr _ =>
                  Sum.inr
                    (concat
                      [get_err_str multi, get_err_str known, get_err_str inline_factor, get_err_str call,
                        get_err_str maxapp]))
            | .inr _ =>
              Sum.inr
                (concat
                  [get_err_str multi, get_err_str known, get_err_str inline_factor, get_err_str call,
                    get_err_str maxapp]))
        | .inr _ =>
          Sum.inr
            (concat
              [get_err_str multi, get_err_str known, get_err_str inline_factor, get_err_str call, get_err_str maxapp]))
    | .inr _ =>
      Sum.inr
        (concat [get_err_str multi, get_err_str known, get_err_str inline_factor, get_err_str call, get_err_str maxapp])

/- HOL4: ∀ls bvl.
    parse_bvl_conf ls bvl =
    (let
       inlinesz = find_num «--inline_size=» ls bvl.inline_size_limit;
       expcut = find_num «--exp_cut=» ls bvl.exp_cut;
       tmc = find_bool «--tmc=» ls bvl.do_tmc;
       tailrec = find_bool «--tailrec=» ls bvl.do_tailrec;
       splitmain = find_bool «--split=» ls bvl.split_main_at_seq
     in
       case (inlinesz,expcut,splitmain,tmc,tailrec) of
         (INL i,INL e,INL m,INL do_tmc,INL do_tailrec) =>
           INL
             (bvl with
              <|inline_size_limit := i; exp_cut := e; split_main_at_seq := m; do_tmc := do_tmc;
                do_tailrec := do_tailrec|>)
       | (INL i,INL e,INL m,INL do_tmc,INR v35) =>
         INR
           (concat
              [get_err_str inlinesz; get_err_str expcut; get_err_str splitmain; get_err_str tmc; get_err_str tailrec])
       | (INL i,INL e,INL m,INR v31,v27) =>
         INR
           (concat
              [get_err_str inlinesz; get_err_str expcut; get_err_str splitmain; get_err_str tmc; get_err_str tailrec])
       | (INL i,INL e,INR v23,v19) =>
         INR
           (concat
              [get_err_str inlinesz; get_err_str expcut; get_err_str splitmain; get_err_str tmc; get_err_str tailrec])
       | (INL i,INR v15,v11) =>
         INR
           (concat
              [get_err_str inlinesz; get_err_str expcut; get_err_str splitmain; get_err_str tmc; get_err_str tailrec])
       | (INR v7,v3) =>
         INR
           (concat
              [get_err_str inlinesz; get_err_str expcut; get_err_str splitmain; get_err_str tmc; get_err_str tailrec])) -/
def parse_bvl_conf (ls : List mlstring) (bvl : bvl_to_bvi.config) : bvl_to_bvi.config ⊕ mlstring :=
  let inlinesz :=
    find_num (implode (lit "--inline_size=")) ls (bvl_to_bvi.recordtype.config.seldef.inline_size_limit bvl);
  let expcut := find_num (implode (lit "--exp_cut=")) ls (bvl_to_bvi.recordtype.config.seldef.exp_cut bvl);
  let tmc := find_bool (implode (lit "--tmc=")) ls (bvl_to_bvi.recordtype.config.seldef.do_tmc bvl);
  let tailrec := find_bool (implode (lit "--tailrec=")) ls (bvl_to_bvi.recordtype.config.seldef.do_tailrec bvl);
  let splitmain := find_bool (implode (lit "--split=")) ls (bvl_to_bvi.recordtype.config.seldef.split_main_at_seq bvl);
  match (inlinesz, expcut, splitmain, tmc, tailrec) with
  | (v2, v3) =>
    match v2 with
    | .inl i =>
      (match v3 with
      | (v10, v11) =>
        match v10 with
        | .inl e =>
          (match v11 with
          | (v18, v19) =>
            match v18 with
            | .inl m =>
              (match v19 with
              | (v26, v27) =>
                match v26 with
                | .inl do_tmc =>
                  (match v27 with
                  | .inl do_tailrec =>
                    Sum.inl
                      (bvl_to_bvi.recordtype.config.seldef.inline_size_limit_fupd (K i)
                        (bvl_to_bvi.recordtype.config.seldef.exp_cut_fupd (K e)
                          (bvl_to_bvi.recordtype.config.seldef.split_main_at_seq_fupd (K m)
                            (bvl_to_bvi.recordtype.config.seldef.do_tmc_fupd (K do_tmc)
                              (bvl_to_bvi.recordtype.config.seldef.do_tailrec_fupd (K do_tailrec) bvl)))))
                  | .inr _ =>
                    Sum.inr
                      (concat
                        [get_err_str inlinesz, get_err_str expcut, get_err_str splitmain, get_err_str tmc,
                          get_err_str tailrec]))
                | .inr _ =>
                  Sum.inr
                    (concat
                      [get_err_str inlinesz, get_err_str expcut, get_err_str splitmain, get_err_str tmc,
                        get_err_str tailrec]))
            | .inr _ =>
              Sum.inr
                (concat
                  [get_err_str inlinesz, get_err_str expcut, get_err_str splitmain, get_err_str tmc,
                    get_err_str tailrec]))
        | .inr _ =>
          Sum.inr
            (concat
              [get_err_str inlinesz, get_err_str expcut, get_err_str splitmain, get_err_str tmc, get_err_str tailrec]))
    | .inr _ =>
      Sum.inr
        (concat [get_err_str inlinesz, get_err_str expcut, get_err_str splitmain, get_err_str tmc, get_err_str tailrec])

/- HOL4: ∀ls wtw.
    parse_wtw_conf ls wtw =
    (let
       regalg = find_num «--reg_alg=» ls wtw.reg_alg
     in
       case regalg of INL r => INL (wtw with reg_alg := r) | INR s => INR (get_err_str regalg)) -/
def parse_wtw_conf (ls : List mlstring) (wtw : word_to_word.config) : word_to_word.config ⊕ mlstring :=
  let regalg := find_num (implode (lit "--reg_alg=")) ls (word_to_word.recordtype.config.seldef.reg_alg wtw);
  match regalg with
  | .inl r => Sum.inl (word_to_word.recordtype.config.seldef.reg_alg_fupd (K r) wtw)
  | .inr _ => Sum.inr (get_err_str regalg)

/- HOL4: ∀ls default.
    parse_gc ls default =
    case find_str «--gc=» ls of
      NONE => INL default
    | SOME «none» => INL None
    | SOME «simple» => INL Simple
    | SOME rest =>
      if isPrefix «gen» rest then
        case parse_nums (extract rest (strlen «gen») NONE) of
          INL ls => INL (Generational ls)
        | INR s => INR (concat [«Error parsing GenGC argument: »; s])
      else INR (concat [«Unrecognized GC option: »; rest]) -/
def parse_gc (ls : List mlstring) (default : gc_kind) : gc_kind ⊕ mlstring :=
  match find_str (implode (lit "--gc=")) ls with
  | none => Sum.inl default
  | some rest =>
    if rest = implode (lit "none") then Sum.inl None
    else
      if rest = implode (lit "simple") then Sum.inl Simple
      else
        if isPrefix (implode (lit "gen")) rest then
          match parse_nums (extract rest (strlen (implode (lit "gen"))) none) with
          | .inl ls => Sum.inl (Generational ls)
          | .inr s => Sum.inr (concat [implode (lit "Error parsing GenGC argument: "), s])
        else Sum.inr (concat [implode (lit "Unrecognized GC option: "), rest])


/- HOL4: ∀ls data.
    parse_data_conf ls data =
    (let
       tag_bits = find_num «--tag_bits=» ls data.tag_bits;
       len_bits = find_num «--len_bits=» ls data.len_bits;
       pad_bits = find_num «--pad_bits=» ls data.pad_bits;
       len_size = find_num «--len_size=» ls data.len_size;
       empty_FFI' = find_bool «--emit_empty_ffi=» ls data.call_empty_ffi;
       gc' = parse_gc ls data.gc_kind
     in
       case (tag_bits,len_bits,pad_bits,len_size,gc',empty_FFI') of
         (INL tb,INL lb,INL pb,INL ls,INL gc,INL empty_FFI) =>
           INL
             (data with
              <|tag_bits := tb; len_bits := lb; pad_bits := pb; len_size := ls; gc_kind := gc;
                call_empty_ffi := empty_FFI|>)
       | (INL tb,INL lb,INL pb,INL ls,INL gc,INR v43) =>
         INR
           (concat
              [get_err_str tag_bits; get_err_str len_bits; get_err_str pad_bits; get_err_str len_size; get_err_str gc';
               get_err_str empty_FFI'])
       | (INL tb,INL lb,INL pb,INL ls,INR v39,v35) =>
         INR
           (concat
              [get_err_str tag_bits; get_err_str len_bits; get_err_str pad_bits; get_err_str len_size; get_err_str gc';
               get_err_str empty_FFI'])
       | (INL tb,INL lb,INL pb,INR v31,v27) =>
         INR
           (concat
              [get_err_str tag_bits; get_err_str len_bits; get_err_str pad_bits; get_err_str len_size; get_err_str gc';
               get_err_str empty_FFI'])
       | (INL tb,INL lb,INR v23,v19) =>
         INR
           (concat
              [get_err_str tag_bits; get_err_str len_bits; get_err_str pad_bits; get_err_str len_size; get_err_str gc';
               get_err_str empty_FFI'])
       | (INL tb,INR v15,v11) =>
         INR
           (concat
              [get_err_str tag_bits; get_err_str len_bits; get_err_str pad_bits; get_err_str len_size; get_err_str gc';
               get_err_str empty_FFI'])
       | (INR v7,v3) =>
         INR
           (concat
              [get_err_str tag_bits; get_err_str len_bits; get_err_str pad_bits; get_err_str len_size; get_err_str gc';
               get_err_str empty_FFI'])) -/
def parse_data_conf (ls : List mlstring) (data : data_to_word.config) : data_to_word.config ⊕ mlstring :=
  let tag_bits := find_num (implode (lit "--tag_bits=")) ls (data_to_word.recordtype.config.seldef.tag_bits data);
  let len_bits := find_num (implode (lit "--len_bits=")) ls (data_to_word.recordtype.config.seldef.len_bits data);
  let pad_bits := find_num (implode (lit "--pad_bits=")) ls (data_to_word.recordtype.config.seldef.pad_bits data);
  let len_size := find_num (implode (lit "--len_size=")) ls (data_to_word.recordtype.config.seldef.len_size data);
  let empty_FFI' :=
    find_bool (implode (lit "--emit_empty_ffi=")) ls (data_to_word.recordtype.config.seldef.call_empty_ffi data);
  let gc' := parse_gc ls (data_to_word.recordtype.config.seldef.gc_kind data);
  match (tag_bits, len_bits, pad_bits, len_size, gc', empty_FFI') with
  | (v2, v3) =>
    match v2 with
    | .inl tb =>
      (match v3 with
      | (v10, v11) =>
        match v10 with
        | .inl lb =>
          (match v11 with
          | (v18, v19) =>
            match v18 with
            | .inl pb =>
              (match v19 with
              | (v26, v27) =>
                match v26 with
                | .inl ls =>
                  (match v27 with
                  | (v34, v35) =>
                    match v34 with
                    | .inl gc =>
                      (match v35 with
                      | .inl empty_FFI =>
                        Sum.inl
                          (data_to_word.recordtype.config.seldef.tag_bits_fupd (K tb)
                            (data_to_word.recordtype.config.seldef.len_bits_fupd (K lb)
                              (data_to_word.recordtype.config.seldef.pad_bits_fupd (K pb)
                                (data_to_word.recordtype.config.seldef.len_size_fupd (K ls)
                                  (data_to_word.recordtype.config.seldef.gc_kind_fupd (K gc)
                                    (data_to_word.recordtype.config.seldef.call_empty_ffi_fupd (K empty_FFI) data))))))
                      | .inr _ =>
                        Sum.inr
                          (concat
                            [get_err_str tag_bits, get_err_str len_bits, get_err_str pad_bits, get_err_str len_size,
                              get_err_str gc', get_err_str empty_FFI']))
                    | .inr _ =>
                      Sum.inr
                        (concat
                          [get_err_str tag_bits, get_err_str len_bits, get_err_str pad_bits, get_err_str len_size,
                            get_err_str gc', get_err_str empty_FFI']))
                | .inr _ =>
                  Sum.inr
                    (concat
                      [get_err_str tag_bits, get_err_str len_bits, get_err_str pad_bits, get_err_str len_size,
                        get_err_str gc', get_err_str empty_FFI']))
            | .inr _ =>
              Sum.inr
                (concat
                  [get_err_str tag_bits, get_err_str len_bits, get_err_str pad_bits, get_err_str len_size,
                    get_err_str gc', get_err_str empty_FFI']))
        | .inr _ =>
          Sum.inr
            (concat
              [get_err_str tag_bits, get_err_str len_bits, get_err_str pad_bits, get_err_str len_size, get_err_str gc',
                get_err_str empty_FFI']))
    | .inr _ =>
      Sum.inr
        (concat
          [get_err_str tag_bits, get_err_str len_bits, get_err_str pad_bits, get_err_str len_size, get_err_str gc',
            get_err_str empty_FFI'])

/- HOL4: ∀ls stack.
    parse_stack_conf ls stack =
    (let
       jump = find_bool «--jump=» ls stack.jump;
       perf = find_bool «--perf_callgraph=» ls stack.perf_calls
     in
       case (jump,perf) of
         (INL j,INL p) => INL (stack with <|jump := j; perf_calls := p|>)
       | (INL j,INR v7) => INR v7
       | (INR s,v1) => INR s) -/
def parse_stack_conf (ls : List mlstring) (stack : stack_to_lab.config) : stack_to_lab.config ⊕ mlstring :=
  let jump := find_bool (implode (lit "--jump=")) ls (stack_to_lab.recordtype.config.seldef.jump stack);
  let perf := find_bool (implode (lit "--perf_callgraph=")) ls (stack_to_lab.recordtype.config.seldef.perf_calls stack);
  match (jump, perf) with
  | (v, v1) =>
    match v with
    | .inl j =>
      (match v1 with
      | .inl p =>
        Sum.inl
          (stack_to_lab.recordtype.config.seldef.jump_fupd (K j)
            (stack_to_lab.recordtype.config.seldef.perf_calls_fupd (K p) stack))
      | .inr v7 => Sum.inr v7)
    | .inr s => Sum.inr s

/- HOL4: ∀ls stack. parse_tap_conf ls stack = INL <|explore_flag := MEM «--explore» ls|> -/
def parse_tap_conf {α : Type} (ls : List mlstring) (stack : β) : tap_config ⊕ α :=
  Sum.inl (tap_config.explore_flag_fupd (K (MEM (implode (lit "--explore")) ls)) ARB)

/- HOL4: ∀ls lab.
    parse_lab_conf ls lab =
    (let
       hs = find_num «--hash_size=» ls lab.hash_size
     in
       case hs of INL r => INL (lab with hash_size := r) | INR s => INR s) -/
def parse_lab_conf (ls : List mlstring) (lab : lab_to_target.config) : lab_to_target.config ⊕ mlstring :=
  let hs := find_num (implode (lit "--hash_size=")) ls (lab_to_target.config.hash_size lab);
  match hs with
  | .inl r => Sum.inl (lab_to_target.config.hash_size_fupd (K r) lab)
  | .inr s => Sum.inr s

/- HOL4: ∀ls conf.
    extend_conf ls conf =
    (let
       clos' = parse_clos_conf ls conf.clos_conf;
       bvl' = parse_bvl_conf ls conf.bvl_conf;
       wtw' = parse_wtw_conf ls conf.word_to_word_conf;
       data' = parse_data_conf ls conf.data_conf;
       stack' = parse_stack_conf ls conf.stack_conf;
       tap' = parse_tap_conf ls conf.tap_conf;
       lab' = parse_lab_conf ls conf.lab_conf
     in
       case (clos',bvl',wtw',data',stack',tap',lab') of
         (INL clos,INL bvl,INL wtw,INL data,INL stack,INL tap,INL lab) =>
           INL
             (conf with
              <|clos_conf := clos; bvl_conf := bvl; word_to_word_conf := wtw; data_conf := data; stack_conf := stack;
                tap_conf := tap; lab_conf := lab|>)
       | (INL clos,INL bvl,INL wtw,INL data,INL stack,INL tap,INR v51) =>
         INR
           (concat
              [get_err_str clos'; get_err_str bvl'; get_err_str wtw'; get_err_str data'; get_err_str stack';
               get_err_str tap'; get_err_str lab'])
       | (INL clos,INL bvl,INL wtw,INL data,INL stack,INR v47,v43) =>
         INR
           (concat
              [get_err_str clos'; get_err_str bvl'; get_err_str wtw'; get_err_str data'; get_err_str stack';
               get_err_str tap'; get_err_str lab'])
       | (INL clos,INL bvl,INL wtw,INL data,INR v39,v35) =>
         INR
           (concat
              [get_err_str clos'; get_err_str bvl'; get_err_str wtw'; get_err_str data'; get_err_str stack';
               get_err_str tap'; get_err_str lab'])
       | (INL clos,INL bvl,INL wtw,INR v31,v27) =>
         INR
           (concat
              [get_err_str clos'; get_err_str bvl'; get_err_str wtw'; get_err_str data'; get_err_str stack';
               get_err_str tap'; get_err_str lab'])
       | (INL clos,INL bvl,INR v23,v19) =>
         INR
           (concat
              [get_err_str clos'; get_err_str bvl'; get_err_str wtw'; get_err_str data'; get_err_str stack';
               get_err_str tap'; get_err_str lab'])
       | (INL clos,INR v15,v11) =>
         INR
           (concat
              [get_err_str clos'; get_err_str bvl'; get_err_str wtw'; get_err_str data'; get_err_str stack';
               get_err_str tap'; get_err_str lab'])
       | (INR v7,v3) =>
         INR
           (concat
              [get_err_str clos'; get_err_str bvl'; get_err_str wtw'; get_err_str data'; get_err_str stack';
               get_err_str tap'; get_err_str lab'])) -/
def extend_conf (ls : List mlstring) (conf : backend.config) : backend.config ⊕ mlstring :=
  let clos' := parse_clos_conf ls (backend.config.clos_conf conf);
  let bvl' := parse_bvl_conf ls (backend.config.bvl_conf conf);
  let wtw' := parse_wtw_conf ls (backend.config.word_to_word_conf conf);
  let data' := parse_data_conf ls (backend.config.data_conf conf);
  let stack' := parse_stack_conf ls (backend.config.stack_conf conf);
  let tap' := parse_tap_conf ls (backend.config.tap_conf conf);
  let lab' := parse_lab_conf ls (backend.config.lab_conf conf);
  match (clos', bvl', wtw', data', stack', tap', lab') with
  | (v2, v3) =>
    match v2 with
    | .inl clos =>
      (match v3 with
      | (v10, v11) =>
        match v10 with
        | .inl bvl =>
          (match v11 with
          | (v18, v19) =>
            match v18 with
            | .inl wtw =>
              (match v19 with
              | (v26, v27) =>
                match v26 with
                | .inl data =>
                  (match v27 with
                  | (v34, v35) =>
                    match v34 with
                    | .inl stack =>
                      (match v35 with
                      | (v42, v43) =>
                        match v42 with
                        | .inl tap =>
                          (match v43 with
                          | .inl lab =>
                            Sum.inl
                              (backend.config.clos_conf_fupd (K clos)
                                (backend.config.bvl_conf_fupd (K bvl)
                                  (backend.config.word_to_word_conf_fupd (K wtw)
                                    (backend.config.data_conf_fupd (K data)
                                      (backend.config.stack_conf_fupd (K stack)
                                        (backend.config.tap_conf_fupd (K tap)
                                          (backend.config.lab_conf_fupd (K lab) conf)))))))
                          | .inr _ =>
                            Sum.inr
                              (concat
                                [get_err_str clos', get_err_str bvl', get_err_str wtw', get_err_str data',
                                  get_err_str stack', get_err_str tap', get_err_str lab']))
                        | .inr _ =>
                          Sum.inr
                            (concat
                              [get_err_str clos', get_err_str bvl', get_err_str wtw', get_err_str data',
                                get_err_str stack', get_err_str tap', get_err_str lab']))
                    | .inr _ =>
                      Sum.inr
                        (concat
                          [get_err_str clos', get_err_str bvl', get_err_str wtw', get_err_str data', get_err_str stack',
                            get_err_str tap', get_err_str lab']))
                | .inr _ =>
                  Sum.inr
                    (concat
                      [get_err_str clos', get_err_str bvl', get_err_str wtw', get_err_str data', get_err_str stack',
                        get_err_str tap', get_err_str lab']))
            | .inr _ =>
              Sum.inr
                (concat
                  [get_err_str clos', get_err_str bvl', get_err_str wtw', get_err_str data', get_err_str stack',
                    get_err_str tap', get_err_str lab']))
        | .inr _ =>
          Sum.inr
            (concat
              [get_err_str clos', get_err_str bvl', get_err_str wtw', get_err_str data', get_err_str stack',
                get_err_str tap', get_err_str lab']))
    | .inr _ =>
      Sum.inr
        (concat
          [get_err_str clos', get_err_str bvl', get_err_str wtw', get_err_str data', get_err_str stack',
            get_err_str tap', get_err_str lab'])

/- HOL4: ∀ls.
    parse_target ls =
    case find_str «--target=» ls of
      NONE => INL (x64_backend_config,x64_export,x64_config)
    | SOME «x64» => INL (x64_backend_config,x64_export,x64_config)
    | SOME «arm8» => INL (arm8_backend_config,arm8_export,arm8_config)
    | SOME «mips» => INL (mips_backend_config,mips_export,mips_config)
    | SOME «riscv» => INL (riscv_backend_config,riscv_export,riscv_config)
    | SOME «arm7» => INL (arm7_backend_config,arm7_export,arm7_config)
    | SOME «ag32» => INL (ag32_backend_config,ag32_export,ag32_config)
    | SOME rest => INR (concat [«Unrecognized target option: »; rest]) -/
def parse_target (ls : List mlstring) : backend.config ×
    (List mlstring →
        List (word (Fin 8)) →
          List Nat → List (mlstring × Nat × Nat) → List mlstring → Prop → Prop → app_list mlstring) ×
      asm_config ⊕
  mlstring :=
  match find_str (implode (lit "--target=")) ls with
  | none => Sum.inl (x64_backend_config, x64_export, x64_config)
  | some rest =>
    if rest = implode (lit "x64") then Sum.inl (x64_backend_config, x64_export, x64_config)
    else
      if rest = implode (lit "arm8") then Sum.inl (arm8_backend_config, arm8_export, arm8_config)
      else
        if rest = implode (lit "mips") then Sum.inl (mips_backend_config, mips_export, mips_config)
        else
          if rest = implode (lit "riscv") then Sum.inl (riscv_backend_config, riscv_export, riscv_config)
          else
            if rest = implode (lit "arm7") then Sum.inl (arm7_backend_config, arm7_export, arm7_config)
            else
              if rest = implode (lit "ag32") then Sum.inl (ag32_backend_config, ag32_export, ag32_config)
              else Sum.inr (concat [implode (lit "Unrecognized target option: "), rest])

/- HOL4: ∀ls. has_version_flag ls ⇔ MEM «--version» ls -/
def has_version_flag (ls : List mlstring) : Prop := MEM (implode (lit "--version")) ls

/- HOL4: ∀ls. has_help_flag ls ⇔ MEM «--help» ls -/
def has_help_flag (ls : List mlstring) : Prop := MEM (implode (lit "--help")) ls

/- HOL4: ∀td out. add_tap_output td out = if td = Nil then out else td -/
def add_tap_output (td : app_list mlstring) (out : app_list mlstring) : app_list mlstring :=
  if td = app_list.Nil then out else td

end compiler_common

namespace compiler_common
open HOL
open asm (arch_width_bits)
open data_to_word (shift_length)
open backend_common

/- HOL4: ∀c. conf_ok_check (:α) c ⇔
      arch_width_bits c.arch_width = dimindex (:α) ∧ shift_length c < dimindex (:α) ∧
      shift (dimindex (:α)) ≤ shift_length c ∧ c.len_size ≠ 0 ∧ c.len_size + 9 < dimindex (:α) -/
def conf_ok_check (α : Type) (c : data_to_word.config) : Prop :=
  arch_width_bits c.arch_width = dimindex α ∧ shift_length c < dimindex α ∧
    backend_common.word_shift (dimindex α) ≤ shift_length c ∧ c.len_size ≠ 0 ∧ c.len_size + 9 < dimindex α

end compiler_common
