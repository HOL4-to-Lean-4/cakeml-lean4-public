import CakeML.Prelude.M16Library

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace «export»
open HOL
open misc (SmartAppend app_list)
open mlint (num_to_str toString)
open mlstring (chr_to_str concat explode implode mlstring strcat)
open regexp_compiler (vector)

/- HOL4: (∀f. split16 f [] = Nil) ∧
  ∀v3 v2 f.
    split16 f (v2::v3) = (let xs1 = TAKE 16 (v2::v3); xs2 = DROP 16 (v2::v3) in SmartAppend (f xs1) (split16 f xs2)) -/
def split16 {α β : Type} : (List β → app_list α) → List β → app_list α
  | f, [] => app_list.Nil
  | f, v2 :: v3 =>
    let xs1 := TAKE 16 (v2 :: v3);
    let xs2 := DROP 16 (v2 :: v3);
    SmartAppend (f xs1) (split16 f xs2)
  termination_by _ x => sizeOf x
  decreasing_by all_goals hol_decreasing

/- HOL4: preamble =
  [«/* Preprocessor to get around Mac OS, Windows, and Linux differences in naming and calling conventions */\n»; «\n»;
   «#if defined(__APPLE__)\n»; «# define cdecl(s) _##s\n»; «#else\n»; «# define cdecl(s) s\n»; «#endif\n»; «\n»;
   «#if defined(__APPLE__)\n»; «# define wcdecl(s) _##s\n»; «#elif defined(__WIN32)\n»;
   «# define wcdecl(s) windows_##s\n»; «#else\n»; «# define wcdecl(s) s\n»; «#endif\n»; «\n»;
   «#if defined(__APPLE__)\n»; «# define wcml(s) s\n»; «#elif defined(__WIN32)\n»; «# define wcml(s) windows_##s\n»;
   «#else\n»; «# define wcml(s) s\n»; «#endif\n»; «\n»; «#if defined(__APPLE__)\n»; «.macro _makesym name, base, len\n»;
   «.set \\name, cake_main+\\base\n»; «.endm\n»; «# define makesym(name,base,len) _makesym name, base, len\n»;
   «#elif defined(__WIN32)\n»; «.macro _makesym name, base, len\n»; «.set \\name, cake_main+\\base\n»; «.endm\n»;
   «# define makesym(name,base,len) _makesym name, base, len\n»; «#else\n»; «.macro _makesym name, base, len\n»;
   «.local \\name\n»; «.set \\name, cake_main+\\base\n»; «.size \\name, \\len\n»; «.type \\name, function\n»; «.endm\n»;
   «# define makesym(name,base,len) _makesym name, base, len\n»; «#endif\n»; «\n»;
   «#define DATA_BUFFER_SIZE 16777216\n»; «#define CODE_BUFFER_SIZE  5242880\n»; «\n»; «     .file        \"cake.S\"\n»;
   «\n»; «/* The generated code does not need an executable stack */\n»; «#if defined(__ELF__)\n»;
   «     .section .note.GNU-stack,\"\",%progbits\n»; «#endif\n»; «\n»] -/
def preamble : List mlstring :=
  [implode
      (lit
        "/* Preprocessor to get around Mac OS, Windows, and Linux differences in naming and calling conventions */\n"),
    implode (lit "\n"), implode (lit "#if defined(__APPLE__)\n"), implode (lit "# define cdecl(s) _##s\n"),
    implode (lit "#else\n"), implode (lit "# define cdecl(s) s\n"), implode (lit "#endif\n"), implode (lit "\n"),
    implode (lit "#if defined(__APPLE__)\n"), implode (lit "# define wcdecl(s) _##s\n"),
    implode (lit "#elif defined(__WIN32)\n"), implode (lit "# define wcdecl(s) windows_##s\n"), implode (lit "#else\n"),
    implode (lit "# define wcdecl(s) s\n"), implode (lit "#endif\n"), implode (lit "\n"),
    implode (lit "#if defined(__APPLE__)\n"), implode (lit "# define wcml(s) s\n"),
    implode (lit "#elif defined(__WIN32)\n"), implode (lit "# define wcml(s) windows_##s\n"), implode (lit "#else\n"),
    implode (lit "# define wcml(s) s\n"), implode (lit "#endif\n"), implode (lit "\n"),
    implode (lit "#if defined(__APPLE__)\n"), implode (lit ".macro _makesym name, base, len\n"),
    implode (lit ".set \\name, cake_main+\\base\n"), implode (lit ".endm\n"),
    implode (lit "# define makesym(name,base,len) _makesym name, base, len\n"),
    implode (lit "#elif defined(__WIN32)\n"), implode (lit ".macro _makesym name, base, len\n"),
    implode (lit ".set \\name, cake_main+\\base\n"), implode (lit ".endm\n"),
    implode (lit "# define makesym(name,base,len) _makesym name, base, len\n"), implode (lit "#else\n"),
    implode (lit ".macro _makesym name, base, len\n"), implode (lit ".local \\name\n"),
    implode (lit ".set \\name, cake_main+\\base\n"), implode (lit ".size \\name, \\len\n"),
    implode (lit ".type \\name, function\n"), implode (lit ".endm\n"),
    implode (lit "# define makesym(name,base,len) _makesym name, base, len\n"), implode (lit "#endif\n"),
    implode (lit "\n"), implode (lit "#define DATA_BUFFER_SIZE 16777216\n"),
    implode (lit "#define CODE_BUFFER_SIZE  5242880\n"), implode (lit "\n"),
    implode (lit "     .file        \"cake.S\"\n"), implode (lit "\n"),
    implode (lit "/* The generated code does not need an executable stack */\n"),
    implode (lit "#if defined(__ELF__)\n"), implode (lit "     .section .note.GNU-stack,\"\",%progbits\n"),
    implode (lit "#endif\n"), implode (lit "\n")]

/- HOL4: ∀word_directive ret.
    data_section word_directive ret =
    MAP (λn. implode (STRCAT n "\n"))
      (["     .data"; "     .p2align 3"; STRCAT (STRCAT "cdecl(cml_heap): " word_directive) " 0";
        STRCAT (STRCAT "cdecl(cml_stack): " word_directive) " 0";
        STRCAT (STRCAT "cdecl(cml_stackend): " word_directive) " 0"] ++
       (if ret then
          [STRCAT (STRCAT "ret_base: " word_directive) " 0"; STRCAT (STRCAT "ret_stack: " word_directive) " 0";
           STRCAT (STRCAT "ret_stackend: " word_directive) " 0"; STRCAT (STRCAT "can_enter: " word_directive) " 0"]
        else []) ++ ["     .p2align 3"; "cake_bitmaps:"]) -/
def data_section (word_directive : List char) (ret : Prop) : List mlstring :=
  MAP (fun n => implode (APPEND n (lit "\n")))
    (APPEND
      (APPEND
        [lit "     .data", lit "     .p2align 3", APPEND (APPEND (lit "cdecl(cml_heap): ") word_directive) (lit " 0"),
          APPEND (APPEND (lit "cdecl(cml_stack): ") word_directive) (lit " 0"),
          APPEND (APPEND (lit "cdecl(cml_stackend): ") word_directive) (lit " 0")]
        (if ret then
          [APPEND (APPEND (lit "ret_base: ") word_directive) (lit " 0"),
            APPEND (APPEND (lit "ret_stack: ") word_directive) (lit " 0"),
            APPEND (APPEND (lit "ret_stackend: ") word_directive) (lit " 0"),
            APPEND (APPEND (lit "can_enter: ") word_directive) (lit " 0")]
        else []))
      [lit "     .p2align 3", lit "cake_bitmaps:"])

/- HOL4: data_buffer =
  MAP (λn. implode (STRCAT n "\n"))
    ["     .globl cdecl(cake_bitmaps_buffer_begin)"; "cdecl(cake_bitmaps_buffer_begin):"; "#if defined(EVAL)";
     "     .space DATA_BUFFER_SIZE"; "#endif"; "     .globl cdecl(cake_bitmaps_buffer_end)";
     "cdecl(cake_bitmaps_buffer_end):"] -/
def data_buffer : List mlstring :=
  MAP (fun n => implode (APPEND n (lit "\n")))
    [lit "     .globl cdecl(cake_bitmaps_buffer_begin)", lit "cdecl(cake_bitmaps_buffer_begin):",
      lit "#if defined(EVAL)", lit "     .space DATA_BUFFER_SIZE", lit "#endif",
      lit "     .globl cdecl(cake_bitmaps_buffer_end)", lit "cdecl(cake_bitmaps_buffer_end):"]

/- HOL4: code_buffer =
  MAP (λn. implode (STRCAT n "\n"))
    ["     .globl cdecl(cake_codebuffer_begin)"; "cdecl(cake_codebuffer_begin):"; "#if defined(EVAL)";
     "     .space CODE_BUFFER_SIZE"; "#endif"; "     .p2align 12"; "     .globl cdecl(cake_codebuffer_end)";
     "cdecl(cake_codebuffer_end):"; "     .space 4096"] -/
def code_buffer : List mlstring :=
  MAP (fun n => implode (APPEND n (lit "\n")))
    [lit "     .globl cdecl(cake_codebuffer_begin)", lit "cdecl(cake_codebuffer_begin):", lit "#if defined(EVAL)",
      lit "     .space CODE_BUFFER_SIZE", lit "#endif", lit "     .p2align 12",
      lit "     .globl cdecl(cake_codebuffer_end)", lit "cdecl(cake_codebuffer_end):", lit "     .space 4096"]

/- HOL4: comm_strlit = «,» -/
def comm_strlit : mlstring := implode (lit ",")

/- HOL4: newl_strlit = «\n» -/
def newl_strlit : mlstring := implode (lit "\n")

/- HOL4: ∀x f.
    comma_cat f x =
    case x of [] => [newl_strlit] | [x'] => [f x'; newl_strlit] | x'::v4::v5 => f x'::comm_strlit::comma_cat f (v4::v5) -/
def comma_cat {α : Type} (f : α → mlstring) (x : List α) : List mlstring :=
  match x with
  | [] => [newl_strlit]
  | x' :: v1 =>
    match v1 with
    | [] => [f x', newl_strlit]
    | v4 :: v5 => f x' :: comm_strlit :: comma_cat f (v4 :: v5)

/- HOL4: ∀word_directive to_string ls. words_line word_directive to_string ls = List (word_directive::comma_cat to_string ls) -/
def words_line {α : Type} (word_directive : mlstring) (to_string : α → mlstring) (ls : List α) : app_list mlstring :=
  app_list.List (word_directive :: comma_cat to_string ls)

/- HOL4: ∀n. word_to_string n = toString n -/
def word_to_string (n : Nat) : mlstring := num_to_str n

/- HOL4: ∀b. byte_to_string b =
      implode
        (STRCAT (STRCAT "0x" (STRING "0123456789ABCDEF"❲w2n b DIV 16❳ "")) (STRING "0123456789ABCDEF"❲w2n b MOD 16❳ "")) -/
def byte_to_string (b : word (Fin 8)) : mlstring :=
  implode
    (APPEND (APPEND (lit "0x") [EL (w2n b / 16) (lit "0123456789ABCDEF")]) [EL (w2n b % 16) (lit "0123456789ABCDEF")])

/- HOL4: all_bytes = Vector (GENLIST (λn. byte_to_string (n2w n)) 256) -/
def all_bytes : vector mlstring := regexp_compiler.Vector (GENLIST (fun n => byte_to_string (n2w n)) 256)

/- HOL4: ∀ch.
    escape_sym_char ch =
    (let
       code = ORD ch
     in
       if code ≥ 97 ∧ code ≤ 122 ∨ code ≥ 65 ∧ code ≤ 90 ∨ code ≥ 48 ∧ code ≤ 57 ∨ code = 95 then toString ch
       else «$» ^ toString code ^ «_») -/
def escape_sym_char (ch : char) : mlstring :=
  let code := ORD ch;
  if code ≥ 97 ∧ code ≤ 122 ∨ code ≥ 65 ∧ code ≤ 90 ∨ code ≥ 48 ∧ code ≤ 57 ∨ code = 95 then chr_to_str ch
  else strcat (strcat (implode (lit "$")) (num_to_str code)) (implode (lit "_"))

/- HOL4: ∀ix appl name start len.
    get_sym_label (ix,appl) (name,start,len) =
    (let
       label = «cml_» ^ concat (MAP escape_sym_char (explode name)) ^ «_» ^ toString ix
     in
       (ix + 1,appl ++ [(name,label,start,len)])) -/
def get_sym_label {α β : Type} : Int × List (mlstring × mlstring × α × β) → mlstring × α × β → Int × List (mlstring × mlstring × α × β)
  | (ix, appl), (name, start, len) =>
    let label :=
      strcat (strcat (strcat (implode (lit "cml_")) (concat (MAP escape_sym_char (explode name)))) (implode (lit "_")))
        (mlint.toString ix);
    (ix + int_of_num 1, APPEND appl [(name, label, start, len)])

/- HOL4: ∀syms. get_sym_labels syms = SND (FOLDL get_sym_label (0,[]) syms) -/
def get_sym_labels {α β : Type} (syms : List (mlstring × α × β)) : List (mlstring × mlstring × α × β) :=
  Prod.snd (FOLDL get_sym_label (int_of_num 0, []) syms)

/- HOL4: ∀appl name label start len.
    emit_symbol appl (name,label,start,len) =
    Append appl (List [«    makesym(» ^ label ^ «, » ^ toString start ^ «, » ^ toString len ^ «)\n»]) -/
def emit_symbol {α : Type} : app_list mlstring → α × mlstring × Nat × Nat → app_list mlstring
  | appl, (name, label, start, len) =>
    app_list.Append appl
      (app_list.List
        [strcat
            (strcat
              (strcat
                (strcat (strcat (strcat (implode (lit "    makesym(")) label) (implode (lit ", "))) (num_to_str start))
                (implode (lit ", ")))
              (num_to_str len))
            (implode (lit ")\n"))])

/- HOL4: ∀lsyms. emit_symbols lsyms = FOLDL emit_symbol Nil lsyms -/
def emit_symbols {α : Type} (lsyms : List (α × mlstring × Nat × Nat)) : app_list mlstring :=
  FOLDL emit_symbol app_list.Nil lsyms

end «export»

namespace «export»
open HOL
open mlstring (implode mlstring)
open regexp_compiler (sub vector)

/- HOL4: all_bytes =
  Vector
    [«0x00»; «0x01»; «0x02»; «0x03»; «0x04»; «0x05»; «0x06»; «0x07»; «0x08»; «0x09»; «0x0A»; «0x0B»; «0x0C»; «0x0D»;
     «0x0E»; «0x0F»; «0x10»; «0x11»; «0x12»; «0x13»; «0x14»; «0x15»; «0x16»; «0x17»; «0x18»; «0x19»; «0x1A»; «0x1B»;
     «0x1C»; «0x1D»; «0x1E»; «0x1F»; «0x20»; «0x21»; «0x22»; «0x23»; «0x24»; «0x25»; «0x26»; «0x27»; «0x28»; «0x29»;
     «0x2A»; «0x2B»; «0x2C»; «0x2D»; «0x2E»; «0x2F»; «0x30»; «0x31»; «0x32»; «0x33»; «0x34»; «0x35»; «0x36»; «0x37»;
     «0x38»; «0x39»; «0x3A»; «0x3B»; «0x3C»; «0x3D»; «0x3E»; «0x3F»; «0x40»; «0x41»; «0x42»; «0x43»; «0x44»; «0x45»;
     «0x46»; «0x47»; «0x48»; «0x49»; «0x4A»; «0x4B»; «0x4C»; «0x4D»; «0x4E»; «0x4F»; «0x50»; «0x51»; «0x52»; «0x53»;
     «0x54»; «0x55»; «0x56»; «0x57»; «0x58»; «0x59»; «0x5A»; «0x5B»; «0x5C»; «0x5D»; «0x5E»; «0x5F»; «0x60»; «0x61»;
     «0x62»; «0x63»; «0x64»; «0x65»; «0x66»; «0x67»; «0x68»; «0x69»; «0x6A»; «0x6B»; «0x6C»; «0x6D»; «0x6E»; «0x6F»;
     «0x70»; «0x71»; «0x72»; «0x73»; «0x74»; «0x75»; «0x76»; «0x77»; «0x78»; «0x79»; «0x7A»; «0x7B»; «0x7C»; «0x7D»;
     «0x7E»; «0x7F»; «0x80»; «0x81»; «0x82»; «0x83»; «0x84»; «0x85»; «0x86»; «0x87»; «0x88»; «0x89»; «0x8A»; «0x8B»;
     «0x8C»; «0x8D»; «0x8E»; «0x8F»; «0x90»; «0x91»; «0x92»; «0x93»; «0x94»; «0x95»; «0x96»; «0x97»; «0x98»; «0x99»;
     «0x9A»; «0x9B»; «0x9C»; «0x9D»; «0x9E»; «0x9F»; «0xA0»; «0xA1»; «0xA2»; «0xA3»; «0xA4»; «0xA5»; «0xA6»; «0xA7»;
     «0xA8»; «0xA9»; «0xAA»; «0xAB»; «0xAC»; «0xAD»; «0xAE»; «0xAF»; «0xB0»; «0xB1»; «0xB2»; «0xB3»; «0xB4»; «0xB5»;
     «0xB6»; «0xB7»; «0xB8»; «0xB9»; «0xBA»; «0xBB»; «0xBC»; «0xBD»; «0xBE»; «0xBF»; «0xC0»; «0xC1»; «0xC2»; «0xC3»;
     «0xC4»; «0xC5»; «0xC6»; «0xC7»; «0xC8»; «0xC9»; «0xCA»; «0xCB»; «0xCC»; «0xCD»; «0xCE»; «0xCF»; «0xD0»; «0xD1»;
     «0xD2»; «0xD3»; «0xD4»; «0xD5»; «0xD6»; «0xD7»; «0xD8»; «0xD9»; «0xDA»; «0xDB»; «0xDC»; «0xDD»; «0xDE»; «0xDF»;
     «0xE0»; «0xE1»; «0xE2»; «0xE3»; «0xE4»; «0xE5»; «0xE6»; «0xE7»; «0xE8»; «0xE9»; «0xEA»; «0xEB»; «0xEC»; «0xED»;
     «0xEE»; «0xEF»; «0xF0»; «0xF1»; «0xF2»; «0xF3»; «0xF4»; «0xF5»; «0xF6»; «0xF7»; «0xF8»; «0xF9»; «0xFA»; «0xFB»;
     «0xFC»; «0xFD»; «0xFE»; «0xFF»] -/
theorem all_bytes_eq :
    all_bytes =
      regexp_compiler.Vector
        [implode (lit "0x00"), implode (lit "0x01"), implode (lit "0x02"), implode (lit "0x03"), implode (lit "0x04"),
          implode (lit "0x05"), implode (lit "0x06"), implode (lit "0x07"), implode (lit "0x08"), implode (lit "0x09"),
          implode (lit "0x0A"), implode (lit "0x0B"), implode (lit "0x0C"), implode (lit "0x0D"), implode (lit "0x0E"),
          implode (lit "0x0F"), implode (lit "0x10"), implode (lit "0x11"), implode (lit "0x12"), implode (lit "0x13"),
          implode (lit "0x14"), implode (lit "0x15"), implode (lit "0x16"), implode (lit "0x17"), implode (lit "0x18"),
          implode (lit "0x19"), implode (lit "0x1A"), implode (lit "0x1B"), implode (lit "0x1C"), implode (lit "0x1D"),
          implode (lit "0x1E"), implode (lit "0x1F"), implode (lit "0x20"), implode (lit "0x21"), implode (lit "0x22"),
          implode (lit "0x23"), implode (lit "0x24"), implode (lit "0x25"), implode (lit "0x26"), implode (lit "0x27"),
          implode (lit "0x28"), implode (lit "0x29"), implode (lit "0x2A"), implode (lit "0x2B"), implode (lit "0x2C"),
          implode (lit "0x2D"), implode (lit "0x2E"), implode (lit "0x2F"), implode (lit "0x30"), implode (lit "0x31"),
          implode (lit "0x32"), implode (lit "0x33"), implode (lit "0x34"), implode (lit "0x35"), implode (lit "0x36"),
          implode (lit "0x37"), implode (lit "0x38"), implode (lit "0x39"), implode (lit "0x3A"), implode (lit "0x3B"),
          implode (lit "0x3C"), implode (lit "0x3D"), implode (lit "0x3E"), implode (lit "0x3F"), implode (lit "0x40"),
          implode (lit "0x41"), implode (lit "0x42"), implode (lit "0x43"), implode (lit "0x44"), implode (lit "0x45"),
          implode (lit "0x46"), implode (lit "0x47"), implode (lit "0x48"), implode (lit "0x49"), implode (lit "0x4A"),
          implode (lit "0x4B"), implode (lit "0x4C"), implode (lit "0x4D"), implode (lit "0x4E"), implode (lit "0x4F"),
          implode (lit "0x50"), implode (lit "0x51"), implode (lit "0x52"), implode (lit "0x53"), implode (lit "0x54"),
          implode (lit "0x55"), implode (lit "0x56"), implode (lit "0x57"), implode (lit "0x58"), implode (lit "0x59"),
          implode (lit "0x5A"), implode (lit "0x5B"), implode (lit "0x5C"), implode (lit "0x5D"), implode (lit "0x5E"),
          implode (lit "0x5F"), implode (lit "0x60"), implode (lit "0x61"), implode (lit "0x62"), implode (lit "0x63"),
          implode (lit "0x64"), implode (lit "0x65"), implode (lit "0x66"), implode (lit "0x67"), implode (lit "0x68"),
          implode (lit "0x69"), implode (lit "0x6A"), implode (lit "0x6B"), implode (lit "0x6C"), implode (lit "0x6D"),
          implode (lit "0x6E"), implode (lit "0x6F"), implode (lit "0x70"), implode (lit "0x71"), implode (lit "0x72"),
          implode (lit "0x73"), implode (lit "0x74"), implode (lit "0x75"), implode (lit "0x76"), implode (lit "0x77"),
          implode (lit "0x78"), implode (lit "0x79"), implode (lit "0x7A"), implode (lit "0x7B"), implode (lit "0x7C"),
          implode (lit "0x7D"), implode (lit "0x7E"), implode (lit "0x7F"), implode (lit "0x80"), implode (lit "0x81"),
          implode (lit "0x82"), implode (lit "0x83"), implode (lit "0x84"), implode (lit "0x85"), implode (lit "0x86"),
          implode (lit "0x87"), implode (lit "0x88"), implode (lit "0x89"), implode (lit "0x8A"), implode (lit "0x8B"),
          implode (lit "0x8C"), implode (lit "0x8D"), implode (lit "0x8E"), implode (lit "0x8F"), implode (lit "0x90"),
          implode (lit "0x91"), implode (lit "0x92"), implode (lit "0x93"), implode (lit "0x94"), implode (lit "0x95"),
          implode (lit "0x96"), implode (lit "0x97"), implode (lit "0x98"), implode (lit "0x99"), implode (lit "0x9A"),
          implode (lit "0x9B"), implode (lit "0x9C"), implode (lit "0x9D"), implode (lit "0x9E"), implode (lit "0x9F"),
          implode (lit "0xA0"), implode (lit "0xA1"), implode (lit "0xA2"), implode (lit "0xA3"), implode (lit "0xA4"),
          implode (lit "0xA5"), implode (lit "0xA6"), implode (lit "0xA7"), implode (lit "0xA8"), implode (lit "0xA9"),
          implode (lit "0xAA"), implode (lit "0xAB"), implode (lit "0xAC"), implode (lit "0xAD"), implode (lit "0xAE"),
          implode (lit "0xAF"), implode (lit "0xB0"), implode (lit "0xB1"), implode (lit "0xB2"), implode (lit "0xB3"),
          implode (lit "0xB4"), implode (lit "0xB5"), implode (lit "0xB6"), implode (lit "0xB7"), implode (lit "0xB8"),
          implode (lit "0xB9"), implode (lit "0xBA"), implode (lit "0xBB"), implode (lit "0xBC"), implode (lit "0xBD"),
          implode (lit "0xBE"), implode (lit "0xBF"), implode (lit "0xC0"), implode (lit "0xC1"), implode (lit "0xC2"),
          implode (lit "0xC3"), implode (lit "0xC4"), implode (lit "0xC5"), implode (lit "0xC6"), implode (lit "0xC7"),
          implode (lit "0xC8"), implode (lit "0xC9"), implode (lit "0xCA"), implode (lit "0xCB"), implode (lit "0xCC"),
          implode (lit "0xCD"), implode (lit "0xCE"), implode (lit "0xCF"), implode (lit "0xD0"), implode (lit "0xD1"),
          implode (lit "0xD2"), implode (lit "0xD3"), implode (lit "0xD4"), implode (lit "0xD5"), implode (lit "0xD6"),
          implode (lit "0xD7"), implode (lit "0xD8"), implode (lit "0xD9"), implode (lit "0xDA"), implode (lit "0xDB"),
          implode (lit "0xDC"), implode (lit "0xDD"), implode (lit "0xDE"), implode (lit "0xDF"), implode (lit "0xE0"),
          implode (lit "0xE1"), implode (lit "0xE2"), implode (lit "0xE3"), implode (lit "0xE4"), implode (lit "0xE5"),
          implode (lit "0xE6"), implode (lit "0xE7"), implode (lit "0xE8"), implode (lit "0xE9"), implode (lit "0xEA"),
          implode (lit "0xEB"), implode (lit "0xEC"), implode (lit "0xED"), implode (lit "0xEE"), implode (lit "0xEF"),
          implode (lit "0xF0"), implode (lit "0xF1"), implode (lit "0xF2"), implode (lit "0xF3"), implode (lit "0xF4"),
          implode (lit "0xF5"), implode (lit "0xF6"), implode (lit "0xF7"), implode (lit "0xF8"), implode (lit "0xF9"),
          implode (lit "0xFA"), implode (lit "0xFB"), implode (lit "0xFC"), implode (lit "0xFD"), implode (lit "0xFE"),
          implode (lit "0xFF")] := by
  set_option maxRecDepth 4096 in
  set_option maxHeartbeats 4000000 in
  simp only [all_bytes, Aux.GENLIST_eq, byte_to_string, w2n, n2w, BitVec.toNat_ofNat, Aux.dimindex_8]
  rfl

/- HOL4: ∀b. byte_to_string b = sub all_bytes (w2n b) -/
theorem byte_to_string_eq (b : word (Fin 8)) : byte_to_string b = sub all_bytes (w2n b) := by
  have el {α : Type} [Nonempty α] (l : List α) (i : Nat) (h : i < l.length) :
      EL i l = l[i] := by
    induction i generalizing l with
    | zero => cases l <;> first | rfl | simp at h
    | succ i ih =>
      cases l with
      | nil => simp at h
      | cons x l => exact ih l (by simpa using h)
  have hb : w2n b < 256 := by
    exact Nat.lt_of_lt_of_eq b.isLt (show 2 ^ dimindex (Fin 8) = 256 by rw [Aux.dimindex_8])
  rw [all_bytes, sub, Aux.GENLIST_eq, el _ _ (by simpa using hb), List.getElem_map, List.getElem_range]
  simp [n2w, w2n]

end «export»
