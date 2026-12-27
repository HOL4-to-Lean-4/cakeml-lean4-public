import CakeML.Compiler.Backend.Export

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace export_arm8
open HOL
open misc (SmartAppend app_list)
open mlstring (implode mlstring)

/- HOL4: ∀ret pk.
    startup ret pk =
    SmartAppend
      (List
         [«\n»; «/* Start up code */\n»; «\n»; «     .text\n»; «     .p2align 16\n»;
          «     .globl  cdecl(cake_text_begin)\n»; «cdecl(cake_text_begin):\n»; «     .globl  cdecl(cml_main)\n»;
          «     .globl  cdecl(cml_heap)\n»; «     .globl  cdecl(cml_stack)\n»; «     .globl  cdecl(cml_stackend)\n»;
          «#ifndef __APPLE__\n»; «     .type   cml_main, function\n»; «#endif\n»; «\n»; «.macro _ldrel reg sym\n»;
          «#ifdef __APPLE__\n»; «adrp \\reg, \\sym@PAGE\n»; «add  \\reg, \\reg, \\sym@PAGEOFF\n»; «#else\n»;
          «adrp \\reg, \\sym\n»; «add  \\reg, \\reg, :lo12:\\sym\n»; «#endif\n»; «.endm\n»; «\n»; «cdecl(cml_main):\n»;
          «     _ldrel x0, cake_main            /* arg1: entry address */\n»;
          «     _ldrel x1, cdecl(cml_heap)      /* arg2: first address of heap */\n»; «     ldr    x1,[x1]\n»])
      (SmartAppend
         (List
            (if (¬pk) then
               [«     _ldrel x2, cake_bitmaps\n»; «     str    x2,[x1]                  /* store bitmap pointer */\n»;
                «     _ldrel x2, cdecl(cake_bitmaps_buffer_begin)\n»;
                «     str    x2,[x1,#8]               /* bitmap buffer start */\n»;
                «     _ldrel x2, cdecl(cake_bitmaps_buffer_end)\n»;
                «     str    x2,[x1,#16]              /* bitmap buffer end */\n»;
                «     _ldrel x2, cdecl(cake_codebuffer_begin)\n»;
                «     str    x2,[x1,#24]              /* code buffer start */\n»;
                «     _ldrel x2, cdecl(cake_codebuffer_end)\n»;
                «     str    x2,[x1,#32]              /* code buffer end */\n»]
             else []))
         (SmartAppend
            (List
               [«     _ldrel x2, cdecl(cml_stack)     /* arg3: first address of stack */\n»; «     ldr    x2,[x2]\n»;
                «     _ldrel x3, cdecl(cml_stackend)  /* arg4: first address past the stack */\n»;
                «     ldr    x3,[x3]\n»])
            (SmartAppend (List (if ret then [«     b      cml_enter\n»] else [«     b      cake_main\n»]))
               (List [«     .ltorg\n»; «\n»])))) -/
def startup (ret : Prop) (pk : Prop) : app_list mlstring :=
  SmartAppend
    (app_list.List
      [implode (lit "\n"), implode (lit "/* Start up code */\n"), implode (lit "\n"), implode (lit "     .text\n"),
        implode (lit "     .p2align 16\n"), implode (lit "     .globl  cdecl(cake_text_begin)\n"),
        implode (lit "cdecl(cake_text_begin):\n"), implode (lit "     .globl  cdecl(cml_main)\n"),
        implode (lit "     .globl  cdecl(cml_heap)\n"), implode (lit "     .globl  cdecl(cml_stack)\n"),
        implode (lit "     .globl  cdecl(cml_stackend)\n"), implode (lit "#ifndef __APPLE__\n"),
        implode (lit "     .type   cml_main, function\n"), implode (lit "#endif\n"), implode (lit "\n"),
        implode (lit ".macro _ldrel reg sym\n"), implode (lit "#ifdef __APPLE__\n"),
        implode (lit "adrp \\reg, \\sym@PAGE\n"), implode (lit "add  \\reg, \\reg, \\sym@PAGEOFF\n"),
        implode (lit "#else\n"), implode (lit "adrp \\reg, \\sym\n"), implode (lit "add  \\reg, \\reg, :lo12:\\sym\n"),
        implode (lit "#endif\n"), implode (lit ".endm\n"), implode (lit "\n"), implode (lit "cdecl(cml_main):\n"),
        implode (lit "     _ldrel x0, cake_main            /* arg1: entry address */\n"),
        implode (lit "     _ldrel x1, cdecl(cml_heap)      /* arg2: first address of heap */\n"),
        implode (lit "     ldr    x1,[x1]\n")])
    (SmartAppend
      (app_list.List
        (if ¬pk then
          [implode (lit "     _ldrel x2, cake_bitmaps\n"),
            implode (lit "     str    x2,[x1]                  /* store bitmap pointer */\n"),
            implode (lit "     _ldrel x2, cdecl(cake_bitmaps_buffer_begin)\n"),
            implode (lit "     str    x2,[x1,#8]               /* bitmap buffer start */\n"),
            implode (lit "     _ldrel x2, cdecl(cake_bitmaps_buffer_end)\n"),
            implode (lit "     str    x2,[x1,#16]              /* bitmap buffer end */\n"),
            implode (lit "     _ldrel x2, cdecl(cake_codebuffer_begin)\n"),
            implode (lit "     str    x2,[x1,#24]              /* code buffer start */\n"),
            implode (lit "     _ldrel x2, cdecl(cake_codebuffer_end)\n"),
            implode (lit "     str    x2,[x1,#32]              /* code buffer end */\n")]
        else []))
      (SmartAppend
        (app_list.List
          [implode (lit "     _ldrel x2, cdecl(cml_stack)     /* arg3: first address of stack */\n"),
            implode (lit "     ldr    x2,[x2]\n"),
            implode (lit "     _ldrel x3, cdecl(cml_stackend)  /* arg4: first address past the stack */\n"),
            implode (lit "     ldr    x3,[x3]\n")])
        (SmartAppend
          (app_list.List
            (if ret then [implode (lit "     b      cml_enter\n")] else [implode (lit "     b      cake_main\n")]))
          (app_list.List [implode (lit "     .ltorg\n"), implode (lit "\n")]))))

/- HOL4: ffi_asm [] = Nil ∧
  ∀ffi ffis.
    ffi_asm (ffi::ffis) =
    SmartAppend (List [«cake_ffi»; ffi; «:\n»; «     b     cdecl(ffi»; ffi; «)\n»; «     .p2align 4\n»; «\n»])
      (ffi_asm ffis) -/
def ffi_asm : List mlstring → app_list mlstring
  | [] => app_list.Nil
  | ffi :: ffis =>
    SmartAppend
      (app_list.List
        [implode (lit "cake_ffi"), ffi, implode (lit ":\n"), implode (lit "     b     cdecl(ffi"), ffi,
          implode (lit ")\n"), implode (lit "     .p2align 4\n"), implode (lit "\n")])
      (ffi_asm ffis)

/- HOL4: ∀appl name label start len.
    export_func appl (name,label,start,len) =
    SmartAppend appl
      (List
         [«\n    .globl cdecl(»; name; «)\n»; «#ifndef __APPLE__\n»; «     .type   »; name; «, function\n»; «#endif\n»;
          «cdecl(»; name; «):\n»; «     _ldrel x10, »; name; «_jmp\n»; «     b      cake_enter\n»; name; «_jmp:\n»;
          «     b      »; label; «\n»]) -/
def export_func {α β : Type} : app_list mlstring → mlstring × mlstring × α × β → app_list mlstring
  | appl, (name, label, start, len) =>
    SmartAppend appl
      (app_list.List
        [implode (lit "\n    .globl cdecl("), name, implode (lit ")\n"), implode (lit "#ifndef __APPLE__\n"),
          implode (lit "     .type   "), name, implode (lit ", function\n"), implode (lit "#endif\n"),
          implode (lit "cdecl("), name, implode (lit "):\n"), implode (lit "     _ldrel x10, "), name,
          implode (lit "_jmp\n"), implode (lit "     b      cake_enter\n"), name, implode (lit "_jmp:\n"),
          implode (lit "     b      "), label, implode (lit "\n")])

/- HOL4: ∀lsyms exp. export_funcs lsyms exp = FOLDL export_func Nil (FILTER (flip (λx l. MEM x l) exp ∘ FST) lsyms) -/
def export_funcs {α β : Type} (lsyms : List (mlstring × mlstring × α × β)) (exp : List mlstring) : app_list mlstring :=
  FOLDL export_func app_list.Nil (FILTER (C (fun x l => MEM x l) exp ∘ Prod.fst) lsyms)

/- HOL4: arm8_code_buffer =
  MAP (λn. implode (STRCAT n "\n"))
    ["     .globl cdecl(cake_codebuffer_begin)"; "cdecl(cake_codebuffer_begin):"; "#if defined(EVAL)";
     "     .space CODE_BUFFER_SIZE"; "#endif"; "     .p2align 16"; "     .globl cdecl(cake_codebuffer_end)";
     "cdecl(cake_codebuffer_end):"; "     .space 4096"] -/
def arm8_code_buffer : List mlstring :=
  MAP (fun n => implode (APPEND n (lit "\n")))
    [lit "     .globl cdecl(cake_codebuffer_begin)", lit "cdecl(cake_codebuffer_begin):", lit "#if defined(EVAL)",
      lit "     .space CODE_BUFFER_SIZE", lit "#endif", lit "     .p2align 16",
      lit "     .globl cdecl(cake_codebuffer_end)", lit "cdecl(cake_codebuffer_end):", lit "     .space 4096"]

/- HOL4: ∀ffi_names bytes data syms exp ret pk.
    arm8_export ffi_names bytes data syms exp ret pk =
    (let
       lsyms = get_sym_labels syms
     in
       SmartAppend
         (SmartAppend (List preamble)
            (SmartAppend (List (data_section ".quad" ret))
               (SmartAppend (split16 (words_line «\t.quad » word_to_string) data)
                  (SmartAppend (List data_buffer)
                     (SmartAppend (startup ret pk)
                        ((λret.
                            if ret then
                              SmartAppend
                                (List
                                   [«/* CakeML FFI interface (each block is 16 bytes long) */\n»; «\n»;
                                    «     .p2align 4\n»; «\n»])
                                (SmartAppend (ffi_asm (REV ffi_names []))
                                   (List
                                      [«cake_install:\n»; «     b   cdecl(cml_install)\n»; «     .p2align 4\n»; «\n»;
                                       «cake_exit:\n»; «     b   cml_return\n»; «     .p2align 4\n»; «\n»;
                                       «cake_main:\n»; «\n»; «/* Generated machine code follows */\n»; «\n»]))
                            else
                              SmartAppend
                                (List
                                   [«/* CakeML FFI interface (each block is 16 bytes long) */\n»; «\n»;
                                    «     .p2align 4\n»; «\n»])
                                (SmartAppend (ffi_asm (REV ffi_names []))
                                   (List
                                      [«cake_install:\n»; «     b   cdecl(cml_install)\n»; «     .p2align 4\n»; «\n»;
                                       «cake_exit:\n»; «     b   cdecl(cml_exit)\n»; «     .p2align 4\n»; «\n»;
                                       «cake_main:\n»; «\n»; «/* Generated machine code follows */\n»; «\n»]))) ret))))))
         (SmartAppend (split16 (words_line «\t.byte » byte_to_string) bytes)
            (SmartAppend (List arm8_code_buffer)
               (SmartAppend (emit_symbols lsyms)
                  (if ret then
                     SmartAppend
                       (List
                          [«\n»; «\n»; «cml_enter:\n»; «     str    x30, [sp, #-32]!\n»;
                           «     str    x29, [sp, #-32]!\n»; «     str    x28, [sp, #-32]!\n»;
                           «     str    x27, [sp, #-32]!\n»; «     str    x26, [sp, #-32]!\n»;
                           «     str    x25, [sp, #-32]!\n»; «     str    x24, [sp, #-32]!\n»;
                           «     str    x23, [sp, #-32]!\n»; «     str    x22, [sp, #-32]!\n»;
                           «     str    x21, [sp, #-32]!\n»; «     str    x20, [sp, #-32]!\n»;
                           «     str    x19, [sp, #-32]!\n»; «     b      cake_main\n»; «     .p2align 4\n»; «\n»; «\n»;
                           «cake_enter:\n»; «     str    x30, [sp, #-32]!\n»; «     str    x29, [sp, #-32]!\n»;
                           «     str    x28, [sp, #-32]!\n»; «     str    x27, [sp, #-32]!\n»;
                           «     str    x26, [sp, #-32]!\n»; «     str    x25, [sp, #-32]!\n»;
                           «     str    x24, [sp, #-32]!\n»; «     str    x23, [sp, #-32]!\n»;
                           «     str    x22, [sp, #-32]!\n»; «     str    x21, [sp, #-32]!\n»;
                           «     str    x20, [sp, #-32]!\n»; «     str    x19, [sp, #-32]!\n»;
                           «     _ldrel x9, can_enter\n»; «     ldr    x11, [x9]\n»; «     cbz    x11, cake_err3\n»;
                           «     str    xzr, [x9]\n»; «     _ldrel x9, ret_base\n»; «     ldr    x28, [x9]\n»;
                           «     _ldrel x9, ret_stack\n»; «     ldr    x25, [x9]\n»; «     _ldrel x9, ret_stackend\n»;
                           «     ldr    x27, [x9]\n»; «     _ldrel x30, cake_return\n»; «     br     x10\n»;
                           «     .p2align 4\n»; «\n»; «\n»; «cml_return:\n»; «     _ldrel x9, ret_base\n»;
                           «     str    x28, [x9]\n»; «     _ldrel x9, ret_stack\n»; «     str    x25, [x9]\n»;
                           «     _ldrel x9, ret_stackend\n»; «     str    x27, [x9]\n»; «\n»; «cake_return:\n»;
                           «     _ldrel x9, can_enter\n»; «     mov    x11, #1\n»; «     str    x11, [x9]\n»;
                           «     mov    x8, x0\n»; «     ldr    x19, [sp], #32\n»; «     ldr    x20, [sp], #32\n»;
                           «     ldr    x21, [sp], #32\n»; «     ldr    x22, [sp], #32\n»;
                           «     ldr    x23, [sp], #32\n»; «     ldr    x24, [sp], #32\n»;
                           «     ldr    x25, [sp], #32\n»; «     ldr    x26, [sp], #32\n»;
                           «     ldr    x27, [sp], #32\n»; «     ldr    x28, [sp], #32\n»;
                           «     ldr    x29, [sp], #32\n»; «     ldr    x30, [sp], #32\n»; «     ret\n»;
                           «     .p2align 4\n»; «\n»; «\n»; «cake_err3:\n»; «     mov    x0, #3\n»;
                           «     b      cdecl(cml_err)\n»; «     .p2align 4\n»; «\n»]) (export_funcs lsyms exp)
                   else List []))))) -/
def arm8_export (ffi_names : List mlstring) (bytes : List (word (Fin 8))) (data : List Nat) (syms : List (mlstring × Nat × Nat)) (exp : List mlstring) (ret : Prop) (pk : Prop) : app_list mlstring :=
  let lsyms := «export».get_sym_labels syms;
  SmartAppend
    (SmartAppend (app_list.List «export».preamble)
      (SmartAppend (app_list.List («export».data_section (lit ".quad") ret))
        (SmartAppend («export».split16 («export».words_line (implode (lit "\t.quad ")) «export».word_to_string) data)
          (SmartAppend (app_list.List «export».data_buffer)
            (SmartAppend (startup ret pk)
              ((fun ret =>
                  if ret then
                    SmartAppend
                      (app_list.List
                        [implode (lit "/* CakeML FFI interface (each block is 16 bytes long) */\n"), implode (lit "\n"),
                          implode (lit "     .p2align 4\n"), implode (lit "\n")])
                      (SmartAppend (ffi_asm (REV ffi_names []))
                        (app_list.List
                          [implode (lit "cake_install:\n"), implode (lit "     b   cdecl(cml_install)\n"),
                            implode (lit "     .p2align 4\n"), implode (lit "\n"), implode (lit "cake_exit:\n"),
                            implode (lit "     b   cml_return\n"), implode (lit "     .p2align 4\n"),
                            implode (lit "\n"), implode (lit "cake_main:\n"), implode (lit "\n"),
                            implode (lit "/* Generated machine code follows */\n"), implode (lit "\n")]))
                  else
                    SmartAppend
                      (app_list.List
                        [implode (lit "/* CakeML FFI interface (each block is 16 bytes long) */\n"), implode (lit "\n"),
                          implode (lit "     .p2align 4\n"), implode (lit "\n")])
                      (SmartAppend (ffi_asm (REV ffi_names []))
                        (app_list.List
                          [implode (lit "cake_install:\n"), implode (lit "     b   cdecl(cml_install)\n"),
                            implode (lit "     .p2align 4\n"), implode (lit "\n"), implode (lit "cake_exit:\n"),
                            implode (lit "     b   cdecl(cml_exit)\n"), implode (lit "     .p2align 4\n"),
                            implode (lit "\n"), implode (lit "cake_main:\n"), implode (lit "\n"),
                            implode (lit "/* Generated machine code follows */\n"), implode (lit "\n")])))
                ret))))))
    (SmartAppend («export».split16 («export».words_line (implode (lit "\t.byte ")) «export».byte_to_string) bytes)
      (SmartAppend (app_list.List arm8_code_buffer)
        (SmartAppend («export».emit_symbols lsyms)
          (if ret then
            SmartAppend
              (app_list.List
                [implode (lit "\n"), implode (lit "\n"), implode (lit "cml_enter:\n"),
                  implode (lit "     str    x30, [sp, #-32]!\n"), implode (lit "     str    x29, [sp, #-32]!\n"),
                  implode (lit "     str    x28, [sp, #-32]!\n"), implode (lit "     str    x27, [sp, #-32]!\n"),
                  implode (lit "     str    x26, [sp, #-32]!\n"), implode (lit "     str    x25, [sp, #-32]!\n"),
                  implode (lit "     str    x24, [sp, #-32]!\n"), implode (lit "     str    x23, [sp, #-32]!\n"),
                  implode (lit "     str    x22, [sp, #-32]!\n"), implode (lit "     str    x21, [sp, #-32]!\n"),
                  implode (lit "     str    x20, [sp, #-32]!\n"), implode (lit "     str    x19, [sp, #-32]!\n"),
                  implode (lit "     b      cake_main\n"), implode (lit "     .p2align 4\n"), implode (lit "\n"),
                  implode (lit "\n"), implode (lit "cake_enter:\n"), implode (lit "     str    x30, [sp, #-32]!\n"),
                  implode (lit "     str    x29, [sp, #-32]!\n"), implode (lit "     str    x28, [sp, #-32]!\n"),
                  implode (lit "     str    x27, [sp, #-32]!\n"), implode (lit "     str    x26, [sp, #-32]!\n"),
                  implode (lit "     str    x25, [sp, #-32]!\n"), implode (lit "     str    x24, [sp, #-32]!\n"),
                  implode (lit "     str    x23, [sp, #-32]!\n"), implode (lit "     str    x22, [sp, #-32]!\n"),
                  implode (lit "     str    x21, [sp, #-32]!\n"), implode (lit "     str    x20, [sp, #-32]!\n"),
                  implode (lit "     str    x19, [sp, #-32]!\n"), implode (lit "     _ldrel x9, can_enter\n"),
                  implode (lit "     ldr    x11, [x9]\n"), implode (lit "     cbz    x11, cake_err3\n"),
                  implode (lit "     str    xzr, [x9]\n"), implode (lit "     _ldrel x9, ret_base\n"),
                  implode (lit "     ldr    x28, [x9]\n"), implode (lit "     _ldrel x9, ret_stack\n"),
                  implode (lit "     ldr    x25, [x9]\n"), implode (lit "     _ldrel x9, ret_stackend\n"),
                  implode (lit "     ldr    x27, [x9]\n"), implode (lit "     _ldrel x30, cake_return\n"),
                  implode (lit "     br     x10\n"), implode (lit "     .p2align 4\n"), implode (lit "\n"),
                  implode (lit "\n"), implode (lit "cml_return:\n"), implode (lit "     _ldrel x9, ret_base\n"),
                  implode (lit "     str    x28, [x9]\n"), implode (lit "     _ldrel x9, ret_stack\n"),
                  implode (lit "     str    x25, [x9]\n"), implode (lit "     _ldrel x9, ret_stackend\n"),
                  implode (lit "     str    x27, [x9]\n"), implode (lit "\n"), implode (lit "cake_return:\n"),
                  implode (lit "     _ldrel x9, can_enter\n"), implode (lit "     mov    x11, #1\n"),
                  implode (lit "     str    x11, [x9]\n"), implode (lit "     mov    x8, x0\n"),
                  implode (lit "     ldr    x19, [sp], #32\n"), implode (lit "     ldr    x20, [sp], #32\n"),
                  implode (lit "     ldr    x21, [sp], #32\n"), implode (lit "     ldr    x22, [sp], #32\n"),
                  implode (lit "     ldr    x23, [sp], #32\n"), implode (lit "     ldr    x24, [sp], #32\n"),
                  implode (lit "     ldr    x25, [sp], #32\n"), implode (lit "     ldr    x26, [sp], #32\n"),
                  implode (lit "     ldr    x27, [sp], #32\n"), implode (lit "     ldr    x28, [sp], #32\n"),
                  implode (lit "     ldr    x29, [sp], #32\n"), implode (lit "     ldr    x30, [sp], #32\n"),
                  implode (lit "     ret\n"), implode (lit "     .p2align 4\n"), implode (lit "\n"), implode (lit "\n"),
                  implode (lit "cake_err3:\n"), implode (lit "     mov    x0, #3\n"),
                  implode (lit "     b      cdecl(cml_err)\n"), implode (lit "     .p2align 4\n"), implode (lit "\n")])
              (export_funcs lsyms exp)
          else app_list.List []))))

end export_arm8
