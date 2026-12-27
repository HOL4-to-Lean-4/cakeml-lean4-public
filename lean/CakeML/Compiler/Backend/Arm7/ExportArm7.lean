import CakeML.Compiler.Backend.Export

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace export_arm7
open HOL
open misc (SmartAppend app_list)
open mlstring (implode mlstring)

/- HOL4: ∀ret pk.
    startup ret pk =
    SmartAppend
      (List
         [«\n»; «/* Start up code */\n»; «\n»; «     .text\n»; «     .p2align 3\n»; «     .globl  cdecl(cml_main)\n»;
          «     .globl  cdecl(cml_heap)\n»; «     .globl  cdecl(cml_stack)\n»; «     .globl  cdecl(cml_stackend)\n»;
          «     .type   cml_main, function\n»; «cdecl(cml_main):\n»;
          «     ldr    r0,=cake_main            /* arg1: entry address */\n»;
          «     ldr    r1,=cdecl(cml_heap)      /* arg2: first address of heap */\n»; «     ldr    r1,[r1]\n»])
      (SmartAppend
         (List
            (if (¬pk) then
               [«     ldr    r2,=cake_bitmaps\n»; «     str    r2,[r1]                  /* store bitmap pointer */\n»]
             else []))
         (SmartAppend
            (List
               [«     ldr    r2,=cdecl(cml_stack)     /* arg3: first address of stack */\n»; «     ldr    r2,[r2]\n»;
                «     ldr    r3,=cdecl(cml_stackend)  /* arg4: first address past the stack */\n»;
                «     ldr    r3,[r3]\n»])
            (SmartAppend (List (if ret then [«     b      cml_enter\n»] else [«     b      cake_main\n»]))
               (List [«     .ltorg\n»; «\n»])))) -/
def startup (ret : Prop) (pk : Prop) : app_list mlstring :=
  SmartAppend
    (app_list.List
      [implode (lit "\n"), implode (lit "/* Start up code */\n"), implode (lit "\n"), implode (lit "     .text\n"),
        implode (lit "     .p2align 3\n"), implode (lit "     .globl  cdecl(cml_main)\n"),
        implode (lit "     .globl  cdecl(cml_heap)\n"), implode (lit "     .globl  cdecl(cml_stack)\n"),
        implode (lit "     .globl  cdecl(cml_stackend)\n"), implode (lit "     .type   cml_main, function\n"),
        implode (lit "cdecl(cml_main):\n"),
        implode (lit "     ldr    r0,=cake_main            /* arg1: entry address */\n"),
        implode (lit "     ldr    r1,=cdecl(cml_heap)      /* arg2: first address of heap */\n"),
        implode (lit "     ldr    r1,[r1]\n")])
    (SmartAppend
      (app_list.List
        (if ¬pk then
          [implode (lit "     ldr    r2,=cake_bitmaps\n"),
            implode (lit "     str    r2,[r1]                  /* store bitmap pointer */\n")]
        else []))
      (SmartAppend
        (app_list.List
          [implode (lit "     ldr    r2,=cdecl(cml_stack)     /* arg3: first address of stack */\n"),
            implode (lit "     ldr    r2,[r2]\n"),
            implode (lit "     ldr    r3,=cdecl(cml_stackend)  /* arg4: first address past the stack */\n"),
            implode (lit "     ldr    r3,[r3]\n")])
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
         [«\n     .globl  cdecl(»; name; «)\n»; «     .type   »; name; «, function\n»; «cdecl(»; name; «):\n»;
          «     push   {r4}\n»; «     ldr    r4,=»; name; «_jmp\n»; «     b       cake_enter\n»; name; «_jmp:\n»;
          «     b       »; label; «\n»]) -/
def export_func {α β : Type} : app_list mlstring → mlstring × mlstring × α × β → app_list mlstring
  | appl, (name, label, start, len) =>
    SmartAppend appl
      (app_list.List
        [implode (lit "\n     .globl  cdecl("), name, implode (lit ")\n"), implode (lit "     .type   "), name,
          implode (lit ", function\n"), implode (lit "cdecl("), name, implode (lit "):\n"),
          implode (lit "     push   {r4}\n"), implode (lit "     ldr    r4,="), name, implode (lit "_jmp\n"),
          implode (lit "     b       cake_enter\n"), name, implode (lit "_jmp:\n"), implode (lit "     b       "), label,
          implode (lit "\n")])

/- HOL4: ∀lsyms exp. export_funcs lsyms exp = FOLDL export_func Nil (FILTER (flip (λx l. MEM x l) exp ∘ FST) lsyms) -/
def export_funcs {α β : Type} (lsyms : List (mlstring × mlstring × α × β)) (exp : List mlstring) : app_list mlstring :=
  FOLDL export_func app_list.Nil (FILTER (C (fun x l => MEM x l) exp ∘ Prod.fst) lsyms)

/- HOL4: ∀ffi_names bytes data syms exp ret pk.
    arm7_export ffi_names bytes data syms exp ret pk =
    (let
       lsyms = get_sym_labels syms
     in
       SmartAppend
         (SmartAppend (List preamble)
            (SmartAppend (List (data_section ".long" ret))
               (SmartAppend (split16 (words_line «\t.long » word_to_string) data)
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
                                      [«cake_install:\n»; «     b   cdecl(cml_exit)\n»; «     .p2align 4\n»; «\n»;
                                       «cake_exit:\n»; «     b   cml_return\n»; «     .p2align 4\n»; «\n»;
                                       «cake_main:\n»; «\n»; «/* Generated machine code follows */\n»; «\n»]))
                            else
                              SmartAppend
                                (List
                                   [«/* CakeML FFI interface (each block is 16 bytes long) */\n»; «\n»;
                                    «     .p2align 4\n»; «\n»])
                                (SmartAppend (ffi_asm (REV ffi_names []))
                                   (List
                                      [«cake_install:\n»; «     b   cdecl(cml_exit)\n»; «     .p2align 4\n»; «\n»;
                                       «cake_exit:\n»; «     b   cdecl(cml_exit)\n»; «     .p2align 4\n»; «\n»;
                                       «cake_main:\n»; «\n»; «/* Generated machine code follows */\n»; «\n»]))) ret))))))
         (SmartAppend (split16 (words_line «\t.byte » byte_to_string) bytes)
            (SmartAppend (List code_buffer)
               (SmartAppend (emit_symbols lsyms)
                  (if ret then
                     SmartAppend
                       (List
                          [«\n»; «\n»; «cml_enter:\n»; «     push   {r5,r6,r8,r10,r11,lr}\n»; «     b      cake_main\n»;
                           «     .p2align 4\n»; «\n»; «\n»; «cake_enter:\n»; «     push   {r5,r6,r8,r10,r11,lr}\n»;
                           «     ldr    r5,=can_enter\n»; «     ldr    r6, [r5]\n»; «     cmp    r6, #0\n»;
                           «     beq    cake_err3\n»; «     mov    r6, #0\n»; «     str    r6, [r5]\n»;
                           «     ldr    r5,=ret_base\n»; «     ldr    r10, [r5]\n»; «     ldr    r5,=ret_stack\n»;
                           «     ldr    r11, [r5]\n»; «     ldr    r5,=ret_stackend\n»; «     ldr    r8, [r5]\n»;
                           «     ldr    lr,=cake_return\n»; «     bx     r4\n»; «     .p2align 4\n»; «\n»; «\n»;
                           «cml_return:\n»; «     ldr    r5,=ret_base\n»; «     str    r10, [r5]\n»;
                           «     ldr    r5,=ret_stack\n»; «     str    r11, [r5]\n»; «     ldr    r5,=ret_stackend\n»;
                           «     str    r8, [r5]\n»; «\n»; «cake_return:\n»; «     ldr    r5,=can_enter\n»;
                           «     mov    r6, #1\n»; «     str    r6, [r5]\n»; «     pop    {r5,r6,r8,r10,r11,lr}\n»;
                           «     pop    {r4}\n»; «     bx     lr\n»; «     .p2align 4\n»; «\n»; «\n»; «cake_err3:\n»;
                           «     mov    r0, #3\n»; «     b      cdecl(cml_err)\n»; «     .p2align 4\n»; «\n»])
                       (export_funcs lsyms exp)
                   else List []))))) -/
def arm7_export (ffi_names : List mlstring) (bytes : List (word (Fin 8))) (data : List Nat) (syms : List (mlstring × Nat × Nat)) (exp : List mlstring) (ret : Prop) (pk : Prop) : app_list mlstring :=
  let lsyms := «export».get_sym_labels syms;
  SmartAppend
    (SmartAppend (app_list.List «export».preamble)
      (SmartAppend (app_list.List («export».data_section (lit ".long") ret))
        (SmartAppend («export».split16 («export».words_line (implode (lit "\t.long ")) «export».word_to_string) data)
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
                          [implode (lit "cake_install:\n"), implode (lit "     b   cdecl(cml_exit)\n"),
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
                          [implode (lit "cake_install:\n"), implode (lit "     b   cdecl(cml_exit)\n"),
                            implode (lit "     .p2align 4\n"), implode (lit "\n"), implode (lit "cake_exit:\n"),
                            implode (lit "     b   cdecl(cml_exit)\n"), implode (lit "     .p2align 4\n"),
                            implode (lit "\n"), implode (lit "cake_main:\n"), implode (lit "\n"),
                            implode (lit "/* Generated machine code follows */\n"), implode (lit "\n")])))
                ret))))))
    (SmartAppend («export».split16 («export».words_line (implode (lit "\t.byte ")) «export».byte_to_string) bytes)
      (SmartAppend (app_list.List «export».code_buffer)
        (SmartAppend («export».emit_symbols lsyms)
          (if ret then
            SmartAppend
              (app_list.List
                [implode (lit "\n"), implode (lit "\n"), implode (lit "cml_enter:\n"),
                  implode (lit "     push   {r5,r6,r8,r10,r11,lr}\n"), implode (lit "     b      cake_main\n"),
                  implode (lit "     .p2align 4\n"), implode (lit "\n"), implode (lit "\n"),
                  implode (lit "cake_enter:\n"), implode (lit "     push   {r5,r6,r8,r10,r11,lr}\n"),
                  implode (lit "     ldr    r5,=can_enter\n"), implode (lit "     ldr    r6, [r5]\n"),
                  implode (lit "     cmp    r6, #0\n"), implode (lit "     beq    cake_err3\n"),
                  implode (lit "     mov    r6, #0\n"), implode (lit "     str    r6, [r5]\n"),
                  implode (lit "     ldr    r5,=ret_base\n"), implode (lit "     ldr    r10, [r5]\n"),
                  implode (lit "     ldr    r5,=ret_stack\n"), implode (lit "     ldr    r11, [r5]\n"),
                  implode (lit "     ldr    r5,=ret_stackend\n"), implode (lit "     ldr    r8, [r5]\n"),
                  implode (lit "     ldr    lr,=cake_return\n"), implode (lit "     bx     r4\n"),
                  implode (lit "     .p2align 4\n"), implode (lit "\n"), implode (lit "\n"),
                  implode (lit "cml_return:\n"), implode (lit "     ldr    r5,=ret_base\n"),
                  implode (lit "     str    r10, [r5]\n"), implode (lit "     ldr    r5,=ret_stack\n"),
                  implode (lit "     str    r11, [r5]\n"), implode (lit "     ldr    r5,=ret_stackend\n"),
                  implode (lit "     str    r8, [r5]\n"), implode (lit "\n"), implode (lit "cake_return:\n"),
                  implode (lit "     ldr    r5,=can_enter\n"), implode (lit "     mov    r6, #1\n"),
                  implode (lit "     str    r6, [r5]\n"), implode (lit "     pop    {r5,r6,r8,r10,r11,lr}\n"),
                  implode (lit "     pop    {r4}\n"), implode (lit "     bx     lr\n"),
                  implode (lit "     .p2align 4\n"), implode (lit "\n"), implode (lit "\n"),
                  implode (lit "cake_err3:\n"), implode (lit "     mov    r0, #3\n"),
                  implode (lit "     b      cdecl(cml_err)\n"), implode (lit "     .p2align 4\n"), implode (lit "\n")])
              (export_funcs lsyms exp)
          else app_list.List []))))

end export_arm7
