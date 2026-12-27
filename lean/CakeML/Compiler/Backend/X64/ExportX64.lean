import CakeML.Compiler.Backend.Export

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace export_x64
open HOL
open misc (SmartAppend app_list)
open mlstring (implode mlstring)

/- HOL4: ∀ret pk.
    startup ret pk =
    SmartAppend
      (List
         [«\n»; «/* Start up code */\n»; «\n»; «     .text\n»; «     .p2align 12\n»;
          «     .globl  cdecl(cake_text_begin)\n»; «cdecl(cake_text_begin):\n»; «     .globl  cdecl(cml_main)\n»;
          «     .globl  cdecl(cml_heap)\n»; «     .globl  cdecl(cml_stack)\n»; «     .globl  cdecl(cml_stackend)\n»;
          «#if defined(__APPLE__)\n»; «\n»; «#elif defined(__WIN32)\n»; «     .func   cml_main\n»; «#else\n»;
          «     .type   cml_main, function\n»; «#endif\n»; «cdecl(cml_main):\n»;
          «     pushq   %rbp                            # push base pointer\n»;
          «     movq    %rsp, %rbp                      # save stack pointer\n»;
          «     leaq    cake_main(%rip), %rdi           # arg1: entry address\n»;
          «     movq    cdecl(cml_heap)(%rip), %rsi     # arg2: first address of heap\n»])
      (SmartAppend
         (List
            (if (¬pk) then
               [«     leaq    cake_bitmaps(%rip), %rax\n»;
                «     movq    %rax, 0(%rsi)                   # store bitmap pointer\n»;
                «     leaq    cdecl(cake_bitmaps_buffer_begin)(%rip), %rax\n»;
                «     movq    %rax, 8(%rsi)                   # store bitmap mutable start pointer\n»;
                «     leaq    cdecl(cake_bitmaps_buffer_end)(%rip), %rax\n»;
                «     movq    %rax, 16(%rsi)                  # store bitmap mutable end pointer\n»;
                «     leaq    cdecl(cake_codebuffer_begin)(%rip), %rax\n»;
                «     movq    %rax, 24(%rsi)                  # store code mutable start pointer\n»;
                «     leaq    cdecl(cake_codebuffer_end)(%rip), %rax\n»;
                «     movq    %rax, 32(%rsi)                  # store code mutable end pointer\n»]
             else []))
         (SmartAppend
            (List
               [«     movq    cdecl(cml_stack)(%rip), %rdx    # arg3: first address of stack\n»;
                «     movq    cdecl(cml_stackend)(%rip), %rcx # arg4: first address past the stack\n»])
            (SmartAppend (List (if ret then [«     jmp     cml_enter\n»] else [«     jmp     cake_main\n»]))
               (List [«\n»; «#if defined(__WIN32)\n»; «     .endfunc\n»; «#endif\n»])))) -/
def startup (ret : Prop) (pk : Prop) : app_list mlstring :=
  SmartAppend
    (app_list.List
      [implode (lit "\n"), implode (lit "/* Start up code */\n"), implode (lit "\n"), implode (lit "     .text\n"),
        implode (lit "     .p2align 12\n"), implode (lit "     .globl  cdecl(cake_text_begin)\n"),
        implode (lit "cdecl(cake_text_begin):\n"), implode (lit "     .globl  cdecl(cml_main)\n"),
        implode (lit "     .globl  cdecl(cml_heap)\n"), implode (lit "     .globl  cdecl(cml_stack)\n"),
        implode (lit "     .globl  cdecl(cml_stackend)\n"), implode (lit "#if defined(__APPLE__)\n"),
        implode (lit "\n"), implode (lit "#elif defined(__WIN32)\n"), implode (lit "     .func   cml_main\n"),
        implode (lit "#else\n"), implode (lit "     .type   cml_main, function\n"), implode (lit "#endif\n"),
        implode (lit "cdecl(cml_main):\n"),
        implode (lit "     pushq   %rbp                            # push base pointer\n"),
        implode (lit "     movq    %rsp, %rbp                      # save stack pointer\n"),
        implode (lit "     leaq    cake_main(%rip), %rdi           # arg1: entry address\n"),
        implode (lit "     movq    cdecl(cml_heap)(%rip), %rsi     # arg2: first address of heap\n")])
    (SmartAppend
      (app_list.List
        (if ¬pk then
          [implode (lit "     leaq    cake_bitmaps(%rip), %rax\n"),
            implode (lit "     movq    %rax, 0(%rsi)                   # store bitmap pointer\n"),
            implode (lit "     leaq    cdecl(cake_bitmaps_buffer_begin)(%rip), %rax\n"),
            implode (lit "     movq    %rax, 8(%rsi)                   # store bitmap mutable start pointer\n"),
            implode (lit "     leaq    cdecl(cake_bitmaps_buffer_end)(%rip), %rax\n"),
            implode (lit "     movq    %rax, 16(%rsi)                  # store bitmap mutable end pointer\n"),
            implode (lit "     leaq    cdecl(cake_codebuffer_begin)(%rip), %rax\n"),
            implode (lit "     movq    %rax, 24(%rsi)                  # store code mutable start pointer\n"),
            implode (lit "     leaq    cdecl(cake_codebuffer_end)(%rip), %rax\n"),
            implode (lit "     movq    %rax, 32(%rsi)                  # store code mutable end pointer\n")]
        else []))
      (SmartAppend
        (app_list.List
          [implode (lit "     movq    cdecl(cml_stack)(%rip), %rdx    # arg3: first address of stack\n"),
            implode (lit "     movq    cdecl(cml_stackend)(%rip), %rcx # arg4: first address past the stack\n")])
        (SmartAppend
          (app_list.List
            (if ret then [implode (lit "     jmp     cml_enter\n")] else [implode (lit "     jmp     cake_main\n")]))
          (app_list.List
            [implode (lit "\n"), implode (lit "#if defined(__WIN32)\n"), implode (lit "     .endfunc\n"),
              implode (lit "#endif\n")]))))

/- HOL4: ffi_asm [] = Nil ∧
  ∀ffi ffis.
    ffi_asm (ffi::ffis) =
    SmartAppend
      (List
         [«cake_ffi»; ffi; «:\n»; «     pushq   %rax\n»; «     jmp     wcdecl(ffi»; ffi; «)\n»; «     .p2align 4\n»;
          «\n»]) (ffi_asm ffis) -/
def ffi_asm : List mlstring → app_list mlstring
  | [] => app_list.Nil
  | ffi :: ffis =>
    SmartAppend
      (app_list.List
        [implode (lit "cake_ffi"), ffi, implode (lit ":\n"), implode (lit "     pushq   %rax\n"),
          implode (lit "     jmp     wcdecl(ffi"), ffi, implode (lit ")\n"), implode (lit "     .p2align 4\n"),
          implode (lit "\n")])
      (ffi_asm ffis)

/- HOL4: windows_ffi_asm [] = Nil ∧
  ∀ffi ffis.
    windows_ffi_asm (ffi::ffis) =
    SmartAppend
      (List
         [«windows_ffi»; ffi; «:\n»; «     movq    %rcx, %r9\n»; «     movq    %rdx, %r8\n»;
          «     movq    %rsi, %rdx\n»; «     movq    %rdi, %rcx\n»; «     jmp     cdecl(ffi»; ffi; «)\n»; «\n»])
      (windows_ffi_asm ffis) -/
def windows_ffi_asm : List mlstring → app_list mlstring
  | [] => app_list.Nil
  | ffi :: ffis =>
    SmartAppend
      (app_list.List
        [implode (lit "windows_ffi"), ffi, implode (lit ":\n"), implode (lit "     movq    %rcx, %r9\n"),
          implode (lit "     movq    %rdx, %r8\n"), implode (lit "     movq    %rsi, %rdx\n"),
          implode (lit "     movq    %rdi, %rcx\n"), implode (lit "     jmp     cdecl(ffi"), ffi, implode (lit ")\n"),
          implode (lit "\n")])
      (windows_ffi_asm ffis)

/- HOL4: ∀appl name label start len.
    export_func appl (name,label,start,len) =
    SmartAppend appl
      (List
         [«\n    .globl cdecl(»; name; «)\n»; «#if defined(__APPLE__)\n»; «\n»; «#elif defined(__WIN32)\n»;
          «     .func   cdecl(»; name; «)\n»; «#else\n»; «     .type   cdecl(»; name; «), function\n»; «#endif\n»;
          «cdecl(»; name; «):\n»; «     lea     »; name; «_jmp(%rip), %r10\n»; «     jmp     wcml(cake_enter)\n»; name;
          «_jmp:\n»; «     jmp     »; label; «\n»; «#if defined(__WIN32)\n»; «     .endfunc\n»; «#endif\n»]) -/
def export_func {α β : Type} : app_list mlstring → mlstring × mlstring × α × β → app_list mlstring
  | appl, (name, label, start, len) =>
    SmartAppend appl
      (app_list.List
        [implode (lit "\n    .globl cdecl("), name, implode (lit ")\n"), implode (lit "#if defined(__APPLE__)\n"),
          implode (lit "\n"), implode (lit "#elif defined(__WIN32)\n"), implode (lit "     .func   cdecl("), name,
          implode (lit ")\n"), implode (lit "#else\n"), implode (lit "     .type   cdecl("), name,
          implode (lit "), function\n"), implode (lit "#endif\n"), implode (lit "cdecl("), name, implode (lit "):\n"),
          implode (lit "     lea     "), name, implode (lit "_jmp(%rip), %r10\n"),
          implode (lit "     jmp     wcml(cake_enter)\n"), name, implode (lit "_jmp:\n"), implode (lit "     jmp     "),
          label, implode (lit "\n"), implode (lit "#if defined(__WIN32)\n"), implode (lit "     .endfunc\n"),
          implode (lit "#endif\n")])

/- HOL4: ∀lsyms exp. export_funcs lsyms exp = FOLDL export_func Nil (FILTER (flip (λx l. MEM x l) exp ∘ FST) lsyms) -/
def export_funcs {α β : Type} (lsyms : List (mlstring × mlstring × α × β)) (exp : List mlstring) : app_list mlstring :=
  FOLDL export_func app_list.Nil (FILTER (C (fun x l => MEM x l) exp ∘ Prod.fst) lsyms)

/- HOL4: ∀ffi_names bytes data syms exp ret pk.
    x64_export ffi_names bytes data syms exp ret pk =
    (let
       lsyms = get_sym_labels syms
     in
       SmartAppend
         (SmartAppend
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
                                         [«cake_install:\n»;
                                          «     pushq   %rax                            # return address\n»;
                                          «     pushq   %rax                            # keep %rsp 16-byte aligned\n»;
                                          «     callq   wcdecl(cml_install)\n»;
                                          «     movq    %rax, %rdi                      # destination back in ptr_reg\n»;
                                          «     popq    %rax\n»; «     ret\n»; «     .p2align 4\n»; «\n»;
                                          «cake_exit:\n»; «     jmp     cml_return\n»; «     .p2align 4\n»; «\n»;
                                          «cake_main:\n»; «\n»; «/* Generated machine code follows */\n»; «\n»]))
                               else
                                 SmartAppend
                                   (List
                                      [«/* CakeML FFI interface (each block is 16 bytes long) */\n»; «\n»;
                                       «     .p2align 4\n»; «\n»])
                                   (SmartAppend (ffi_asm (REV ffi_names []))
                                      (List
                                         [«cake_install:\n»;
                                          «     pushq   %rax                            # return address\n»;
                                          «     pushq   %rax                            # keep %rsp 16-byte aligned\n»;
                                          «     callq   wcdecl(cml_install)\n»;
                                          «     movq    %rax, %rdi                      # destination back in ptr_reg\n»;
                                          «     popq    %rax\n»; «     ret\n»; «     .p2align 4\n»; «\n»;
                                          «cake_exit:\n»; «     callq   cdecl(cml_exit)\n»; «     .p2align 4\n»; «\n»;
                                          «cake_main:\n»; «\n»; «/* Generated machine code follows */\n»; «\n»]))) ret))))))
            (SmartAppend (split16 (words_line «\t.byte » byte_to_string) bytes)
               (SmartAppend (List code_buffer) (emit_symbols lsyms))))
         (SmartAppend
            ((λret.
                if ret then
                  SmartAppend (List [«\n/* Windows Compatibility for CakeML FFI interface */\n\n»])
                    (SmartAppend (windows_ffi_asm (REV ffi_names []))
                       (List
                          [«windows_cml_install:\n»; «     movq    %rcx, %r9\n»; «     movq    %rdx, %r8\n»;
                           «     movq    %rsi, %rdx\n»; «     movq    %rdi, %rcx\n»;
                           «     jmp     cdecl(cml_install)\n»]))
                else
                  SmartAppend (List [«\n/* Windows Compatibility for CakeML FFI interface */\n\n»])
                    (SmartAppend (windows_ffi_asm (REV ffi_names []))
                       (List
                          [«windows_cml_install:\n»; «     movq    %rcx, %r9\n»; «     movq    %rdx, %r8\n»;
                           «     movq    %rsi, %rdx\n»; «     movq    %rdi, %rcx\n»;
                           «     jmp     cdecl(cml_install)\n»; «windows_cml_exit:\n»; «     movq    %rcx, %r9\n»;
                           «     movq    %rdx, %r8\n»; «     movq    %rsi, %rdx\n»; «     movq    %rdi, %rcx\n»;
                           «     callq   cdecl(cml_exit)\n»]))) ret)
            (if ret then
               SmartAppend
                 (List
                    [«cml_enter:\n»; «     sub     $0x30, %rsp\n»; «     movq    %r12, -0x8(%rbp)\n»;
                     «     movq    %r13, -0x10(%rbp)\n»; «     movq    %r14, -0x18(%rbp)\n»;
                     «     movq    %r15, -0x20(%rbp)\n»; «     movq    %rbx, -0x28(%rbp)\n»; «     jmp     cake_main\n»;
                     «\n»; «windows_cake_enter:\n»; «     movq    %rcx, %rdi\n»; «     movq    %rdx, %rsi\n»;
                     «     movq    %r8, %rdx\n»; «     movq    %r9, %rcx\n»; «\n»; «cake_enter:\n»;
                     «     pushq   %rbp\n»; «     movq    %rsp, %rbp\n»; «     sub     $0x30, %rsp\n»;
                     «     movq    %r12, -0x8(%rbp)\n»; «     movq    %r13, -0x10(%rbp)\n»;
                     «     movq    %r14, -0x18(%rbp)\n»; «     movq    %r15, -0x20(%rbp)\n»;
                     «     movq    %rbx, -0x28(%rbp)\n»; «     movq    can_enter(%rip), %r11\n»;
                     «     cmp     $0, %r11\n»; «     je      cake_err3\n»; «     movq    $0, can_enter(%rip)\n»;
                     «     movq    ret_base(%rip), %r14\n»; «     movq    ret_stack(%rip), %r12\n»;
                     «     movq    ret_stackend(%rip), %r13\n»; «     lea     cake_return(%rip), %rax\n»;
                     «     jmp     *%r10\n»; «     .p2align 4\n»; «\n»; «cml_return:\n»;
                     «     movq    %r14, ret_base(%rip)\n»; «     movq    %r12, ret_stack(%rip)\n»;
                     «     movq    %r13, ret_stackend(%rip)\n»; «\n»; «cake_return:\n»;
                     «     movq    $1, can_enter(%rip)\n»; «     mov     %edi, %eax\n»;
                     «     movq    -0x28(%rbp),%rbx\n»; «     movq    -0x20(%rbp),%r15\n»;
                     «     movq    -0x18(%rbp),%r14\n»; «     movq    -0x10(%rbp),%r13\n»;
                     «     movq    -0x8(%rbp),%r12\n»; «     leave\n»; «     ret\n»; «     .p2align 4\n»; «\n»;
                     «cake_err3:\n»; «     pushq   %rax\n»; «     movq    $3, %rdi\n»; «     jmp     wcdecl(cml_err)\n»;
                     «     .p2align 4\n»; «\n»; «windows_cml_err:\n»; «     movq    %rcx, %r9\n»;
                     «     movq    %rdx, %r8\n»; «     movq    %rsi, %rdx\n»; «     movq    %rdi, %rcx\n»;
                     «     jmp     cdecl(cml_err)\n»; «\n»]) (export_funcs lsyms exp)
             else List []))) -/
def x64_export (ffi_names : List mlstring) (bytes : List (word (Fin 8))) (data : List Nat) (syms : List (mlstring × Nat × Nat)) (exp : List mlstring) (ret : Prop) (pk : Prop) : app_list mlstring :=
  let lsyms := «export».get_sym_labels syms;
  SmartAppend
    (SmartAppend
      (SmartAppend (app_list.List «export».preamble)
        (SmartAppend (app_list.List («export».data_section (lit ".quad") ret))
          (SmartAppend («export».split16 («export».words_line (implode (lit "\t.quad ")) «export».word_to_string) data)
            (SmartAppend (app_list.List «export».data_buffer)
              (SmartAppend (startup ret pk)
                ((fun ret =>
                    if ret then
                      SmartAppend
                        (app_list.List
                          [implode (lit "/* CakeML FFI interface (each block is 16 bytes long) */\n"),
                            implode (lit "\n"), implode (lit "     .p2align 4\n"), implode (lit "\n")])
                        (SmartAppend (ffi_asm (REV ffi_names []))
                          (app_list.List
                            [implode (lit "cake_install:\n"),
                              implode (lit "     pushq   %rax                            # return address\n"),
                              implode
                                (lit "     pushq   %rax                            # keep %rsp 16-byte aligned\n"),
                              implode (lit "     callq   wcdecl(cml_install)\n"),
                              implode
                                (lit "     movq    %rax, %rdi                      # destination back in ptr_reg\n"),
                              implode (lit "     popq    %rax\n"), implode (lit "     ret\n"),
                              implode (lit "     .p2align 4\n"), implode (lit "\n"), implode (lit "cake_exit:\n"),
                              implode (lit "     jmp     cml_return\n"), implode (lit "     .p2align 4\n"),
                              implode (lit "\n"), implode (lit "cake_main:\n"), implode (lit "\n"),
                              implode (lit "/* Generated machine code follows */\n"), implode (lit "\n")]))
                    else
                      SmartAppend
                        (app_list.List
                          [implode (lit "/* CakeML FFI interface (each block is 16 bytes long) */\n"),
                            implode (lit "\n"), implode (lit "     .p2align 4\n"), implode (lit "\n")])
                        (SmartAppend (ffi_asm (REV ffi_names []))
                          (app_list.List
                            [implode (lit "cake_install:\n"),
                              implode (lit "     pushq   %rax                            # return address\n"),
                              implode
                                (lit "     pushq   %rax                            # keep %rsp 16-byte aligned\n"),
                              implode (lit "     callq   wcdecl(cml_install)\n"),
                              implode
                                (lit "     movq    %rax, %rdi                      # destination back in ptr_reg\n"),
                              implode (lit "     popq    %rax\n"), implode (lit "     ret\n"),
                              implode (lit "     .p2align 4\n"), implode (lit "\n"), implode (lit "cake_exit:\n"),
                              implode (lit "     callq   cdecl(cml_exit)\n"), implode (lit "     .p2align 4\n"),
                              implode (lit "\n"), implode (lit "cake_main:\n"), implode (lit "\n"),
                              implode (lit "/* Generated machine code follows */\n"), implode (lit "\n")])))
                  ret))))))
      (SmartAppend («export».split16 («export».words_line (implode (lit "\t.byte ")) «export».byte_to_string) bytes)
        (SmartAppend (app_list.List «export».code_buffer) («export».emit_symbols lsyms))))
    (SmartAppend
      ((fun ret =>
          if ret then
            SmartAppend (app_list.List [implode (lit "\n/* Windows Compatibility for CakeML FFI interface */\n\n")])
              (SmartAppend (windows_ffi_asm (REV ffi_names []))
                (app_list.List
                  [implode (lit "windows_cml_install:\n"), implode (lit "     movq    %rcx, %r9\n"),
                    implode (lit "     movq    %rdx, %r8\n"), implode (lit "     movq    %rsi, %rdx\n"),
                    implode (lit "     movq    %rdi, %rcx\n"), implode (lit "     jmp     cdecl(cml_install)\n")]))
          else
            SmartAppend (app_list.List [implode (lit "\n/* Windows Compatibility for CakeML FFI interface */\n\n")])
              (SmartAppend (windows_ffi_asm (REV ffi_names []))
                (app_list.List
                  [implode (lit "windows_cml_install:\n"), implode (lit "     movq    %rcx, %r9\n"),
                    implode (lit "     movq    %rdx, %r8\n"), implode (lit "     movq    %rsi, %rdx\n"),
                    implode (lit "     movq    %rdi, %rcx\n"), implode (lit "     jmp     cdecl(cml_install)\n"),
                    implode (lit "windows_cml_exit:\n"), implode (lit "     movq    %rcx, %r9\n"),
                    implode (lit "     movq    %rdx, %r8\n"), implode (lit "     movq    %rsi, %rdx\n"),
                    implode (lit "     movq    %rdi, %rcx\n"), implode (lit "     callq   cdecl(cml_exit)\n")])))
        ret)
      (if ret then
        SmartAppend
          (app_list.List
            [implode (lit "cml_enter:\n"), implode (lit "     sub     $0x30, %rsp\n"),
              implode (lit "     movq    %r12, -0x8(%rbp)\n"), implode (lit "     movq    %r13, -0x10(%rbp)\n"),
              implode (lit "     movq    %r14, -0x18(%rbp)\n"), implode (lit "     movq    %r15, -0x20(%rbp)\n"),
              implode (lit "     movq    %rbx, -0x28(%rbp)\n"), implode (lit "     jmp     cake_main\n"),
              implode (lit "\n"), implode (lit "windows_cake_enter:\n"), implode (lit "     movq    %rcx, %rdi\n"),
              implode (lit "     movq    %rdx, %rsi\n"), implode (lit "     movq    %r8, %rdx\n"),
              implode (lit "     movq    %r9, %rcx\n"), implode (lit "\n"), implode (lit "cake_enter:\n"),
              implode (lit "     pushq   %rbp\n"), implode (lit "     movq    %rsp, %rbp\n"),
              implode (lit "     sub     $0x30, %rsp\n"), implode (lit "     movq    %r12, -0x8(%rbp)\n"),
              implode (lit "     movq    %r13, -0x10(%rbp)\n"), implode (lit "     movq    %r14, -0x18(%rbp)\n"),
              implode (lit "     movq    %r15, -0x20(%rbp)\n"), implode (lit "     movq    %rbx, -0x28(%rbp)\n"),
              implode (lit "     movq    can_enter(%rip), %r11\n"), implode (lit "     cmp     $0, %r11\n"),
              implode (lit "     je      cake_err3\n"), implode (lit "     movq    $0, can_enter(%rip)\n"),
              implode (lit "     movq    ret_base(%rip), %r14\n"), implode (lit "     movq    ret_stack(%rip), %r12\n"),
              implode (lit "     movq    ret_stackend(%rip), %r13\n"),
              implode (lit "     lea     cake_return(%rip), %rax\n"), implode (lit "     jmp     *%r10\n"),
              implode (lit "     .p2align 4\n"), implode (lit "\n"), implode (lit "cml_return:\n"),
              implode (lit "     movq    %r14, ret_base(%rip)\n"), implode (lit "     movq    %r12, ret_stack(%rip)\n"),
              implode (lit "     movq    %r13, ret_stackend(%rip)\n"), implode (lit "\n"),
              implode (lit "cake_return:\n"), implode (lit "     movq    $1, can_enter(%rip)\n"),
              implode (lit "     mov     %edi, %eax\n"), implode (lit "     movq    -0x28(%rbp),%rbx\n"),
              implode (lit "     movq    -0x20(%rbp),%r15\n"), implode (lit "     movq    -0x18(%rbp),%r14\n"),
              implode (lit "     movq    -0x10(%rbp),%r13\n"), implode (lit "     movq    -0x8(%rbp),%r12\n"),
              implode (lit "     leave\n"), implode (lit "     ret\n"), implode (lit "     .p2align 4\n"),
              implode (lit "\n"), implode (lit "cake_err3:\n"), implode (lit "     pushq   %rax\n"),
              implode (lit "     movq    $3, %rdi\n"), implode (lit "     jmp     wcdecl(cml_err)\n"),
              implode (lit "     .p2align 4\n"), implode (lit "\n"), implode (lit "windows_cml_err:\n"),
              implode (lit "     movq    %rcx, %r9\n"), implode (lit "     movq    %rdx, %r8\n"),
              implode (lit "     movq    %rsi, %rdx\n"), implode (lit "     movq    %rdi, %rcx\n"),
              implode (lit "     jmp     cdecl(cml_err)\n"), implode (lit "\n")])
          (export_funcs lsyms exp)
      else app_list.List []))

end export_x64
