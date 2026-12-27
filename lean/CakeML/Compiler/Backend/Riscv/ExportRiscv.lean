import CakeML.Compiler.Backend.Export

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace export_riscv
open HOL
open misc (SmartAppend app_list)
open mlstring (implode mlstring)

/- HOL4: ∀ret pk.
    startup ret pk =
    SmartAppend
      (List
         [«\n»; «#### Start up code\n»; «\n»; «     .text\n»; «     .p2align 3\n»; «     .globl  cdecl(cml_main)\n»;
          «     .globl  cdecl(cml_heap)\n»; «     .globl  cdecl(cml_stack)\n»; «     .globl  cdecl(cml_stackend)\n»;
          «     .type   cml_main, function\n»; «cdecl(cml_main):\n»;
          «     la      a0,cake_main           # arg1: entry address\n»;
          «     ld      a1,cdecl(cml_heap)     # arg2: first address of heap\n»])
      (SmartAppend
         (List
            (if (¬pk) then
               [«     la      t3,cake_bitmaps\n»; «     sd      t3, 0(a1)              # store bitmap pointer\n»]
             else []))
         (SmartAppend
            (List
               [«     ld      a2,cdecl(cml_stack)    # arg3: first address of stack\n»;
                «     ld      a3,cdecl(cml_stackend) # arg4: first address past the stack\n»])
            (SmartAppend (List (if ret then [«     j       cml_enter\n»] else [«     j       cake_main\n»]))
               (List [«\n»])))) -/
def startup (ret : Prop) (pk : Prop) : app_list mlstring :=
  SmartAppend
    (app_list.List
      [implode (lit "\n"), implode (lit "#### Start up code\n"), implode (lit "\n"), implode (lit "     .text\n"),
        implode (lit "     .p2align 3\n"), implode (lit "     .globl  cdecl(cml_main)\n"),
        implode (lit "     .globl  cdecl(cml_heap)\n"), implode (lit "     .globl  cdecl(cml_stack)\n"),
        implode (lit "     .globl  cdecl(cml_stackend)\n"), implode (lit "     .type   cml_main, function\n"),
        implode (lit "cdecl(cml_main):\n"), implode (lit "     la      a0,cake_main           # arg1: entry address\n"),
        implode (lit "     ld      a1,cdecl(cml_heap)     # arg2: first address of heap\n")])
    (SmartAppend
      (app_list.List
        (if ¬pk then
          [implode (lit "     la      t3,cake_bitmaps\n"),
            implode (lit "     sd      t3, 0(a1)              # store bitmap pointer\n")]
        else []))
      (SmartAppend
        (app_list.List
          [implode (lit "     ld      a2,cdecl(cml_stack)    # arg3: first address of stack\n"),
            implode (lit "     ld      a3,cdecl(cml_stackend) # arg4: first address past the stack\n")])
        (SmartAppend
          (app_list.List
            (if ret then [implode (lit "     j       cml_enter\n")] else [implode (lit "     j       cake_main\n")]))
          (app_list.List [implode (lit "\n")]))))

/- HOL4: ffi_asm [] = Nil ∧
  ∀ffi ffis.
    ffi_asm (ffi::ffis) =
    SmartAppend (List [«cake_ffi»; ffi; «:\n»; «     tail cdecl(ffi»; ffi; «)\n»; «     .p2align 4\n»; «\n»])
      (ffi_asm ffis) -/
def ffi_asm : List mlstring → app_list mlstring
  | [] => app_list.Nil
  | ffi :: ffis =>
    SmartAppend
      (app_list.List
        [implode (lit "cake_ffi"), ffi, implode (lit ":\n"), implode (lit "     tail cdecl(ffi"), ffi,
          implode (lit ")\n"), implode (lit "     .p2align 4\n"), implode (lit "\n")])
      (ffi_asm ffis)

/- HOL4: ∀appl name label start len.
    export_func appl (name,label,start,len) =
    SmartAppend appl
      (List
         [«\n     .globl  cdecl(»; name; «)\n»; «     .type   »; name; «, function\n»; «cdecl(»; name; «):\n»;
          «     la      t0, »; name; «_jmp\n»; «     j       cake_enter\n»; name; «_jmp:\n»; «     j       »; label;
          «\n»]) -/
def export_func {α β : Type} : app_list mlstring → mlstring × mlstring × α × β → app_list mlstring
  | appl, (name, label, start, len) =>
    SmartAppend appl
      (app_list.List
        [implode (lit "\n     .globl  cdecl("), name, implode (lit ")\n"), implode (lit "     .type   "), name,
          implode (lit ", function\n"), implode (lit "cdecl("), name, implode (lit "):\n"),
          implode (lit "     la      t0, "), name, implode (lit "_jmp\n"), implode (lit "     j       cake_enter\n"),
          name, implode (lit "_jmp:\n"), implode (lit "     j       "), label, implode (lit "\n")])

/- HOL4: ∀lsyms exp. export_funcs lsyms exp = FOLDL export_func Nil (FILTER (flip (λx l. MEM x l) exp ∘ FST) lsyms) -/
def export_funcs {α β : Type} (lsyms : List (mlstring × mlstring × α × β)) (exp : List mlstring) : app_list mlstring :=
  FOLDL export_func app_list.Nil (FILTER (C (fun x l => MEM x l) exp ∘ Prod.fst) lsyms)

/- HOL4: ∀ffi_names bytes data syms exp ret pk.
    riscv_export ffi_names bytes data syms exp ret pk =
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
                                   [«#### CakeML FFI interface (each block is 16 bytes long)\n»; «\n»;
                                    «     .p2align 4\n»; «\n»])
                                (SmartAppend (ffi_asm (REV ffi_names []))
                                   (List
                                      [«cake_install:\n»; «     tail cdecl(cml_exit)\n»; «     .p2align 4\n»; «\n»;
                                       «cake_exit:\n»; «     j    cml_return\n»; «     .p2align 4\n»; «\n»;
                                       «cake_main:\n»; «\n»; «#### Generated machine code follows\n»; «\n»]))
                            else
                              SmartAppend
                                (List
                                   [«#### CakeML FFI interface (each block is 16 bytes long)\n»; «\n»;
                                    «     .p2align 4\n»; «\n»])
                                (SmartAppend (ffi_asm (REV ffi_names []))
                                   (List
                                      [«cake_install:\n»; «     tail cdecl(cml_exit)\n»; «     .p2align 4\n»; «\n»;
                                       «cake_exit:\n»; «     tail cdecl(cml_exit)\n»; «     .p2align 4\n»; «\n»;
                                       «cake_main:\n»; «\n»; «#### Generated machine code follows\n»; «\n»]))) ret))))))
         (SmartAppend (split16 (words_line «\t.byte » byte_to_string) bytes)
            (SmartAppend (List code_buffer)
               (SmartAppend (emit_symbols lsyms)
                  (if ret then
                     SmartAppend
                       (List
                          [«\n»; «\n»; «cml_enter:\n»; «     addi    sp, sp, -104\n»; «     sd      ra, 0(sp)\n»;
                           «     sd      s11, 8(sp)\n»; «     sd      s10, 16(sp)\n»; «     sd      s9, 24(sp)\n»;
                           «     sd      s8, 32(sp)\n»; «     sd      s7, 40(sp)\n»; «     sd      s6, 48(sp)\n»;
                           «     sd      s5, 56(sp)\n»; «     sd      s4, 64(sp)\n»; «     sd      s3, 72(sp)\n»;
                           «     sd      s2, 80(sp)\n»; «     sd      s1, 88(sp)\n»; «     sd      s0, 96(sp)\n»;
                           «     j       cake_main\n»; «     .p2align 4\n»; «\n»; «\n»; «cake_enter:\n»;
                           «     addi    sp, sp, -104\n»; «     sd      ra, 0(sp)\n»; «     sd      s11, 8(sp)\n»;
                           «     sd      s10, 16(sp)\n»; «     sd      s9, 24(sp)\n»; «     sd      s8, 32(sp)\n»;
                           «     sd      s7, 40(sp)\n»; «     sd      s6, 48(sp)\n»; «     sd      s5, 56(sp)\n»;
                           «     sd      s4, 64(sp)\n»; «     sd      s3, 72(sp)\n»; «     sd      s2, 80(sp)\n»;
                           «     sd      s1, 88(sp)\n»; «     sd      s0, 96(sp)\n»; «     la      t1, can_enter\n»;
                           «     ld      t2, 0(t1)\n»; «     beq     t2, zero, cake_err3\n»;
                           «     sd      zero, 0(t1)\n»; «     la      t1, ret_base\n»; «     ld      s10, 0(t1)\n»;
                           «     la      t1, ret_stack\n»; «     ld      s8, 0(t1)\n»;
                           «     la      t1, ret_stackend\n»; «     ld      s9, 0(t1)\n»;
                           «     la      ra, cake_return\n»; «     jr      t0\n»; «     .p2align 4\n»; «\n»; «\n»;
                           «cml_return:\n»; «     la      t1, ret_base\n»; «     sd      s10, 0(t1)\n»;
                           «     la      t1, ret_stack\n»; «     sd      s8, 0(t1)\n»;
                           «     la      t1, ret_stackend\n»; «     sd      s9, 0(t1)\n»; «\n»; «cake_return:\n»;
                           «     la      t1, can_enter\n»; «     li      t2, 1\n»; «     sd      t2, 0(t1)\n»;
                           «     ld      s0, 96(sp)\n»; «     ld      s1, 88(sp)\n»; «     ld      s2, 80(sp)\n»;
                           «     ld      s3, 72(sp)\n»; «     ld      s4, 64(sp)\n»; «     ld      s5, 56(sp)\n»;
                           «     ld      s6, 48(sp)\n»; «     ld      s7, 40(sp)\n»; «     ld      s8, 32(sp)\n»;
                           «     ld      s9, 24(sp)\n»; «     ld      s10, 16(sp)\n»; «     ld      s11, 8(sp)\n»;
                           «     ld      ra, 0(sp)\n»; «     addi    sp, sp, 104\n»; «     ret\n»; «     .p2align 4\n»;
                           «\n»; «\n»; «cake_err3:\n»; «     li      a0, 3\n»; «     j       cdecl(cml_err)\n»;
                           «     .p2align 4\n»; «\n»]) (export_funcs lsyms exp)
                   else List []))))) -/
def riscv_export (ffi_names : List mlstring) (bytes : List (word (Fin 8))) (data : List Nat) (syms : List (mlstring × Nat × Nat)) (exp : List mlstring) (ret : Prop) (pk : Prop) : app_list mlstring :=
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
                        [implode (lit "#### CakeML FFI interface (each block is 16 bytes long)\n"), implode (lit "\n"),
                          implode (lit "     .p2align 4\n"), implode (lit "\n")])
                      (SmartAppend (ffi_asm (REV ffi_names []))
                        (app_list.List
                          [implode (lit "cake_install:\n"), implode (lit "     tail cdecl(cml_exit)\n"),
                            implode (lit "     .p2align 4\n"), implode (lit "\n"), implode (lit "cake_exit:\n"),
                            implode (lit "     j    cml_return\n"), implode (lit "     .p2align 4\n"),
                            implode (lit "\n"), implode (lit "cake_main:\n"), implode (lit "\n"),
                            implode (lit "#### Generated machine code follows\n"), implode (lit "\n")]))
                  else
                    SmartAppend
                      (app_list.List
                        [implode (lit "#### CakeML FFI interface (each block is 16 bytes long)\n"), implode (lit "\n"),
                          implode (lit "     .p2align 4\n"), implode (lit "\n")])
                      (SmartAppend (ffi_asm (REV ffi_names []))
                        (app_list.List
                          [implode (lit "cake_install:\n"), implode (lit "     tail cdecl(cml_exit)\n"),
                            implode (lit "     .p2align 4\n"), implode (lit "\n"), implode (lit "cake_exit:\n"),
                            implode (lit "     tail cdecl(cml_exit)\n"), implode (lit "     .p2align 4\n"),
                            implode (lit "\n"), implode (lit "cake_main:\n"), implode (lit "\n"),
                            implode (lit "#### Generated machine code follows\n"), implode (lit "\n")])))
                ret))))))
    (SmartAppend («export».split16 («export».words_line (implode (lit "\t.byte ")) «export».byte_to_string) bytes)
      (SmartAppend (app_list.List «export».code_buffer)
        (SmartAppend («export».emit_symbols lsyms)
          (if ret then
            SmartAppend
              (app_list.List
                [implode (lit "\n"), implode (lit "\n"), implode (lit "cml_enter:\n"),
                  implode (lit "     addi    sp, sp, -104\n"), implode (lit "     sd      ra, 0(sp)\n"),
                  implode (lit "     sd      s11, 8(sp)\n"), implode (lit "     sd      s10, 16(sp)\n"),
                  implode (lit "     sd      s9, 24(sp)\n"), implode (lit "     sd      s8, 32(sp)\n"),
                  implode (lit "     sd      s7, 40(sp)\n"), implode (lit "     sd      s6, 48(sp)\n"),
                  implode (lit "     sd      s5, 56(sp)\n"), implode (lit "     sd      s4, 64(sp)\n"),
                  implode (lit "     sd      s3, 72(sp)\n"), implode (lit "     sd      s2, 80(sp)\n"),
                  implode (lit "     sd      s1, 88(sp)\n"), implode (lit "     sd      s0, 96(sp)\n"),
                  implode (lit "     j       cake_main\n"), implode (lit "     .p2align 4\n"), implode (lit "\n"),
                  implode (lit "\n"), implode (lit "cake_enter:\n"), implode (lit "     addi    sp, sp, -104\n"),
                  implode (lit "     sd      ra, 0(sp)\n"), implode (lit "     sd      s11, 8(sp)\n"),
                  implode (lit "     sd      s10, 16(sp)\n"), implode (lit "     sd      s9, 24(sp)\n"),
                  implode (lit "     sd      s8, 32(sp)\n"), implode (lit "     sd      s7, 40(sp)\n"),
                  implode (lit "     sd      s6, 48(sp)\n"), implode (lit "     sd      s5, 56(sp)\n"),
                  implode (lit "     sd      s4, 64(sp)\n"), implode (lit "     sd      s3, 72(sp)\n"),
                  implode (lit "     sd      s2, 80(sp)\n"), implode (lit "     sd      s1, 88(sp)\n"),
                  implode (lit "     sd      s0, 96(sp)\n"), implode (lit "     la      t1, can_enter\n"),
                  implode (lit "     ld      t2, 0(t1)\n"), implode (lit "     beq     t2, zero, cake_err3\n"),
                  implode (lit "     sd      zero, 0(t1)\n"), implode (lit "     la      t1, ret_base\n"),
                  implode (lit "     ld      s10, 0(t1)\n"), implode (lit "     la      t1, ret_stack\n"),
                  implode (lit "     ld      s8, 0(t1)\n"), implode (lit "     la      t1, ret_stackend\n"),
                  implode (lit "     ld      s9, 0(t1)\n"), implode (lit "     la      ra, cake_return\n"),
                  implode (lit "     jr      t0\n"), implode (lit "     .p2align 4\n"), implode (lit "\n"),
                  implode (lit "\n"), implode (lit "cml_return:\n"), implode (lit "     la      t1, ret_base\n"),
                  implode (lit "     sd      s10, 0(t1)\n"), implode (lit "     la      t1, ret_stack\n"),
                  implode (lit "     sd      s8, 0(t1)\n"), implode (lit "     la      t1, ret_stackend\n"),
                  implode (lit "     sd      s9, 0(t1)\n"), implode (lit "\n"), implode (lit "cake_return:\n"),
                  implode (lit "     la      t1, can_enter\n"), implode (lit "     li      t2, 1\n"),
                  implode (lit "     sd      t2, 0(t1)\n"), implode (lit "     ld      s0, 96(sp)\n"),
                  implode (lit "     ld      s1, 88(sp)\n"), implode (lit "     ld      s2, 80(sp)\n"),
                  implode (lit "     ld      s3, 72(sp)\n"), implode (lit "     ld      s4, 64(sp)\n"),
                  implode (lit "     ld      s5, 56(sp)\n"), implode (lit "     ld      s6, 48(sp)\n"),
                  implode (lit "     ld      s7, 40(sp)\n"), implode (lit "     ld      s8, 32(sp)\n"),
                  implode (lit "     ld      s9, 24(sp)\n"), implode (lit "     ld      s10, 16(sp)\n"),
                  implode (lit "     ld      s11, 8(sp)\n"), implode (lit "     ld      ra, 0(sp)\n"),
                  implode (lit "     addi    sp, sp, 104\n"), implode (lit "     ret\n"),
                  implode (lit "     .p2align 4\n"), implode (lit "\n"), implode (lit "\n"),
                  implode (lit "cake_err3:\n"), implode (lit "     li      a0, 3\n"),
                  implode (lit "     j       cdecl(cml_err)\n"), implode (lit "     .p2align 4\n"), implode (lit "\n")])
              (export_funcs lsyms exp)
          else app_list.List []))))

end export_riscv
