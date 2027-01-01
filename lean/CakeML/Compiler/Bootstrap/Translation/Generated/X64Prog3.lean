import CakeML.Compiler.Bootstrap.Translation.Generated.X64Prog2
noncomputable section
open Classical
set_option linter.unusedVariables false

namespace x64Prog
open HOL
open ag32Prog (ASM_ASM_CONFIG_TYPE)
open asm (AddCarry AddOverflow Addr Binop Call Const FP FPAbs FPAdd FPDiv FPEqual FPFromInt FPLess FPLessEqual FPMov FPMovFromReg FPMovToReg FPMul FPNeg FPSqrt FPSub FPToInt Imm Inst Jump JumpCmp JumpReg Load Load16 Load32 Load8 Loc LongDiv LongMul Lower Mem NotEqual NotLess NotLower NotTest Reg Skip Store Store16 Store32 Store8 SubOverflow Xor addr asm asm_config binop cmp fp inst memop reg_imm)
open ast (Andalso App Asr BoolT Compare Con Equality FromTo Fun Geq Ident If IntLit IntT Leq Let ListAppend Lit Log Lsl Lsr Lt Mat Opapp Orelse Pcon Pvar Ror RoundDown StrLit W64 W8 Word64 Word8 WordT div_round exp lop op opb pat prim_type shift test word_size)
open mipsProg (mipsProg_env_70)
open ml_hol_kernel_funsProg (init_axioms_v init_context_v init_term_constants_v init_type_constants_v)
open ml_prog (empty_env eval_rel init_env merge_env write write_cons write_mod)
open ml_translator (LIST_TYPE WORD build_state no_change_refs)
open mlstring (implode mlstring)
open repl_moduleProg (Repl_init_readNextString_v count_init_val errorMessage_init_val freq_init_val isEOF_init_val)
open semanticPrimitives (Closure Conv ExnStamp Litv Refv TypeStamp W8array sem_env stamp state store_v v)
open x64_target (x64_config x64_enc)

/- HOL4: ∀a c. x64_enc_Arith_Asr_Imm a c = x64_enc (Inst (Arith (Shift Asr a a (Imm c)))) -/
def x64_enc_Arith_Asr_Imm (a : Nat) (c : Int) : List (word (Fin 8)) :=
  x64_enc (Inst (asm.Arith (asm.Shift Asr a a (Imm c))))

/- HOL4: ∀a c. x64_enc_Arith_And_Reg a c = x64_enc (Inst (Arith (Binop And a a (Reg c)))) -/
def x64_enc_Arith_And_Reg (a : Nat) (c : Nat) : List (word (Fin 8)) :=
  x64_enc (Inst (asm.Arith (Binop asm.And a a (Reg c))))

/- HOL4: ∀a c. x64_enc_Arith_And_Imm a c = x64_enc (Inst (Arith (Binop And a a (Imm c)))) -/
def x64_enc_Arith_And_Imm (a : Nat) (c : Int) : List (word (Fin 8)) :=
  x64_enc (Inst (asm.Arith (Binop asm.And a a (Imm c))))

/- HOL4: ∀a c d. x64_enc_Arith_AddOverflow a c d = x64_enc (Inst (Arith (AddOverflow a a c d))) -/
def x64_enc_Arith_AddOverflow (a : Nat) (c : Nat) (d : Nat) : List (word (Fin 8)) :=
  x64_enc (Inst (asm.Arith (AddOverflow a a c d)))

/- HOL4: ∀a c d. x64_enc_Arith_AddCarry a c d = x64_enc (Inst (Arith (AddCarry a a c d))) -/
def x64_enc_Arith_AddCarry (a : Nat) (c : Nat) (d : Nat) : List (word (Fin 8)) :=
  x64_enc (Inst (asm.Arith (AddCarry a a c d)))

/- HOL4: ∀a c. x64_enc_Arith_Add_Reg a c = x64_enc (Inst (Arith (Binop Add a a (Reg c)))) -/
def x64_enc_Arith_Add_Reg (a : Nat) (c : Nat) : List (word (Fin 8)) :=
  x64_enc (Inst (asm.Arith (Binop asm.Add a a (Reg c))))

/- HOL4: ∀a c. x64_enc_Arith_Add_Imm a c = x64_enc (Inst (Arith (Binop Add a a (Imm c)))) -/
def x64_enc_Arith_Add_Imm (a : Nat) (c : Int) : List (word (Fin 8)) :=
  x64_enc (Inst (asm.Arith (Binop asm.Add a a (Imm c))))

end x64Prog
