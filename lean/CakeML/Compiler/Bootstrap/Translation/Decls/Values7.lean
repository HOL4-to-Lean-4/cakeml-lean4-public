import CakeML.Compiler.Bootstrap.Translation.Decls.Take
import CakeML.Compiler.Bootstrap.Translation.Proofs.Arm7ProgThms
import CakeML.Compiler.Bootstrap.Translation.Proofs.Arm8ProgThms
import CakeML.Compiler.Bootstrap.Translation.Proofs.RiscvProgThms
import CakeML.Compiler.Bootstrap.Translation.Proofs.MipsProgThms
import CakeML.Compiler.Bootstrap.Translation.Proofs.X64ProgThms
import CakeML.Compiler.Bootstrap.Translation.Proofs.Ag32ProgThms
import CakeML.Compiler.Bootstrap.Translation.Proofs.HolBaseProgThms
import CakeML.Compiler.Bootstrap.Translation.Proofs.BasisDefProgThms
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000
value_take arm7Prog.arm7_enc_skip_v arm7Prog.arm7_enc_skip_v_thm K4.arm7Prog.temp.old89
value_take arm8Prog.arm8_enc_skip_v arm8Prog.arm8_enc_skip_v_thm K4.arm8Prog.temp.old120
value_take riscvProg.riscv_enc_skip_v riscvProg.riscv_enc_skip_v_thm K4.riscvProg.temp.old66
value_take mipsProg.mips_enc_skip_v mipsProg.mips_enc_skip_v_thm K4.mipsProg.temp.old74
theorem M22S.basis_defProg.basis_v : Aux.BasisDefValue.P basis_defProg.basis_v := Aux.BasisDefValue.basis_v_full
