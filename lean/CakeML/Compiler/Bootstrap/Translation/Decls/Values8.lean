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
value_take riscvProg.riscv_config_v riscvProg.riscv_config_v_thm K4.riscvProg.temp
value_take mipsProg.mips_config_v mipsProg.mips_config_v_thm K4.mipsProg.temp
value_take x64Prog.x64_config_v x64Prog.x64_config_v_thm K4.x64Prog.temp
value_take ag32Prog.ag32_config_v ag32Prog.ag32_config_v_thm K4.ag32Prog.temp
value_take hol_baseProg.fempty_1_v hol_baseProg.fempty_1_v_thm K4.hol_baseProg.temp
