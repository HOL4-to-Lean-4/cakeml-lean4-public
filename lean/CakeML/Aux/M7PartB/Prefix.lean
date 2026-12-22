import CakeML.Aux.M7PartB.Declarations
import CakeML.Basis.SocketIOProg
noncomputable section
namespace Aux.M7PartB
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate evaluateProps ml_prog Aux.Programs
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {φ : Type}

def startState (ffi : ffi_state φ) (po : Nat → Nat → Prop) :=
  {init_state ffi with ptr_eq_oracle := po}

theorem prefix31 (ffi : ffi_state φ) (po : Nat → Nat → Prop) :
    Decls init_env (startState ffi po)
      [dec_0, dec_1, dec_2, dec_3, dec_4, dec_5, dec_6, dec_7, dec_8,
       dec_9, dec_10, dec_11, dec_12, dec_13, dec_14, dec_15, dec_16, dec_17,
       dec_18, dec_19, dec_20, dec_21, dec_22, dec_23, dec_24, dec_27, dec_28,
       dec_38, dec_52, dec_129, dec_136]
      ListProg.ListProg_env_81
      { startState ffi po with next_type_stamp := 6, next_exn_stamp := 4 } := by
  have h := startDecls init_env (startState ffi po)
  have h := stepDecl dec_0 std_prelude.std_prelude_env h rfl rfl rfl
  have h := stepDecl dec_1 std_prelude.std_prelude_env_0 h rfl rfl rfl
  have h := stepDecl dec_2 std_prelude.std_prelude_env_1 h rfl rfl rfl
  have h := stepDecl dec_3 std_prelude.std_prelude_env_2 h rfl rfl rfl
  have h := stepDecl dec_4 std_prelude.std_prelude_env_3 h rfl rfl rfl
  have h := stepDecl dec_5 std_prelude.std_prelude_env_4 h rfl rfl rfl
  have h := stepDecl dec_6 std_prelude.std_prelude_env_5 h rfl rfl rfl
  have h := stepDecl dec_7 std_prelude.std_prelude_env_6 h rfl rfl rfl
  have h := stepDecl dec_8 std_prelude.std_prelude_env_7 h rfl rfl rfl
  have h := stepDecl dec_9 std_prelude.std_prelude_env_8 h rfl rfl rfl
  have h := stepDecl dec_10 std_prelude.std_prelude_env_9 h rfl rfl rfl
  have h := stepDecl dec_11 std_prelude.std_prelude_env_10 h rfl rfl rfl
  have h := stepDecl dec_12 std_prelude.std_prelude_env_11 h rfl rfl rfl
  have h := stepDecl dec_13 std_prelude.std_prelude_env_12 h rfl rfl rfl
  have h := stepDecl dec_14 std_prelude.std_prelude_env_13 h rfl rfl rfl
  have h := stepDecl dec_15 std_prelude.std_prelude_env_14 h rfl rfl rfl
  have h := stepDecl dec_16 std_prelude.std_prelude_env_15 h rfl rfl rfl
  have h := stepDecl dec_17 std_prelude.std_prelude_env_16 h rfl rfl rfl
  have h := stepDecl dec_18 std_prelude.std_prelude_env_17 h rfl rfl rfl
  have h := stepDecl dec_19 std_prelude.std_prelude_env_18 h rfl rfl rfl
  have h := stepDecl dec_20 std_prelude.std_prelude_env_19 h rfl rfl rfl
  have h := stepDecl dec_21 std_prelude.std_prelude_env_20 h rfl rfl rfl
  have h := stepDecl dec_22 std_prelude.std_prelude_env_21 h rfl rfl rfl
  have h := stepDecl dec_23 std_prelude.std_prelude_env_22 h rfl rfl rfl
  have h := stepDecl dec_24 std_prelude.std_prelude_env_23 h rfl rfl rfl
  have g1 := enterDecls h
  have g1 := stepDecl dec_25 std_prelude.std_prelude_env_24 g1 rfl rfl rfl
  have g2 := enterDecls g1
  have g2 := stepDecl dec_26 std_prelude.std_prelude_env_25 g2 rfl rfl rfl
  have h := finishLocal std_prelude.std_prelude_env_26 h g1 g2 rfl
  have h := stepDecl dec_28 cfDiv.cfDiv_env h rfl rfl rfl
  have g1 := enterDecls h
  have g1 := stepDecl dec_29 empty_env g1 rfl rfl rfl
  have g1 := stepDecl dec_30 RuntimeProg.RuntimeProg_env g1 rfl rfl rfl
  have g1 := stepDecl dec_31 RuntimeProg.RuntimeProg_env_0 g1 rfl rfl rfl
  have g1 := stepDecl dec_32 RuntimeProg.RuntimeProg_env_1 g1 rfl rfl rfl
  have g1 := stepDecl dec_33 RuntimeProg.RuntimeProg_env_2 g1 rfl rfl rfl
  have g1 := stepDecl dec_34 RuntimeProg.RuntimeProg_env_3 g1 rfl rfl rfl
  have g1 := stepDecl dec_35 RuntimeProg.RuntimeProg_env_4 g1 rfl rfl rfl
  have g1 := stepDecl dec_36 RuntimeProg.RuntimeProg_env_5 g1 rfl rfl rfl
  have g1 := stepDecl dec_37 RuntimeProg.RuntimeProg_env_6 g1 rfl rfl rfl
  have h := finishModule RuntimeProg.RuntimeProg_env_7 (mlit "Runtime") h g1 rfl
  have g1 := enterDecls h
  have g1 := stepDecl dec_39 empty_env g1 rfl rfl rfl
  have g1 := stepDecl dec_40 OptionProg.OptionProg_env g1 rfl rfl rfl
  have g1 := stepDecl dec_41 OptionProg.OptionProg_env_0 g1 rfl rfl rfl
  have g1 := stepDecl dec_42 OptionProg.OptionProg_env_1 g1 rfl rfl rfl
  have g1 := stepDecl dec_43 OptionProg.OptionProg_env_2 g1 rfl rfl rfl
  have g1 := stepDecl dec_44 OptionProg.OptionProg_env_3 g1 rfl rfl rfl
  have g1 := stepDecl dec_45 OptionProg.OptionProg_env_4 g1 rfl rfl rfl
  have g1 := stepDecl dec_46 OptionProg.OptionProg_env_5 g1 rfl rfl rfl
  have g1 := stepDecl dec_47 OptionProg.OptionProg_env_6 g1 rfl rfl rfl
  have g1 := stepDecl dec_48 OptionProg.OptionProg_env_7 g1 rfl rfl rfl
  have g1 := stepDecl dec_49 OptionProg.OptionProg_env_8 g1 rfl rfl rfl
  have g1 := stepDecl dec_50 OptionProg.OptionProg_env_9 g1 rfl rfl rfl
  have g1 := stepDecl dec_51 OptionProg.OptionProg_env_10 g1 rfl rfl rfl
  have h := finishModule OptionProg.OptionProg_env_11 (mlit "Option") h g1 rfl
  have g1 := enterDecls h
  have g1 := stepDecl dec_53 empty_env g1 rfl rfl rfl
  have g1 := stepDecl dec_54 ListProg.ListProg_env g1 rfl rfl rfl
  have g2 := enterDecls g1
  have g2 := stepDecl dec_55 ListProg.ListProg_env_0 g2 rfl rfl rfl
  have g3 := enterDecls g2
  have g3 := stepDecl dec_56 ListProg.ListProg_env_1 g3 rfl rfl rfl
  have g4 := enterDecls g3
  have g4 := stepDecl dec_57 ListProg.ListProg_env_2 g4 rfl rfl rfl
  have g4 := stepDecl dec_58 ListProg.ListProg_env_3 g4 rfl rfl rfl
  have g4 := stepDecl dec_59 ListProg.ListProg_env_4 g4 rfl rfl rfl
  have g4 := stepDecl dec_60 ListProg.ListProg_env_5 g4 rfl rfl rfl
  have g5 := enterDecls g4
  have g5 := stepDecl dec_61 ListProg.ListProg_env_6 g5 rfl rfl rfl
  have g5 := stepDecl dec_62 ListProg.ListProg_env_7 g5 rfl rfl rfl
  have g5 := stepDecl dec_63 ListProg.ListProg_env_8 g5 rfl rfl rfl
  have g5 := stepDecl dec_64 ListProg.ListProg_env_9 g5 rfl rfl rfl
  have g5 := stepDecl dec_65 ListProg.ListProg_env_10 g5 rfl rfl rfl
  have g5 := stepDecl dec_66 ListProg.ListProg_env_11 g5 rfl rfl rfl
  have g5 := stepDecl dec_67 ListProg.ListProg_env_12 g5 rfl rfl rfl
  have g5 := stepDecl dec_68 ListProg.ListProg_env_13 g5 rfl rfl rfl
  have g5 := stepDecl dec_69 ListProg.ListProg_env_14 g5 rfl rfl rfl
  have g5 := stepDecl dec_70 ListProg.ListProg_env_15 g5 rfl rfl rfl
  have g5 := stepDecl dec_71 ListProg.ListProg_env_16 g5 rfl rfl rfl
  have g5 := stepDecl dec_72 ListProg.ListProg_env_17 g5 rfl rfl rfl
  have g5 := stepDecl dec_73 ListProg.ListProg_env_18 g5 rfl rfl rfl
  have g5 := stepDecl dec_74 ListProg.ListProg_env_19 g5 rfl rfl rfl
  have g5 := stepDecl dec_75 ListProg.ListProg_env_20 g5 rfl rfl rfl
  have g5 := stepDecl dec_76 ListProg.ListProg_env_21 g5 rfl rfl rfl
  have g5 := stepDecl dec_77 ListProg.ListProg_env_22 g5 rfl rfl rfl
  have g5 := stepDecl dec_78 ListProg.ListProg_env_23 g5 rfl rfl rfl
  have g6 := enterDecls g5
  have g6 := stepDecl dec_79 ListProg.ListProg_env_24 g6 rfl rfl rfl
  have g7 := enterDecls g6
  have g7 := stepDecl dec_80 ListProg.ListProg_env_25 g7 rfl rfl rfl
  have g7 := stepDecl dec_81 ListProg.ListProg_env_26 g7 rfl rfl rfl
  have g7 := stepDecl dec_82 ListProg.ListProg_env_27 g7 rfl rfl rfl
  have g7 := stepDecl dec_83 ListProg.ListProg_env_28 g7 rfl rfl rfl
  have g7 := stepDecl dec_84 ListProg.ListProg_env_29 g7 rfl rfl rfl
  have g8 := enterDecls g7
  have g8 := stepDecl dec_85 ListProg.ListProg_env_30 g8 rfl rfl rfl
  have g9 := enterDecls g8
  have g9 := stepDecl dec_86 ListProg.ListProg_env_31 g9 rfl rfl rfl
  have g9 := stepDecl dec_87 ListProg.ListProg_env_32 g9 rfl rfl rfl
  have g10 := enterDecls g9
  have g10 := stepDecl dec_88 ListProg.ListProg_env_33 g10 rfl rfl rfl
  have g11 := enterDecls g10
  have g11 := stepDecl dec_89 ListProg.ListProg_env_34 g11 rfl rfl rfl
  have g11 := stepDecl dec_90 ListProg.ListProg_env_35 g11 rfl rfl rfl
  have g11 := stepDecl dec_91 ListProg.ListProg_env_36 g11 rfl rfl rfl
  have g11 := stepDecl dec_92 ListProg.ListProg_env_37 g11 rfl rfl rfl
  have g11 := stepDecl dec_93 ListProg.ListProg_env_38 g11 rfl rfl rfl
  have g11 := stepDecl dec_94 ListProg.ListProg_env_39 g11 rfl rfl rfl
  have g12 := enterDecls g11
  have g12 := stepDecl dec_95 ListProg.ListProg_env_40 g12 rfl rfl rfl
  have g13 := enterDecls g12
  have g13 := stepDecl dec_96 ListProg.ListProg_env_41 g13 rfl rfl rfl
  have g13 := stepDecl dec_97 ListProg.ListProg_env_42 g13 rfl rfl rfl
  have g13 := stepDecl dec_98 ListProg.ListProg_env_43 g13 rfl rfl rfl
  have g13 := stepDecl dec_99 ListProg.ListProg_env_44 g13 rfl rfl rfl
  have g13 := stepDecl dec_100 ListProg.ListProg_env_45 g13 rfl rfl rfl
  have g13 := stepDecl dec_101 ListProg.ListProg_env_46 g13 rfl rfl rfl
  have g13 := stepDecl dec_102 ListProg.ListProg_env_47 g13 rfl rfl rfl
  have g13 := stepDecl dec_103 ListProg.ListProg_env_48 g13 rfl rfl rfl
  have g13 := stepDecl dec_104 ListProg.ListProg_env_49 g13 rfl rfl rfl
  have g13 := stepDecl dec_105 ListProg.ListProg_env_50 g13 rfl rfl rfl
  have g13 := stepDecl dec_106 ListProg.ListProg_env_51 g13 rfl rfl rfl
  have g13 := stepDecl dec_107 ListProg.ListProg_env_52 g13 rfl rfl rfl
  have g13 := stepDecl dec_108 ListProg.ListProg_env_53 g13 rfl rfl rfl
  have g13 := stepDecl dec_109 ListProg.ListProg_env_54 g13 rfl rfl rfl
  have g13 := stepDecl dec_110 ListProg.ListProg_env_55 g13 rfl rfl rfl
  have g13 := stepDecl dec_111 ListProg.ListProg_env_56 g13 rfl rfl rfl
  have g13 := stepDecl dec_112 ListProg.ListProg_env_57 g13 rfl rfl rfl
  have g14 := enterDecls g13
  have g14 := stepDecl dec_113 ListProg.ListProg_env_58 g14 rfl rfl rfl
  have g14 := stepDecl dec_114 ListProg.ListProg_env_59 g14 rfl rfl rfl
  have g14 := stepDecl dec_115 ListProg.ListProg_env_60 g14 rfl rfl rfl
  have g14 := stepDecl dec_116 ListProg.ListProg_env_61 g14 rfl rfl rfl
  have g14 := stepDecl dec_117 ListProg.ListProg_env_62 g14 rfl rfl rfl
  have g14 := stepDecl dec_118 ListProg.ListProg_env_63 g14 rfl rfl rfl
  have g14 := stepDecl dec_119 ListProg.ListProg_env_64 g14 rfl rfl rfl
  have g14 := stepDecl dec_120 ListProg.ListProg_env_65 g14 rfl rfl rfl
  have g15 := enterDecls g14
  have g15 := stepDecl dec_121 ListProg.ListProg_env_66 g15 rfl rfl rfl
  have g13 := finishLocal ListProg.ListProg_env_67 g13 g14 g15 rfl
  have g11 := finishLocal ListProg.ListProg_env_68 g11 g12 g13 rfl
  have g9 := finishLocal ListProg.ListProg_env_69 g9 g10 g11 rfl
  have g7 := finishLocal ListProg.ListProg_env_70 g7 g8 g9 rfl
  have g5 := finishLocal ListProg.ListProg_env_71 g5 g6 g7 rfl
  have g3 := finishLocal ListProg.ListProg_env_72 g3 g4 g5 rfl
  have g1 := finishLocal ListProg.ListProg_env_73 g1 g2 g3 rfl
  have h := finishModule ListProg.ListProg_env_74 (mlit "List") h g1 rfl
  have g1 := enterDecls h
  have g1 := stepDecl dec_130 ListProg.ListProg_env_75 g1 rfl rfl rfl
  have g1 := stepDecl dec_131 ListProg.ListProg_env_76 g1 rfl rfl rfl
  have g1 := stepDecl dec_132 ListProg.ListProg_env_77 g1 rfl rfl rfl
  have g1 := stepDecl dec_133 ListProg.ListProg_env_78 g1 rfl rfl rfl
  have g1 := stepDecl dec_134 ListProg.ListProg_env_79 g1 rfl rfl rfl
  have g1 := stepDecl dec_135 ListProg.ListProg_env_80 g1 rfl rfl rfl
  have h := finishModule ListProg.ListProg_env_81 (mlit "Alist") h g1 rfl
  exact h

theorem prefix33 (ffi : ffi_state φ) (po : Nat → Nat → Prop) :
    Decls init_env (startState ffi po)
      [dec_0, dec_1, dec_2, dec_3, dec_4, dec_5, dec_6, dec_7, dec_8,
       dec_9, dec_10, dec_11, dec_12, dec_13, dec_14, dec_15, dec_16, dec_17,
       dec_18, dec_19, dec_20, dec_21, dec_22, dec_23, dec_24, dec_27, dec_28,
       dec_38, dec_52, dec_129, dec_136, dec_177, dec_231]
      StringProg.StringProg_env_51
      { startState ffi po with next_type_stamp := 6, next_exn_stamp := 4 } := by
  have h := prefix31 ffi po
  have g1 := enterDecls h
  have g1 := stepDecl dec_137 empty_env g1 rfl rfl rfl
  have g1 := stepDecl dec_138 VectorProg.VectorProg_env g1 rfl rfl rfl
  have g1 := stepDecl dec_139 VectorProg.VectorProg_env_0 g1 rfl rfl rfl
  have g1 := stepDecl dec_140 VectorProg.VectorProg_env_1 g1 rfl rfl rfl
  have g1 := stepDecl dec_141 VectorProg.VectorProg_env_2 g1 rfl rfl rfl
  have g1 := stepDecl dec_142 VectorProg.VectorProg_env_3 g1 rfl rfl rfl
  have g2 := enterDecls g1
  have g2 := stepDecl dec_143 VectorProg.VectorProg_env_4 g2 rfl rfl rfl
  have g3 := enterDecls g2
  have g3 := stepDecl dec_144 VectorProg.VectorProg_env_5 g3 rfl rfl rfl
  have g3 := stepDecl dec_145 VectorProg.VectorProg_env_6 g3 rfl rfl rfl
  have g3 := stepDecl dec_146 VectorProg.VectorProg_env_7 g3 rfl rfl rfl
  have g3 := stepDecl dec_147 VectorProg.VectorProg_env_8 g3 rfl rfl rfl
  have g3 := stepDecl dec_148 VectorProg.VectorProg_env_9 g3 rfl rfl rfl
  have g4 := enterDecls g3
  have g4 := stepDecl dec_149 VectorProg.VectorProg_env_10 g4 rfl rfl rfl
  have g5 := enterDecls g4
  have g5 := stepDecl dec_150 VectorProg.VectorProg_env_11 g5 rfl rfl rfl
  have g6 := enterDecls g5
  have g6 := stepDecl dec_151 VectorProg.VectorProg_env_12 g6 rfl rfl rfl
  have g7 := enterDecls g6
  have g7 := stepDecl dec_152 VectorProg.VectorProg_env_13 g7 rfl rfl rfl
  have g8 := enterDecls g7
  have g8 := stepDecl dec_153 VectorProg.VectorProg_env_14 g8 rfl rfl rfl
  have g9 := enterDecls g8
  have g9 := stepDecl dec_154 VectorProg.VectorProg_env_15 g9 rfl rfl rfl
  have g10 := enterDecls g9
  have g10 := stepDecl dec_155 VectorProg.VectorProg_env_16 g10 rfl rfl rfl
  have g11 := enterDecls g10
  have g11 := stepDecl dec_156 VectorProg.VectorProg_env_17 g11 rfl rfl rfl
  have g12 := enterDecls g11
  have g12 := stepDecl dec_157 VectorProg.VectorProg_env_18 g12 rfl rfl rfl
  have g13 := enterDecls g12
  have g13 := stepDecl dec_158 VectorProg.VectorProg_env_19 g13 rfl rfl rfl
  have g14 := enterDecls g13
  have g14 := stepDecl dec_159 VectorProg.VectorProg_env_20 g14 rfl rfl rfl
  have g15 := enterDecls g14
  have g15 := stepDecl dec_160 VectorProg.VectorProg_env_21 g15 rfl rfl rfl
  have g16 := enterDecls g15
  have g16 := stepDecl dec_161 VectorProg.VectorProg_env_22 g16 rfl rfl rfl
  have g17 := enterDecls g16
  have g17 := stepDecl dec_162 VectorProg.VectorProg_env_23 g17 rfl rfl rfl
  have g18 := enterDecls g17
  have g18 := stepDecl dec_163 VectorProg.VectorProg_env_24 g18 rfl rfl rfl
  have g19 := enterDecls g18
  have g19 := stepDecl dec_164 VectorProg.VectorProg_env_25 g19 rfl rfl rfl
  have g20 := enterDecls g19
  have g20 := stepDecl dec_165 VectorProg.VectorProg_env_26 g20 rfl rfl rfl
  have g21 := enterDecls g20
  have g21 := stepDecl dec_166 VectorProg.VectorProg_env_27 g21 rfl rfl rfl
  have g19 := finishLocal VectorProg.VectorProg_env_28 g19 g20 g21 rfl
  have g17 := finishLocal VectorProg.VectorProg_env_29 g17 g18 g19 rfl
  have g15 := finishLocal VectorProg.VectorProg_env_30 g15 g16 g17 rfl
  have g13 := finishLocal VectorProg.VectorProg_env_31 g13 g14 g15 rfl
  have g11 := finishLocal VectorProg.VectorProg_env_32 g11 g12 g13 rfl
  have g9 := finishLocal VectorProg.VectorProg_env_33 g9 g10 g11 rfl
  have g7 := finishLocal VectorProg.VectorProg_env_34 g7 g8 g9 rfl
  have g5 := finishLocal VectorProg.VectorProg_env_35 g5 g6 g7 rfl
  have g3 := finishLocal VectorProg.VectorProg_env_36 g3 g4 g5 rfl
  have g1 := finishLocal VectorProg.VectorProg_env_37 g1 g2 g3 rfl
  have h := finishModule VectorProg.VectorProg_env_38 (mlit "Vector") h g1 rfl
  have g1 := enterDecls h
  have g1 := stepDecl dec_178 empty_env g1 rfl rfl rfl
  have g1 := stepDecl dec_179 StringProg.StringProg_env g1 rfl rfl rfl
  have g1 := stepDecl dec_180 StringProg.StringProg_env_0 g1 rfl rfl rfl
  have g1 := stepDecl dec_181 StringProg.StringProg_env_1 g1 rfl rfl rfl
  have g1 := stepDecl dec_182 StringProg.StringProg_env_2 g1 rfl rfl rfl
  have g2 := enterDecls g1
  have g2 := stepDecl dec_183 StringProg.StringProg_env_3 g2 rfl rfl rfl
  have g2 := stepDecl dec_184 StringProg.StringProg_env_4 g2 rfl rfl rfl
  have g2 := stepDecl dec_185 StringProg.StringProg_env_5 g2 rfl rfl rfl
  have g2 := stepDecl dec_186 StringProg.StringProg_env_6 g2 rfl rfl rfl
  have g2 := stepDecl dec_187 StringProg.StringProg_env_7 g2 rfl rfl rfl
  have g1 := finishModule StringProg.StringProg_env_8 (mlit "Fast") g1 g2 rfl
  have g1 := stepDecl dec_189 StringProg.StringProg_env_9 g1 rfl rfl rfl
  have g1 := stepDecl dec_190 StringProg.StringProg_env_10 g1 rfl rfl rfl
  have g1 := stepDecl dec_191 StringProg.StringProg_env_11 g1 rfl rfl rfl
  have g1 := stepDecl dec_192 StringProg.StringProg_env_12 g1 rfl rfl rfl
  have g1 := stepDecl dec_193 StringProg.StringProg_env_13 g1 rfl rfl rfl
  have g1 := stepDecl dec_194 StringProg.StringProg_env_14 g1 rfl rfl rfl
  have g1 := stepDecl dec_195 StringProg.StringProg_env_15 g1 rfl rfl rfl
  have g1 := stepDecl dec_196 StringProg.StringProg_env_16 g1 rfl rfl rfl
  have g1 := stepDecl dec_197 StringProg.StringProg_env_17 g1 rfl rfl rfl
  have g1 := stepDecl dec_198 StringProg.StringProg_env_18 g1 rfl rfl rfl
  have g1 := stepDecl dec_199 StringProg.StringProg_env_19 g1 rfl rfl rfl
  have g1 := stepDecl dec_200 StringProg.StringProg_env_20 g1 rfl rfl rfl
  have g1 := stepDecl dec_201 StringProg.StringProg_env_21 g1 rfl rfl rfl
  have g1 := stepDecl dec_202 StringProg.StringProg_env_22 g1 rfl rfl rfl
  have g2 := enterDecls g1
  have g2 := stepDecl dec_203 StringProg.StringProg_env_23 g2 rfl rfl rfl
  have g3 := enterDecls g2
  have g3 := stepDecl dec_204 StringProg.StringProg_env_24 g3 rfl rfl rfl
  have g4 := enterDecls g3
  have g4 := stepDecl dec_205 StringProg.StringProg_env_25 g4 rfl rfl rfl
  have g5 := enterDecls g4
  have g5 := stepDecl dec_206 StringProg.StringProg_env_26 g5 rfl rfl rfl
  have g6 := enterDecls g5
  have g6 := stepDecl dec_207 StringProg.StringProg_env_27 g6 rfl rfl rfl
  have g7 := enterDecls g6
  have g7 := stepDecl dec_208 StringProg.StringProg_env_28 g7 rfl rfl rfl
  have g8 := enterDecls g7
  have g8 := stepDecl dec_209 StringProg.StringProg_env_29 g8 rfl rfl rfl
  have g9 := enterDecls g8
  have g9 := stepDecl dec_210 StringProg.StringProg_env_30 g9 rfl rfl rfl
  have g9 := stepDecl dec_211 StringProg.StringProg_env_31 g9 rfl rfl rfl
  have g10 := enterDecls g9
  have g10 := stepDecl dec_212 StringProg.StringProg_env_32 g10 rfl rfl rfl
  have g11 := enterDecls g10
  have g11 := stepDecl dec_213 StringProg.StringProg_env_33 g11 rfl rfl rfl
  have g11 := stepDecl dec_214 StringProg.StringProg_env_34 g11 rfl rfl rfl
  have g11 := stepDecl dec_215 StringProg.StringProg_env_35 g11 rfl rfl rfl
  have g11 := stepDecl dec_216 StringProg.StringProg_env_36 g11 rfl rfl rfl
  have g11 := stepDecl dec_217 StringProg.StringProg_env_37 g11 rfl rfl rfl
  have g12 := enterDecls g11
  have g12 := stepDecl dec_218 StringProg.StringProg_env_38 g12 rfl rfl rfl
  have g13 := enterDecls g12
  have g13 := stepDecl dec_219 StringProg.StringProg_env_39 g13 rfl rfl rfl
  have g13 := stepDecl dec_220 StringProg.StringProg_env_40 g13 rfl rfl rfl
  have g14 := enterDecls g13
  have g14 := stepDecl dec_221 StringProg.StringProg_env_41 g14 rfl rfl rfl
  have g15 := enterDecls g14
  have g15 := stepDecl dec_222 StringProg.StringProg_env_42 g15 rfl rfl rfl
  have g15 := stepDecl dec_223 StringProg.StringProg_env_43 g15 rfl rfl rfl
  have g13 := finishLocal StringProg.StringProg_env_44 g13 g14 g15 rfl
  have g11 := finishLocal StringProg.StringProg_env_45 g11 g12 g13 rfl
  have g9 := finishLocal StringProg.StringProg_env_46 g9 g10 g11 rfl
  have g7 := finishLocal StringProg.StringProg_env_47 g7 g8 g9 rfl
  have g5 := finishLocal StringProg.StringProg_env_48 g5 g6 g7 rfl
  have g3 := finishLocal StringProg.StringProg_env_49 g3 g4 g5 rfl
  have g1 := finishLocal StringProg.StringProg_env_50 g1 g2 g3 rfl
  have h := finishModule StringProg.StringProg_env_51 (mlit "String") h g1 rfl
  exact h

theorem prefix67 (ffi : ffi_state φ) (po : Nat → Nat → Prop) :
    Decls init_env (startState ffi po)
      [dec_0, dec_1, dec_2, dec_3, dec_4, dec_5, dec_6, dec_7, dec_8,
       dec_9, dec_10, dec_11, dec_12, dec_13, dec_14, dec_15, dec_16, dec_17,
       dec_18, dec_19, dec_20, dec_21, dec_22, dec_23, dec_24, dec_27, dec_28,
       dec_38, dec_52, dec_129, dec_136, dec_177, dec_231, dec_232, dec_233, dec_234,
       dec_235, dec_236, dec_237, dec_238, dec_239, dec_240, dec_241, dec_65, dec_242,
       dec_243, dec_244, dec_245, dec_246, dec_247, dec_248, dec_253, dec_257, dec_258,
       dec_285, dec_310, dec_311, dec_312, dec_313, dec_314, dec_315, dec_316, dec_317,
       dec_318, dec_319, dec_320, dec_321]
      PrettyPrinterProg.PrettyPrinterProg_env_35
      { startState ffi po with next_type_stamp := 8, next_exn_stamp := 5 } := by
  have h := prefix33 ffi po
  have h := stepDecl dec_232 mlbasicsProg.mlbasicsProg_env h rfl rfl rfl
  have h := stepDecl dec_233 mlbasicsProg.mlbasicsProg_env_0 h rfl rfl rfl
  have h := stepDecl dec_234 mlbasicsProg.mlbasicsProg_env_1 h rfl rfl rfl
  have h := stepDecl dec_235 mlbasicsProg.mlbasicsProg_env_2 h rfl rfl rfl
  have h := stepDecl dec_236 mlbasicsProg.mlbasicsProg_env_3 h rfl rfl rfl
  have h := stepDecl dec_237 mlbasicsProg.mlbasicsProg_env_4 h rfl rfl rfl
  have h := stepDecl dec_238 mlbasicsProg.mlbasicsProg_env_5 h rfl rfl rfl
  have h := stepDecl dec_239 mlbasicsProg.mlbasicsProg_env_6 h rfl rfl rfl
  have h := stepDecl dec_240 mlbasicsProg.mlbasicsProg_env_7 h rfl rfl rfl
  have h := stepDecl dec_241 mlbasicsProg.mlbasicsProg_env_8 h rfl rfl rfl
  have h := stepDecl dec_65 mlbasicsProg.mlbasicsProg_env_9 h rfl rfl rfl
  have h := stepDecl dec_242 mlbasicsProg.mlbasicsProg_env_10 h rfl rfl rfl
  have h := stepDecl dec_243 mlbasicsProg.mlbasicsProg_env_11 h rfl rfl rfl
  have h := stepDecl dec_244 mlbasicsProg.mlbasicsProg_env_12 h rfl rfl rfl
  have h := stepDecl dec_245 mlbasicsProg.mlbasicsProg_env_13 h rfl rfl rfl
  have h := stepDecl dec_246 mlbasicsProg.mlbasicsProg_env_14 h rfl rfl rfl
  have h := stepDecl dec_247 mlbasicsProg.mlbasicsProg_env_15 h rfl rfl rfl
  have h := stepDecl dec_248 mlbasicsProg.mlbasicsProg_env_16 h rfl rfl rfl
  have g1 := enterDecls h
  have g1 := stepDecl dec_243 mlbasicsProg.mlbasicsProg_env_17 g1 rfl rfl rfl
  have g1 := stepDecl dec_249 mlbasicsProg.mlbasicsProg_env_18 g1 rfl rfl rfl
  have g1 := stepDecl dec_250 mlbasicsProg.mlbasicsProg_env_19 g1 rfl rfl rfl
  have g1 := stepDecl dec_251 mlbasicsProg.mlbasicsProg_env_20 g1 rfl rfl rfl
  have g1 := stepDecl dec_252 mlbasicsProg.mlbasicsProg_env_21 g1 rfl rfl rfl
  have h := finishModule mlbasicsProg.mlbasicsProg_env_22 (mlit "Bool") h g1 rfl
  have g1 := enterDecls h
  have g1 := stepDecl dec_254 mlbasicsProg.mlbasicsProg_env_23 g1 rfl rfl rfl
  have g1 := stepDecl dec_255 mlbasicsProg.mlbasicsProg_env_24 g1 rfl rfl rfl
  have g1 := stepDecl dec_256 mlbasicsProg.mlbasicsProg_env_25 g1 rfl rfl rfl
  have h := finishModule mlbasicsProg.mlbasicsProg_env_26 (mlit "Pair") h g1 rfl
  have h := stepDecl dec_258 mlbasicsProg.mlbasicsProg_env_27 h rfl rfl rfl
  have g1 := enterDecls h
  have g1 := stepDecl dec_259 empty_env g1 rfl rfl rfl
  have g1 := stepDecl dec_232 IntProg.IntProg_env g1 rfl rfl rfl
  have g1 := stepDecl dec_233 IntProg.IntProg_env_0 g1 rfl rfl rfl
  have g1 := stepDecl dec_234 IntProg.IntProg_env_1 g1 rfl rfl rfl
  have g1 := stepDecl dec_235 IntProg.IntProg_env_2 g1 rfl rfl rfl
  have g1 := stepDecl dec_236 IntProg.IntProg_env_3 g1 rfl rfl rfl
  have g1 := stepDecl dec_260 IntProg.IntProg_env_4 g1 rfl rfl rfl
  have g1 := stepDecl dec_261 IntProg.IntProg_env_5 g1 rfl rfl rfl
  have g1 := stepDecl dec_237 IntProg.IntProg_env_6 g1 rfl rfl rfl
  have g1 := stepDecl dec_238 IntProg.IntProg_env_7 g1 rfl rfl rfl
  have g1 := stepDecl dec_239 IntProg.IntProg_env_8 g1 rfl rfl rfl
  have g1 := stepDecl dec_240 IntProg.IntProg_env_9 g1 rfl rfl rfl
  have g1 := stepDecl dec_241 IntProg.IntProg_env_10 g1 rfl rfl rfl
  have g1 := stepDecl dec_262 IntProg.IntProg_env_11 g1 rfl rfl rfl
  have g2 := enterDecls g1
  have g2 := stepDecl dec_263 IntProg.IntProg_env_12 g2 rfl rfl rfl
  have g2 := stepDecl dec_264 IntProg.IntProg_env_13 g2 rfl rfl rfl
  have g2 := stepDecl dec_265 IntProg.IntProg_env_14 g2 rfl rfl rfl
  have g3 := enterDecls g2
  have g3 := stepDecl dec_266 IntProg.IntProg_env_15 g3 rfl rfl rfl
  have g3 := stepDecl dec_267 IntProg.IntProg_env_16 g3 rfl rfl rfl
  have g1 := finishLocal IntProg.IntProg_env_17 g1 g2 g3 rfl
  have g2 := enterDecls g1
  have g2 := stepDecl dec_269 IntProg.IntProg_env_18 g2 rfl rfl rfl
  have g2 := stepDecl dec_270 IntProg.IntProg_env_19 g2 rfl rfl rfl
  have g2 := stepDecl dec_271 IntProg.IntProg_env_20 g2 rfl rfl rfl
  have g2 := stepDecl dec_272 IntProg.IntProg_env_21 g2 rfl rfl rfl
  have g2 := stepDecl dec_273 IntProg.IntProg_env_22 g2 rfl rfl rfl
  have g2 := stepDecl dec_274 IntProg.IntProg_env_23 g2 rfl rfl rfl
  have g2 := stepDecl dec_275 IntProg.IntProg_env_24 g2 rfl rfl rfl
  have g2 := stepDecl dec_276 IntProg.IntProg_env_25 g2 rfl rfl rfl
  have g2 := stepDecl dec_277 IntProg.IntProg_env_26 g2 rfl rfl rfl
  have g3 := enterDecls g2
  have g3 := stepDecl dec_278 IntProg.IntProg_env_27 g3 rfl rfl rfl
  have g3 := stepDecl dec_279 IntProg.IntProg_env_28 g3 rfl rfl rfl
  have g4 := enterDecls g3
  have g4 := stepDecl dec_280 IntProg.IntProg_env_29 g4 rfl rfl rfl
  have g5 := enterDecls g4
  have g5 := stepDecl dec_281 IntProg.IntProg_env_30 g5 rfl rfl rfl
  have g5 := stepDecl dec_282 IntProg.IntProg_env_31 g5 rfl rfl rfl
  have g3 := finishLocal IntProg.IntProg_env_32 g3 g4 g5 rfl
  have g1 := finishLocal IntProg.IntProg_env_33 g1 g2 g3 rfl
  have h := finishModule IntProg.IntProg_env_34 (mlit "Int") h g1 rfl
  have g1 := enterDecls h
  have g1 := stepDecl dec_286 PrettyPrinterProg.PrettyPrinterProg_env g1 rfl rfl rfl
  have g1 := stepDecl dec_287 PrettyPrinterProg.PrettyPrinterProg_env_0 g1 rfl rfl rfl
  have g2 := enterDecls g1
  have g2 := stepDecl dec_288 PrettyPrinterProg.PrettyPrinterProg_env_1 g2 rfl rfl rfl
  have g2 := stepDecl dec_289 PrettyPrinterProg.PrettyPrinterProg_env_2 g2 rfl rfl rfl
  have g2 := stepDecl dec_290 PrettyPrinterProg.PrettyPrinterProg_env_3 g2 rfl rfl rfl
  have g2 := stepDecl dec_291 PrettyPrinterProg.PrettyPrinterProg_env_4 g2 rfl rfl rfl
  have g3 := enterDecls g2
  have g3 := stepDecl dec_292 PrettyPrinterProg.PrettyPrinterProg_env_5 g3 rfl rfl rfl
  have g3 := stepDecl dec_293 PrettyPrinterProg.PrettyPrinterProg_env_6 g3 rfl rfl rfl
  have g3 := stepDecl dec_294 PrettyPrinterProg.PrettyPrinterProg_env_7 g3 rfl rfl rfl
  have g3 := stepDecl dec_295 PrettyPrinterProg.PrettyPrinterProg_env_8 g3 rfl rfl rfl
  have g3 := stepDecl dec_296 PrettyPrinterProg.PrettyPrinterProg_env_9 g3 rfl rfl rfl
  have g3 := stepDecl dec_297 PrettyPrinterProg.PrettyPrinterProg_env_10 g3 rfl rfl rfl
  have g3 := stepDecl dec_298 PrettyPrinterProg.PrettyPrinterProg_env_11 g3 rfl rfl rfl
  have g3 := stepDecl dec_298 PrettyPrinterProg.PrettyPrinterProg_env_12 g3 rfl rfl rfl
  have g3 := stepDecl dec_299 PrettyPrinterProg.PrettyPrinterProg_env_13 g3 rfl rfl rfl
  have g3 := stepDecl dec_300 PrettyPrinterProg.PrettyPrinterProg_env_14 g3 rfl rfl rfl
  have g3 := stepDecl dec_301 PrettyPrinterProg.PrettyPrinterProg_env_15 g3 rfl rfl rfl
  have g3 := stepDecl dec_302 PrettyPrinterProg.PrettyPrinterProg_env_16 g3 rfl rfl rfl
  have g3 := stepDecl dec_303 PrettyPrinterProg.PrettyPrinterProg_env_17 g3 rfl rfl rfl
  have g3 := stepDecl dec_304 PrettyPrinterProg.PrettyPrinterProg_env_18 g3 rfl rfl rfl
  have g3 := stepDecl dec_305 PrettyPrinterProg.PrettyPrinterProg_env_19 g3 rfl rfl rfl
  have g3 := stepDecl dec_306 PrettyPrinterProg.PrettyPrinterProg_env_20 g3 rfl rfl rfl
  have g3 := stepDecl dec_307 PrettyPrinterProg.PrettyPrinterProg_env_21 g3 rfl rfl rfl
  have g3 := stepDecl dec_308 PrettyPrinterProg.PrettyPrinterProg_env_22 g3 rfl rfl rfl
  have g1 := finishLocal PrettyPrinterProg.PrettyPrinterProg_env_23 g1 g2 g3 rfl
  have h := finishModule PrettyPrinterProg.PrettyPrinterProg_env_24 (mlit "PrettyPrinter") h g1 rfl
  have h := stepDecl dec_311 PrettyPrinterProg.PrettyPrinterProg_env_25 h rfl rfl rfl
  have h := stepDecl dec_312 PrettyPrinterProg.PrettyPrinterProg_env_26 h rfl rfl rfl
  have h := stepDecl dec_313 PrettyPrinterProg.PrettyPrinterProg_env_27 h rfl rfl rfl
  have h := stepDecl dec_314 PrettyPrinterProg.PrettyPrinterProg_env_28 h rfl rfl rfl
  have h := stepDecl dec_315 PrettyPrinterProg.PrettyPrinterProg_env_29 h rfl rfl rfl
  have h := stepDecl dec_316 PrettyPrinterProg.PrettyPrinterProg_env_30 h rfl rfl rfl
  have h := stepDecl dec_317 PrettyPrinterProg.PrettyPrinterProg_env_31 h rfl rfl rfl
  have h := stepDecl dec_318 PrettyPrinterProg.PrettyPrinterProg_env_32 h rfl rfl rfl
  have h := stepDecl dec_319 PrettyPrinterProg.PrettyPrinterProg_env_33 h rfl rfl rfl
  have h := stepDecl dec_320 PrettyPrinterProg.PrettyPrinterProg_env_34 h rfl rfl rfl
  have h := stepDecl dec_321 PrettyPrinterProg.PrettyPrinterProg_env_35 h rfl rfl rfl
  exact h

end Aux.M7PartB
