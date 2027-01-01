import CakeML.Compiler.Bootstrap.Translation.Decls.Lib
import CakeML.Compiler.Bootstrap.Translation.Decls.Values
import CakeML.Compiler.Repl.ReplInitEnvProg
import CakeML.Compiler.Bootstrap.Translation.CompilerPrograms
import CakeML.Compiler.Bootstrap.Translation.CompilerCommonProgLast
import CakeML.Compiler.Bootstrap.Translation.CompilerMainProgDefs
import CakeML.Compiler.Bootstrap.Translation.Generated.Ag32Prog
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog1
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog2
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog3
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog4
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog5
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog6
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog7
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog8
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm8Prog1
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm8Prog2
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm8Prog3
import CakeML.Compiler.Bootstrap.Translation.Generated.BasisDefProg
import CakeML.Compiler.Bootstrap.Translation.Generated.CompilerCommonProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.CompilerCommonProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.DecProg
import CakeML.Compiler.Bootstrap.Translation.Generated.DecodeProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.DecodeProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.DecodeProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.ExplorerProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.ExplorerProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.FromBviProg
import CakeML.Compiler.Bootstrap.Translation.Generated.FromBvlProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.FromBvlProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.FromBvlProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.FromCakeProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.FromCakeProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.FromCakeProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.FromCakeProg4
import CakeML.Compiler.Bootstrap.Translation.Generated.FromCakeProg5
import CakeML.Compiler.Bootstrap.Translation.Generated.FromClosProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.FromClosProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.FromClosProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg10
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg4
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg5
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg6
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg7
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg8
import CakeML.Compiler.Bootstrap.Translation.Generated.FromFlatProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.FromFlatProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.FromLabProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.FromLabProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.FromStackProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.FromStackProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.FromStackProg4
import CakeML.Compiler.Bootstrap.Translation.Generated.FromStackProg5
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg10
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg11
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg4
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg5
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg6
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg8
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg9
import CakeML.Compiler.Bootstrap.Translation.Generated.HolBaseProg
import CakeML.Compiler.Bootstrap.Translation.Generated.InferProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.InferProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.InferProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.InferProg4
import CakeML.Compiler.Bootstrap.Translation.Generated.InferProg7
import CakeML.Compiler.Bootstrap.Translation.Generated.InferProg9
import CakeML.Compiler.Bootstrap.Translation.Generated.LexerProg
import CakeML.Compiler.Bootstrap.Translation.Generated.MipsProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.MipsProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.MipsProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.MipsProg4
import CakeML.Compiler.Bootstrap.Translation.Generated.MipsProg5
import CakeML.Compiler.Bootstrap.Translation.Generated.MipsProg6
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg15
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg16
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg17
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg18
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg20
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg4
import CakeML.Compiler.Bootstrap.Translation.Generated.PrintingProg
import CakeML.Compiler.Bootstrap.Translation.Generated.RegAllocProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.RegAllocProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.RiscvProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.RiscvProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.RiscvProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.RiscvProg4
import CakeML.Compiler.Bootstrap.Translation.Generated.X64Prog1
import CakeML.Compiler.Bootstrap.Translation.Generated.X64Prog2

open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog evaluate
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem M22D.chunk1 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 51) (he : s.next_exn_stamp = 14)
    (h : Decls init_env s0 p hol_baseProg.hol_baseProg_env_47 s) :
    Decls init_env s0 (p ++ [Aux.M22Programs.dec_1654, Aux.M22Programs.dec_1655, Aux.M22Programs.dec_1656, Aux.M22Programs.dec_1658, Aux.M22Programs.dec_1660, Aux.M22Programs.dec_1661, Aux.M22Programs.dec_1662, Aux.M22Programs.dec_1663, Aux.M22Programs.dec_1664, Aux.M22Programs.dec_1665, Aux.M22Programs.dec_1666, Aux.M22Programs.dec_1667, Aux.M22Programs.dec_1668, Aux.M22Programs.dec_1669, Aux.M22Programs.dec_1671, Aux.M22Programs.dec_1672, Aux.M22Programs.dec_1674, Aux.M22Programs.dec_1675, Aux.M22Programs.dec_1676, Aux.M22Programs.dec_1677, Aux.M22Programs.dec_1679, Aux.M22Programs.dec_1680, Aux.M22Programs.dec_1681, Aux.M22Programs.dec_1682, Aux.M22Programs.dec_1683, Aux.M22Programs.dec_1684, Aux.M22Programs.dec_1685, Aux.M22Programs.dec_1686, Aux.M22Programs.dec_1687, Aux.M22Programs.dec_1688, Aux.M22Programs.dec_1689, Aux.M22Programs.dec_1690, Aux.M22Programs.dec_1691, Aux.M22Programs.dec_1692, Aux.M22Programs.dec_1694, Aux.M22Programs.dec_1696, Aux.M22Programs.dec_1697, Aux.M22Programs.dec_1698, Aux.M22Programs.dec_1699, Aux.M22Programs.dec_1700, Aux.M22Programs.dec_1701, Aux.M22Programs.dec_1702, Aux.M22Programs.dec_1703, Aux.M22Programs.dec_1704, Aux.M22Programs.dec_1705, Aux.M22Programs.dec_1706, Aux.M22Programs.dec_1707, Aux.M22Programs.dec_1712, Aux.M22Programs.dec_1713, Aux.M22Programs.dec_1714]) ag32Prog.ag32Prog_env_7
      {s with next_type_stamp := 59, next_exn_stamp := 14} := by
  have h : Decls init_env s0 p hol_baseProg.hol_baseProg_env_47 {s with next_type_stamp := 51, next_exn_stamp := 14} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := hol_baseProg.sorting_partition_v) (d := Aux.M22Programs.dec_1654) (E' := hol_baseProg.hol_baseProg_env_48) h (by unf_dec; rfl) (by unfold hol_baseProg.sorting_partition_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_48; rfl)
  have h := M22D.stepFunW (x := hol_baseProg.int_bitwise_int_not_v) (d := Aux.M22Programs.dec_1655) (E' := hol_baseProg.hol_baseProg_env_49) h (by unf_dec; rfl) (by unfold hol_baseProg.int_bitwise_int_not_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_49; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_1656) (E' := hol_baseProg.hol_baseProg_env_50) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold hol_baseProg.hol_baseProg_env_50; unfold hol_baseProg.int_bitwise_bits_of_num_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := hol_baseProg.int_bitwise_bits_of_int_v) (d := Aux.M22Programs.dec_1658) (E' := hol_baseProg.hol_baseProg_env_51) h (by unf_dec; rfl) (by unfold hol_baseProg.int_bitwise_bits_of_int_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_51; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_1660) (E' := hol_baseProg.hol_baseProg_env_52) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold hol_baseProg.hol_baseProg_env_52; unfold hol_baseProg.int_bitwise_num_of_bits_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := hol_baseProg.int_bitwise_int_of_bits_v) (d := Aux.M22Programs.dec_1661) (E' := hol_baseProg.hol_baseProg_env_53) h (by unf_dec; rfl) (by unfold hol_baseProg.int_bitwise_int_of_bits_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_53; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_1662) (E' := hol_baseProg.hol_baseProg_env_54) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold hol_baseProg.hol_baseProg_env_54; unfold hol_baseProg.int_bitwise_bits_bitwise_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := hol_baseProg.int_bitwise_int_bitwise_v) (d := Aux.M22Programs.dec_1663) (E' := hol_baseProg.hol_baseProg_env_55) h (by unf_dec; rfl) (by unfold hol_baseProg.int_bitwise_int_bitwise_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_55; rfl)
  have h := M22D.stepFunW (x := hol_baseProg.int_bitwise_int_and_v) (d := Aux.M22Programs.dec_1664) (E' := hol_baseProg.hol_baseProg_env_56) h (by unf_dec; rfl) (by unfold hol_baseProg.int_bitwise_int_and_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_56; rfl)
  have h := M22D.stepFunW (x := hol_baseProg.int_bitwise_int_or_v) (d := Aux.M22Programs.dec_1665) (E' := hol_baseProg.hol_baseProg_env_57) h (by unf_dec; rfl) (by unfold hol_baseProg.int_bitwise_int_or_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_57; rfl)
  have h := M22D.stepFunW (x := hol_baseProg.int_bitwise_int_xor_v) (d := Aux.M22Programs.dec_1666) (E' := hol_baseProg.hol_baseProg_env_58) h (by unf_dec; rfl) (by unfold hol_baseProg.int_bitwise_int_xor_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_58; rfl)
  have h := M22D.stepFunW (x := hol_baseProg.integer_word_w2i_v) (d := Aux.M22Programs.dec_1667) (E' := hol_baseProg.hol_baseProg_env_59) h (by unf_dec; rfl) (by unfold hol_baseProg.integer_word_w2i_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_59; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_1668) (E' := hol_baseProg.hol_baseProg_env_60) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold hol_baseProg.hol_baseProg_env_60; unfold hol_baseProg.multiword_n2mw_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := hol_baseProg.multiword_i2mw_v) (d := Aux.M22Programs.dec_1669) (E' := hol_baseProg.hol_baseProg_env_61) h (by unf_dec; rfl) (by unfold hol_baseProg.multiword_i2mw_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_61; rfl)
  have h := M22D.stepFunW (x := hol_baseProg.byte_byte_index_v) (d := Aux.M22Programs.dec_1671) (E' := hol_baseProg.hol_baseProg_env_62) h (by unf_dec; rfl) (by unfold hol_baseProg.byte_byte_index_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_62; rfl)
  have h := M22D.stepFunW (x := hol_baseProg.byte_set_byte_v) (d := Aux.M22Programs.dec_1672) (E' := hol_baseProg.hol_baseProg_env_63) h (by unf_dec; rfl) (by unfold hol_baseProg.byte_set_byte_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_63; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_1674) (E' := hol_baseProg.hol_baseProg_env_64) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold hol_baseProg.hol_baseProg_env_64; unfold hol_baseProg.byte_bytes_to_word_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := hol_baseProg.integer_word_w2i_1_v) (d := Aux.M22Programs.dec_1675) (E' := hol_baseProg.hol_baseProg_env_65) h (by unf_dec; rfl) (by unfold hol_baseProg.integer_word_w2i_1_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_65; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_1676) (E' := hol_baseProg.hol_baseProg_env_66) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold hol_baseProg.hol_baseProg_env_66; unfold hol_baseProg.multiword_n2mw_1_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := hol_baseProg.multiword_i2mw_1_v) (d := Aux.M22Programs.dec_1677) (E' := hol_baseProg.hol_baseProg_env_67) h (by unf_dec; rfl) (by unfold hol_baseProg.multiword_i2mw_1_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_67; rfl)
  have h := M22D.stepFunW (x := hol_baseProg.byte_byte_index_1_v) (d := Aux.M22Programs.dec_1679) (E' := hol_baseProg.hol_baseProg_env_68) h (by unf_dec; rfl) (by unfold hol_baseProg.byte_byte_index_1_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_68; rfl)
  have h := M22D.stepFunW (x := hol_baseProg.byte_set_byte_1_v) (d := Aux.M22Programs.dec_1680) (E' := hol_baseProg.hol_baseProg_env_69) h (by unf_dec; rfl) (by unfold hol_baseProg.byte_set_byte_1_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_69; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_1681) (E' := hol_baseProg.hol_baseProg_env_70) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold hol_baseProg.hol_baseProg_env_70; unfold hol_baseProg.byte_bytes_to_word_1_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepType (k := 51) (d := Aux.M22Programs.dec_1682) (E' := hol_baseProg.hol_baseProg_env_71) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := hol_baseProg.location_locnle_v) (d := Aux.M22Programs.dec_1683) (E' := hol_baseProg.hol_baseProg_env_72) h (by unf_dec; rfl) (by unfold hol_baseProg.location_locnle_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_72; rfl)
  have h := M22D.stepType (k := 52) (d := Aux.M22Programs.dec_1684) (E' := hol_baseProg.hol_baseProg_env_73) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepType (k := 53) (d := Aux.M22Programs.dec_1685) (E' := hol_baseProg.hol_baseProg_env_74) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := hol_baseProg.grammar_ptree_head_v) (d := Aux.M22Programs.dec_1686) (E' := hol_baseProg.hol_baseProg_env_75) h (by unf_dec; rfl) (by unfold hol_baseProg.grammar_ptree_head_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_75; rfl)
  have h := M22D.stepType (k := 54) (d := Aux.M22Programs.dec_1687) (E' := hol_baseProg.hol_baseProg_env_76) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := hol_baseProg.errorlogmonad_return_v) (d := Aux.M22Programs.dec_1688) (E' := hol_baseProg.hol_baseProg_env_77) h (by unf_dec; rfl) (by unfold hol_baseProg.errorlogmonad_return_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_77; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_1689) (E' := hol_baseProg.hol_baseProg_env_78) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold hol_baseProg.hol_baseProg_env_78; unfold hol_baseProg.list_append_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := hol_baseProg.errorlogmonad_bind_v) (d := Aux.M22Programs.dec_1690) (E' := hol_baseProg.hol_baseProg_env_79) h (by unf_dec; rfl) (by unfold hol_baseProg.errorlogmonad_bind_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_79; rfl)
  have h := M22D.stepFunW (x := hol_baseProg.errorlogmonad_log_v) (d := Aux.M22Programs.dec_1691) (E' := hol_baseProg.hol_baseProg_env_80) h (by unf_dec; rfl) (by unfold hol_baseProg.errorlogmonad_log_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_80; rfl)
  have h := M22D.stepFunW (x := hol_baseProg.errorlogmonad_error_v) (d := Aux.M22Programs.dec_1692) (E' := hol_baseProg.hol_baseProg_env_81) h (by unf_dec; rfl) (by unfold hol_baseProg.errorlogmonad_error_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_81; rfl)
  have h := M22D.stepFunW (x := hol_baseProg.zero_extend_v) (d := Aux.M22Programs.dec_1694) (E' := hol_baseProg.hol_baseProg_env_82) h (by unf_dec; rfl) (by unfold hol_baseProg.zero_extend_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_82; rfl)
  have h := M22D.stepFunW (x := hol_baseProg.fixwidth_v) (d := Aux.M22Programs.dec_1696) (E' := hol_baseProg.hol_baseProg_env_83) h (by unf_dec; rfl) (by unfold hol_baseProg.fixwidth_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_83; rfl)
  have h := M22D.stepFunW (x := hol_baseProg.shiftr_v) (d := Aux.M22Programs.dec_1697) (E' := hol_baseProg.hol_baseProg_env_84) h (by unf_dec; rfl) (by unfold hol_baseProg.shiftr_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_84; rfl)
  have h := M22D.stepFunW (x := hol_baseProg.field_v) (d := Aux.M22Programs.dec_1698) (E' := hol_baseProg.hol_baseProg_env_85) h (by unf_dec; rfl) (by unfold hol_baseProg.field_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_85; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_1699) (E' := hol_baseProg.hol_baseProg_env_86) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold hol_baseProg.hol_baseProg_env_86; unfold hol_baseProg.l2n_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_1700) (E' := hol_baseProg.hol_baseProg_env_87) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold hol_baseProg.hol_baseProg_env_87; unfold hol_baseProg.bitify_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := hol_baseProg.v2n_v) (d := Aux.M22Programs.dec_1701) (E' := hol_baseProg.hol_baseProg_env_88) h (by unf_dec; rfl) (by unfold hol_baseProg.v2n_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_88; rfl)
  have h := M22D.stepType (k := 55) (d := Aux.M22Programs.dec_1702) (E' := ag32Prog.ag32Prog_env) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := ag32Prog.ri2bits_v) (d := Aux.M22Programs.dec_1703) (E' := ag32Prog.ag32Prog_env_0) h (by unf_dec; rfl) (by unfold ag32Prog.ri2bits_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_0; rfl)
  have h := M22D.stepType (k := 56) (d := Aux.M22Programs.dec_1704) (E' := ag32Prog.ag32Prog_env_1) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := ag32Prog.funct2num_v) (d := Aux.M22Programs.dec_1705) (E' := ag32Prog.ag32Prog_env_2) h (by unf_dec; rfl) (by unfold ag32Prog.funct2num_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_2; rfl)
  have h := M22D.stepType (k := 57) (d := Aux.M22Programs.dec_1706) (E' := ag32Prog.ag32Prog_env_3) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := ag32Prog.shiftt2num_v) (d := Aux.M22Programs.dec_1707) (E' := ag32Prog.ag32Prog_env_4) h (by unf_dec; rfl) (by unfold ag32Prog.shiftt2num_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_4; rfl)
  have h := M22D.stepFunW (x := ag32Prog.enc_v) (d := Aux.M22Programs.dec_1712) (E' := ag32Prog.ag32Prog_env_5) h (by unf_dec; rfl) (by unfold ag32Prog.enc_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_5; rfl)
  have h := M22D.stepFunW (x := ag32Prog.encshift_v) (d := Aux.M22Programs.dec_1713) (E' := ag32Prog.ag32Prog_env_6) h (by unf_dec; rfl) (by unfold ag32Prog.encshift_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_6; rfl)
  have h := M22D.stepType (k := 58) (d := Aux.M22Programs.dec_1714) (E' := ag32Prog.ag32Prog_env_7) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

