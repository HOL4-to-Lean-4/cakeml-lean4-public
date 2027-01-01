import CakeML.Aux.M7PartB.BasisDecls
import CakeML.Aux.PartA.Concat
noncomputable section
namespace Aux.M7PartB
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate evaluateProps ml_prog Aux.Programs
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {φ : Type}

open DoubleProg

theorem floatDecl660 {e : sem_env v} {s : state φ} :
    Decls e s [dec_660] (write (mlit "flt_max") flt_max_v empty_env) s := by
  have eq : flt_max_v = Litv (Float64 (n2w 9218868437227405311)) := by
    unfold flt_max_v flt_max
    apply congrArg Litv
    apply congrArg Float64
    apply BitVec.eq_of_toNat_eq
    simp only [float_to_fp64,_root_.Aux.word_concat_fin,n2w,w2n,BitVec.toNat_ofNat,
      Aux.dimindex_fin 1 (by decide),Aux.dimindex_fin 11 (by decide),
      Aux.dimindex_fin 12 (by decide),Aux.dimindex_fin 52 (by decide),Aux.dimindex_64]
  rw [eq]
  exact (basic dec_660 rfl).valid

theorem floatDecl661 {e : sem_env v} {s : state φ} :
    Decls e s [dec_661] (write (mlit "maxulp") maxulp_v empty_env) s := by
  have eq : maxulp_v = Litv (Float64 (n2w 8980177656976769024)) := by
    unfold maxulp_v maxulp
    apply congrArg Litv
    apply congrArg Float64
    apply BitVec.eq_of_toNat_eq
    simp only [float_to_fp64,_root_.Aux.word_concat_fin,n2w,w2n,BitVec.toNat_ofNat,
      Aux.dimindex_fin 1 (by decide),Aux.dimindex_fin 11 (by decide),
      Aux.dimindex_fin 12 (by decide),Aux.dimindex_fin 52 (by decide),Aux.dimindex_64]
  rw [eq]
  exact (basic dec_661 rfl).valid

theorem floatDecl662 {e : sem_env v} {s : state φ} :
    Decls e s [dec_662] (write (mlit "twicemaxulp") twicemaxulp_v empty_env) s := by
  have eq : twicemaxulp_v = Litv (Float64 (n2w 8984681256604139520)) := by
    unfold twicemaxulp_v twicemaxulp
    apply congrArg Litv
    apply congrArg Float64
    apply BitVec.eq_of_toNat_eq
    simp only [float_to_fp64,_root_.Aux.word_concat_fin,n2w,w2n,BitVec.toNat_ofNat,
      Aux.dimindex_fin 1 (by decide),Aux.dimindex_fin 11 (by decide),
      Aux.dimindex_fin 12 (by decide),Aux.dimindex_fin 52 (by decide),Aux.dimindex_64]
  rw [eq]
  exact (basic dec_662 rfl).valid

theorem floatDecl664 {e : sem_env v} {s : state φ} :
    Decls e s [dec_664] (write (mlit "posinf64") posinf64_v empty_env) s := by
  have eq : posinf64_v = Litv (Float64 (n2w 9218868437227405312)) := by
    unfold posinf64_v posinf64
    apply congrArg Litv
    apply congrArg Float64
    apply BitVec.eq_of_toNat_eq
    simp only [float_to_fp64,_root_.Aux.word_concat_fin,n2w,w2n,BitVec.toNat_ofNat,
      Aux.dimindex_fin 1 (by decide),Aux.dimindex_fin 11 (by decide),
      Aux.dimindex_fin 12 (by decide),Aux.dimindex_fin 52 (by decide),Aux.dimindex_64]
  rw [eq]
  exact (basic dec_664 rfl).valid

theorem floatDecl665 {e : sem_env v} {s : state φ} :
    Decls e s [dec_665] (write (mlit "neginf64") neginf64_v empty_env) s := by
  have eq : neginf64_v = Litv (Float64 (n2w 18442240474082181120)) := by
    unfold neginf64_v neginf64
    apply congrArg Litv
    apply congrArg Float64
    apply BitVec.eq_of_toNat_eq
    simp only [float_to_fp64,_root_.Aux.word_concat_fin,n2w,w2n,BitVec.toNat_ofNat,
      Aux.dimindex_fin 1 (by decide),Aux.dimindex_fin 11 (by decide),
      Aux.dimindex_fin 12 (by decide),Aux.dimindex_fin 52 (by decide),Aux.dimindex_64]
  rw [eq]
  exact (basic dec_665 rfl).valid

theorem floatDecl666 {e : sem_env v} {s : state φ} :
    Decls e s [dec_666] (write (mlit "posmin64") posmin64_v empty_env) s := by
  have eq : posmin64_v = Litv (Float64 (n2w 1)) := by
    unfold posmin64_v posmin64
    apply congrArg Litv
    apply congrArg Float64
    apply BitVec.eq_of_toNat_eq
    simp only [float_to_fp64,_root_.Aux.word_concat_fin,n2w,w2n,BitVec.toNat_ofNat,
      Aux.dimindex_fin 1 (by decide),Aux.dimindex_fin 11 (by decide),
      Aux.dimindex_fin 12 (by decide),Aux.dimindex_fin 52 (by decide),Aux.dimindex_64]
  rw [eq]
  exact (basic dec_666 rfl).valid

theorem floatDecl667 {e : sem_env v} {s : state φ} :
    Decls e s [dec_667] (write (mlit "poszero64") poszero64_v empty_env) s := by
  have eq : poszero64_v = Litv (Float64 (n2w 0)) := by
    unfold poszero64_v poszero64
    apply congrArg Litv
    apply congrArg Float64
    apply BitVec.eq_of_toNat_eq
    simp only [float_to_fp64,_root_.Aux.word_concat_fin,n2w,w2n,BitVec.toNat_ofNat,
      Aux.dimindex_fin 1 (by decide),Aux.dimindex_fin 11 (by decide),
      Aux.dimindex_fin 12 (by decide),Aux.dimindex_fin 52 (by decide),Aux.dimindex_64]
  rw [eq]
  exact (basic dec_667 rfl).valid

theorem prefix91 (ffi : ffi_state φ) (po : Nat → Nat → Prop) :
    Decls init_env (startState ffi po)
      [dec_0, dec_1, dec_2, dec_3, dec_4, dec_5, dec_6, dec_7, dec_8,
       dec_9, dec_10, dec_11, dec_12, dec_13, dec_14, dec_15, dec_16, dec_17,
       dec_18, dec_19, dec_20, dec_21, dec_22, dec_23, dec_24, dec_27, dec_28,
       dec_38, dec_52, dec_129, dec_136, dec_177, dec_231, dec_232, dec_233, dec_234,
       dec_235, dec_236, dec_237, dec_238, dec_239, dec_240, dec_241, dec_65, dec_242,
       dec_243, dec_244, dec_245, dec_246, dec_247, dec_248, dec_253, dec_257, dec_258,
       dec_285, dec_310, dec_311, dec_312, dec_313, dec_314, dec_315, dec_316, dec_317,
       dec_318, dec_319, dec_320, dec_321, dec_322, dec_323, dec_324, dec_325, dec_326,
       dec_327, dec_328, dec_329, dec_355, dec_375, dec_396, dec_397, dec_418, dec_419,
       dec_434, dec_488, dec_489, dec_490, dec_565, dec_588, dec_606, dec_614, dec_670,
       dec_673]
      MarshallingProg.MarshallingProg_env_1
      { startState ffi po with next_type_stamp := 13, next_exn_stamp := 5, refs := [W8array (List.replicate 256 (n2w 0))] } := by
  have h := prefix89 ffi po
  have g1 := enterDecls h
  have g1 := stepDecl dec_615 empty_env g1 rfl rfl rfl
  have g2 := enterDecls g1
  have g2 := extendDecls DoubleProg.DoubleProg_env g2
    (bufferInit 256 (mlit "bytes")) rfl
  have g2 := stepDecl dec_617 DoubleProg.DoubleProg_env_0 g2 rfl rfl rfl
  have g2 := stepDecl dec_618 DoubleProg.DoubleProg_env_1 g2 rfl rfl rfl
  have g2 := stepDecl dec_619 DoubleProg.DoubleProg_env_2 g2 rfl rfl rfl
  have g2 := stepDecl dec_620 DoubleProg.DoubleProg_env_3 g2 rfl rfl rfl
  have g2 := stepDecl dec_621 DoubleProg.DoubleProg_env_4 g2 rfl rfl rfl
  have g2 := stepDecl dec_622 DoubleProg.DoubleProg_env_5 g2 rfl rfl rfl
  have g2 := stepDecl dec_623 DoubleProg.DoubleProg_env_6 g2 rfl rfl rfl
  have g2 := stepDecl dec_624 DoubleProg.DoubleProg_env_7 g2 rfl rfl rfl
  have g2 := stepDecl dec_625 DoubleProg.DoubleProg_env_8 g2 rfl rfl rfl
  have g2 := stepDecl dec_626 DoubleProg.DoubleProg_env_9 g2 rfl rfl rfl
  have g2 := stepDecl dec_627 DoubleProg.DoubleProg_env_10 g2 rfl rfl rfl
  have g2 := stepDecl dec_628 DoubleProg.DoubleProg_env_11 g2 rfl rfl rfl
  have g3 := enterDecls g2
  have g3 := stepDecl dec_629 DoubleProg.DoubleProg_env_12 g3 rfl rfl rfl
  have g3 := stepDecl dec_630 DoubleProg.DoubleProg_env_13 g3 rfl rfl rfl
  have g3 := stepDecl dec_631 DoubleProg.DoubleProg_env_14 g3 rfl rfl rfl
  have g3 := stepDecl dec_632 DoubleProg.DoubleProg_env_15 g3 rfl rfl rfl
  have g3 := stepDecl dec_633 DoubleProg.DoubleProg_env_16 g3 rfl rfl rfl
  have g3 := stepDecl dec_634 DoubleProg.DoubleProg_env_17 g3 rfl rfl rfl
  have g3 := stepDecl dec_635 DoubleProg.DoubleProg_env_18 g3 rfl rfl rfl
  have g3 := stepDecl dec_636 DoubleProg.DoubleProg_env_19 g3 rfl rfl rfl
  have g3 := stepDecl dec_637 DoubleProg.DoubleProg_env_20 g3 rfl rfl rfl
  have g3 := stepDecl dec_638 DoubleProg.DoubleProg_env_21 g3 rfl rfl rfl
  have g3 := stepDecl dec_639 DoubleProg.DoubleProg_env_22 g3 rfl rfl rfl
  have g3 := stepDecl dec_640 DoubleProg.DoubleProg_env_23 g3 rfl rfl rfl
  have g3 := stepDecl dec_641 DoubleProg.DoubleProg_env_24 g3 rfl rfl rfl
  have g3 := stepDecl dec_642 DoubleProg.DoubleProg_env_25 g3 rfl rfl rfl
  have g3 := stepDecl dec_643 DoubleProg.DoubleProg_env_26 g3 rfl rfl rfl
  have g3 := stepDecl dec_644 DoubleProg.DoubleProg_env_27 g3 rfl rfl rfl
  have g3 := stepDecl dec_645 DoubleProg.DoubleProg_env_28 g3 rfl rfl rfl
  have g3 := stepDecl dec_646 DoubleProg.DoubleProg_env_29 g3 rfl rfl rfl
  have g3 := stepDecl dec_647 DoubleProg.DoubleProg_env_30 g3 rfl rfl rfl
  have g3 := stepDecl dec_648 DoubleProg.DoubleProg_env_31 g3 rfl rfl rfl
  have g3 := stepDecl dec_649 DoubleProg.DoubleProg_env_32 g3 rfl rfl rfl
  have g3 := stepDecl dec_650 DoubleProg.DoubleProg_env_33 g3 rfl rfl rfl
  have g3 := stepDecl dec_651 DoubleProg.DoubleProg_env_34 g3 rfl rfl rfl
  have g3 := stepDecl dec_652 DoubleProg.DoubleProg_env_35 g3 rfl rfl rfl
  have g3 := stepDecl dec_653 DoubleProg.DoubleProg_env_36 g3 rfl rfl rfl
  have g3 := stepDecl dec_654 DoubleProg.DoubleProg_env_37 g3 rfl rfl rfl
  have g3 := stepDecl dec_655 DoubleProg.DoubleProg_env_38 g3 rfl rfl rfl
  have g3 := stepDecl dec_656 DoubleProg.DoubleProg_env_39 g3 rfl rfl rfl
  have g3 := stepDecl dec_657 DoubleProg.DoubleProg_env_40 g3 rfl rfl rfl
  have g3 := stepDecl dec_658 DoubleProg.DoubleProg_env_41 g3 rfl rfl rfl
  have g3 := stepDecl dec_659 DoubleProg.DoubleProg_env_42 g3 rfl rfl rfl
  have g3 := extendDecls DoubleProg.DoubleProg_env_43 g3 floatDecl660 rfl
  have g3 := extendDecls DoubleProg.DoubleProg_env_44 g3 floatDecl661 rfl
  have g3 := extendDecls DoubleProg.DoubleProg_env_45 g3 floatDecl662 rfl
  have g3 := stepDecl dec_663 DoubleProg.DoubleProg_env_46 g3 rfl rfl rfl
  have g3 := extendDecls DoubleProg.DoubleProg_env_47 g3 floatDecl664 rfl
  have g3 := extendDecls DoubleProg.DoubleProg_env_48 g3 floatDecl665 rfl
  have g3 := extendDecls DoubleProg.DoubleProg_env_49 g3 floatDecl666 rfl
  have g3 := extendDecls DoubleProg.DoubleProg_env_50 g3 floatDecl667 rfl
  have g3 := stepDecl dec_668 DoubleProg.DoubleProg_env_51 g3 rfl rfl rfl
  have g1 := finishLocal DoubleProg.DoubleProg_env_52 g1 g2 g3 rfl
  have h := finishModule DoubleProg.DoubleProg_env_53 (mlit "Double") h g1 rfl
  have g1 := enterDecls h
  have g1 := stepDecl dec_671 MarshallingProg.MarshallingProg_env g1 rfl rfl rfl
  have g1 := stepDecl dec_672 MarshallingProg.MarshallingProg_env_0 g1 rfl rfl rfl
  have h := finishModule MarshallingProg.MarshallingProg_env_1 (mlit "Marshalling") h g1 rfl
  exact h

theorem prefix92 (ffi : ffi_state φ) (po : Nat → Nat → Prop) :
    Decls init_env (startState ffi po)
      [dec_0, dec_1, dec_2, dec_3, dec_4, dec_5, dec_6, dec_7, dec_8,
       dec_9, dec_10, dec_11, dec_12, dec_13, dec_14, dec_15, dec_16, dec_17,
       dec_18, dec_19, dec_20, dec_21, dec_22, dec_23, dec_24, dec_27, dec_28,
       dec_38, dec_52, dec_129, dec_136, dec_177, dec_231, dec_232, dec_233, dec_234,
       dec_235, dec_236, dec_237, dec_238, dec_239, dec_240, dec_241, dec_65, dec_242,
       dec_243, dec_244, dec_245, dec_246, dec_247, dec_248, dec_253, dec_257, dec_258,
       dec_285, dec_310, dec_311, dec_312, dec_313, dec_314, dec_315, dec_316, dec_317,
       dec_318, dec_319, dec_320, dec_321, dec_322, dec_323, dec_324, dec_325, dec_326,
       dec_327, dec_328, dec_329, dec_355, dec_375, dec_396, dec_397, dec_418, dec_419,
       dec_434, dec_488, dec_489, dec_490, dec_565, dec_588, dec_606, dec_614, dec_670,
       dec_673, dec_754]
      TextIOProg.TextIOProg_env_76
      { startState ffi po with next_type_stamp := 16, next_exn_stamp := 9, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))] } := by
  have h := prefix91 ffi po
  have g1 := enterDecls h
  have g2 := enterDecls g1
  have g2 := stepDecl dec_674 TextIOProg.TextIOProg_env g2 rfl rfl rfl
  have g2 := stepDecl dec_675 TextIOProg.TextIOProg_env_0 g2 rfl rfl rfl
  have g2 := stepDecl dec_676 TextIOProg.TextIOProg_env_1 g2 rfl rfl rfl
  have g2 := stepDecl dec_677 TextIOProg.TextIOProg_env_2 g2 rfl rfl rfl
  have g2 := stepDecl dec_678 TextIOProg.TextIOProg_env_3 g2 rfl rfl rfl
  have g3 := enterDecls g2
  have g3 := stepDecl dec_679 empty_env g3 rfl rfl rfl
  have g3 := stepDecl dec_680 empty_env g3 rfl rfl rfl
  have g3 := stepDecl dec_681 empty_env g3 rfl rfl rfl
  have g3 := stepDecl dec_682 TextIOProg.TextIOProg_env_4 g3 rfl rfl rfl
  have g3 := stepDecl dec_683 TextIOProg.TextIOProg_env_5 g3 rfl rfl rfl
  have g3 := stepDecl dec_684 TextIOProg.TextIOProg_env_6 g3 rfl rfl rfl
  have g3 := stepDecl dec_685 TextIOProg.TextIOProg_env_7 g3 rfl rfl rfl
  have g4 := enterDecls g3
  have g4 := extendDecls TextIOProg.TextIOProg_env_8 g4
    (bufferInit 2052 (mlit "iobuff")) rfl
  have g5 := enterDecls g4
  have g5 := extendDecls TextIOProg.TextIOProg_env_9 g5
    (stream0 (by rw [← Aux.M6PartD.getEq]; rfl)) rfl
  have g5 := extendDecls TextIOProg.TextIOProg_env_10 g5
    (stream1 (by rw [← Aux.M6PartD.getEq]; rfl)) rfl
  have g6 := enterDecls g5
  have g6 := extendDecls TextIOProg.TextIOProg_env_11 g6
    (stream2 (by rw [← Aux.M6PartD.getEq]; rfl)) rfl
  have g6 := stepDecl dec_690 TextIOProg.TextIOProg_env_12 g6 rfl rfl rfl
  have g6 := stepDecl dec_691 TextIOProg.TextIOProg_env_13 g6 rfl rfl rfl
  have g6 := stepDecl dec_692 TextIOProg.TextIOProg_env_14 g6 rfl rfl rfl
  have g6 := stepDecl dec_693 TextIOProg.TextIOProg_env_15 g6 rfl rfl rfl
  have g6 := stepDecl dec_694 TextIOProg.TextIOProg_env_16 g6 rfl rfl rfl
  have g7 := enterDecls g6
  have g7 := stepDecl dec_695 TextIOProg.TextIOProg_env_17 g7 rfl rfl rfl
  have g7 := stepDecl dec_696 TextIOProg.TextIOProg_env_18 g7 rfl rfl rfl
  have g7 := stepDecl dec_697 TextIOProg.TextIOProg_env_19 g7 rfl rfl rfl
  have g7 := stepDecl dec_698 TextIOProg.TextIOProg_env_20 g7 rfl rfl rfl
  have g7 := stepDecl dec_699 TextIOProg.TextIOProg_env_21 g7 rfl rfl rfl
  have g7 := stepDecl dec_700 TextIOProg.TextIOProg_env_22 g7 rfl rfl rfl
  have g7 := stepDecl dec_701 TextIOProg.TextIOProg_env_23 g7 rfl rfl rfl
  have g7 := stepDecl dec_702 TextIOProg.TextIOProg_env_24 g7 rfl rfl rfl
  have g8 := enterDecls g7
  have g8 := stepDecl dec_703 TextIOProg.TextIOProg_env_25 g8 rfl rfl rfl
  have g8 := stepDecl dec_704 TextIOProg.TextIOProg_env_26 g8 rfl rfl rfl
  have g8 := stepDecl dec_705 TextIOProg.TextIOProg_env_27 g8 rfl rfl rfl
  have g9 := enterDecls g8
  have g9 := stepDecl dec_706 TextIOProg.TextIOProg_env_28 g9 rfl rfl rfl
  have g9 := stepDecl dec_707 TextIOProg.TextIOProg_env_29 g9 rfl rfl rfl
  have g9 := stepDecl dec_708 TextIOProg.TextIOProg_env_30 g9 rfl rfl rfl
  have g9 := stepDecl dec_709 TextIOProg.TextIOProg_env_31 g9 rfl rfl rfl
  have g9 := stepDecl dec_710 TextIOProg.TextIOProg_env_32 g9 rfl rfl rfl
  have g10 := enterDecls g9
  have g10 := stepDecl dec_711 TextIOProg.TextIOProg_env_33 g10 rfl rfl rfl
  have g11 := enterDecls g10
  have g11 := stepDecl dec_712 TextIOProg.TextIOProg_env_34 g11 rfl rfl rfl
  have g12 := enterDecls g11
  have g12 := stepDecl dec_713 TextIOProg.TextIOProg_env_35 g12 rfl rfl rfl
  have g12 := stepDecl dec_714 TextIOProg.TextIOProg_env_36 g12 rfl rfl rfl
  have g12 := stepDecl dec_715 TextIOProg.TextIOProg_env_37 g12 rfl rfl rfl
  have g12 := stepDecl dec_716 TextIOProg.TextIOProg_env_38 g12 rfl rfl rfl
  have g13 := enterDecls g12
  have g13 := stepDecl dec_717 TextIOProg.TextIOProg_env_39 g13 rfl rfl rfl
  have g13 := stepDecl dec_718 TextIOProg.TextIOProg_env_40 g13 rfl rfl rfl
  have g14 := enterDecls g13
  have g14 := stepDecl dec_719 TextIOProg.TextIOProg_env_41 g14 rfl rfl rfl
  have g14 := stepDecl dec_720 TextIOProg.TextIOProg_env_42 g14 rfl rfl rfl
  have g14 := stepDecl dec_721 TextIOProg.TextIOProg_env_43 g14 rfl rfl rfl
  have g14 := stepDecl dec_722 TextIOProg.TextIOProg_env_44 g14 rfl rfl rfl
  have g15 := enterDecls g14
  have g15 := stepDecl dec_723 TextIOProg.TextIOProg_env_45 g15 rfl rfl rfl
  have g15 := stepDecl dec_724 TextIOProg.TextIOProg_env_46 g15 rfl rfl rfl
  have g15 := stepDecl dec_725 TextIOProg.TextIOProg_env_47 g15 rfl rfl rfl
  have g16 := enterDecls g15
  have g16 := stepDecl dec_726 TextIOProg.TextIOProg_env_48 g16 rfl rfl rfl
  have g16 := stepDecl dec_727 TextIOProg.TextIOProg_env_49 g16 rfl rfl rfl
  have g16 := stepDecl dec_728 TextIOProg.TextIOProg_env_50 g16 rfl rfl rfl
  have g16 := stepDecl dec_729 TextIOProg.TextIOProg_env_51 g16 rfl rfl rfl
  have g16 := stepDecl dec_730 TextIOProg.TextIOProg_env_52 g16 rfl rfl rfl
  have g16 := stepDecl dec_731 TextIOProg.TextIOProg_env_53 g16 rfl rfl rfl
  have g16 := stepDecl dec_732 TextIOProg.TextIOProg_env_54 g16 rfl rfl rfl
  have g16 := stepDecl dec_733 TextIOProg.TextIOProg_env_55 g16 rfl rfl rfl
  have g16 := stepDecl dec_734 TextIOProg.TextIOProg_env_56 g16 rfl rfl rfl
  have g17 := enterDecls g16
  have g17 := stepDecl dec_735 TextIOProg.TextIOProg_env_57 g17 rfl rfl rfl
  have g17 := stepDecl dec_736 TextIOProg.TextIOProg_env_58 g17 rfl rfl rfl
  have g17 := stepDecl dec_737 TextIOProg.TextIOProg_env_59 g17 rfl rfl rfl
  have g17 := stepDecl dec_738 TextIOProg.TextIOProg_env_60 g17 rfl rfl rfl
  have g17 := stepDecl dec_739 TextIOProg.TextIOProg_env_61 g17 rfl rfl rfl
  have g17 := stepDecl dec_740 TextIOProg.TextIOProg_env_62 g17 rfl rfl rfl
  have g17 := stepDecl dec_741 TextIOProg.TextIOProg_env_63 g17 rfl rfl rfl
  have g17 := stepDecl dec_742 TextIOProg.TextIOProg_env_64 g17 rfl rfl rfl
  have g17 := stepDecl dec_743 TextIOProg.TextIOProg_env_65 g17 rfl rfl rfl
  have g17 := stepDecl dec_744 TextIOProg.TextIOProg_env_66 g17 rfl rfl rfl
  have g17 := stepDecl dec_745 TextIOProg.TextIOProg_env_67 g17 rfl rfl rfl
  have g15 := finishLocal TextIOProg.TextIOProg_env_68 g15 g16 g17 rfl
  have g13 := finishLocal TextIOProg.TextIOProg_env_69 g13 g14 g15 rfl
  have g11 := finishLocal TextIOProg.TextIOProg_env_70 g11 g12 g13 rfl
  have g9 := finishLocal TextIOProg.TextIOProg_env_71 g9 g10 g11 rfl
  have g7 := finishLocal TextIOProg.TextIOProg_env_72 g7 g8 g9 rfl
  have g5 := finishLocal TextIOProg.TextIOProg_env_73 g5 g6 g7 rfl
  have g3 := finishLocal TextIOProg.TextIOProg_env_74 g3 g4 g5 rfl
  have g1 := finishLocal TextIOProg.TextIOProg_env_75 g1 g2 g3 rfl
  have h := finishModule TextIOProg.TextIOProg_env_76 (mlit "TextIO") h g1 rfl
  exact h

theorem prefix93 (ffi : ffi_state φ) (po : Nat → Nat → Prop) :
    Decls init_env (startState ffi po)
      [dec_0, dec_1, dec_2, dec_3, dec_4, dec_5, dec_6, dec_7, dec_8,
       dec_9, dec_10, dec_11, dec_12, dec_13, dec_14, dec_15, dec_16, dec_17,
       dec_18, dec_19, dec_20, dec_21, dec_22, dec_23, dec_24, dec_27, dec_28,
       dec_38, dec_52, dec_129, dec_136, dec_177, dec_231, dec_232, dec_233, dec_234,
       dec_235, dec_236, dec_237, dec_238, dec_239, dec_240, dec_241, dec_65, dec_242,
       dec_243, dec_244, dec_245, dec_246, dec_247, dec_248, dec_253, dec_257, dec_258,
       dec_285, dec_310, dec_311, dec_312, dec_313, dec_314, dec_315, dec_316, dec_317,
       dec_318, dec_319, dec_320, dec_321, dec_322, dec_323, dec_324, dec_325, dec_326,
       dec_327, dec_328, dec_329, dec_355, dec_375, dec_396, dec_397, dec_418, dec_419,
       dec_434, dec_488, dec_489, dec_490, dec_565, dec_588, dec_606, dec_614, dec_670,
       dec_673, dec_754, dec_793]
      SexpProg.SexpProg_env_37
      { startState ffi po with next_type_stamp := 20, next_exn_stamp := 9, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))] } := by
  have h := prefix92 ffi po
  have g1 := enterDecls h
  have g1 := stepDecl dec_755 SexpProg.SexpProg_env g1 rfl rfl rfl
  have g1 := stepDecl dec_756 SexpProg.SexpProg_env_0 g1 rfl rfl rfl
  have g1 := stepDecl dec_757 SexpProg.SexpProg_env_1 g1 rfl rfl rfl
  have g1 := stepDecl dec_758 SexpProg.SexpProg_env_2 g1 rfl rfl rfl
  have g2 := enterDecls g1
  have g2 := stepDecl dec_759 SexpProg.SexpProg_env_3 g2 rfl rfl rfl
  have g2 := stepDecl dec_760 SexpProg.SexpProg_env_4 g2 rfl rfl rfl
  have g2 := stepDecl dec_761 SexpProg.SexpProg_env_5 g2 rfl rfl rfl
  have g2 := stepDecl dec_762 SexpProg.SexpProg_env_6 g2 rfl rfl rfl
  have g2 := stepDecl dec_763 SexpProg.SexpProg_env_7 g2 rfl rfl rfl
  have g2 := stepDecl dec_764 SexpProg.SexpProg_env_8 g2 rfl rfl rfl
  have g2 := stepDecl dec_765 SexpProg.SexpProg_env_9 g2 rfl rfl rfl
  have g2 := stepDecl dec_766 SexpProg.SexpProg_env_10 g2 rfl rfl rfl
  have g2 := stepDecl dec_767 SexpProg.SexpProg_env_11 g2 rfl rfl rfl
  have g2 := stepDecl dec_768 SexpProg.SexpProg_env_12 g2 rfl rfl rfl
  have g2 := stepDecl dec_769 SexpProg.SexpProg_env_13 g2 rfl rfl rfl
  have g2 := stepDecl dec_770 SexpProg.SexpProg_env_14 g2 rfl rfl rfl
  have g3 := enterDecls g2
  have g3 := stepDecl dec_771 SexpProg.SexpProg_env_15 g3 rfl rfl rfl
  have g3 := stepDecl dec_772 SexpProg.SexpProg_env_16 g3 rfl rfl rfl
  have g3 := stepDecl dec_773 SexpProg.SexpProg_env_17 g3 rfl rfl rfl
  have g4 := enterDecls g3
  have g4 := stepDecl dec_774 SexpProg.SexpProg_env_18 g4 rfl rfl rfl
  have g4 := stepDecl dec_775 SexpProg.SexpProg_env_19 g4 rfl rfl rfl
  have g4 := stepDecl dec_776 SexpProg.SexpProg_env_20 g4 rfl rfl rfl
  have g4 := stepDecl dec_777 SexpProg.SexpProg_env_21 g4 rfl rfl rfl
  have g4 := stepDecl dec_778 SexpProg.SexpProg_env_22 g4 rfl rfl rfl
  have g4 := stepDecl dec_779 SexpProg.SexpProg_env_23 g4 rfl rfl rfl
  have g4 := stepDecl dec_780 SexpProg.SexpProg_env_24 g4 rfl rfl rfl
  have g4 := stepDecl dec_781 SexpProg.SexpProg_env_25 g4 rfl rfl rfl
  have g4 := stepDecl dec_782 SexpProg.SexpProg_env_26 g4 rfl rfl rfl
  have g4 := stepDecl dec_783 SexpProg.SexpProg_env_27 g4 rfl rfl rfl
  have g4 := stepDecl dec_784 SexpProg.SexpProg_env_28 g4 rfl rfl rfl
  have g4 := stepDecl dec_785 SexpProg.SexpProg_env_29 g4 rfl rfl rfl
  have g4 := stepDecl dec_786 SexpProg.SexpProg_env_30 g4 rfl rfl rfl
  have g4 := stepDecl dec_787 SexpProg.SexpProg_env_31 g4 rfl rfl rfl
  have g5 := enterDecls g4
  have g5 := stepDecl dec_788 SexpProg.SexpProg_env_32 g5 rfl rfl rfl
  have g5 := stepDecl dec_789 SexpProg.SexpProg_env_33 g5 rfl rfl rfl
  have g5 := stepDecl dec_790 SexpProg.SexpProg_env_34 g5 rfl rfl rfl
  have g3 := finishLocal SexpProg.SexpProg_env_35 g3 g4 g5 rfl
  have g1 := finishLocal SexpProg.SexpProg_env_36 g1 g2 g3 rfl
  have h := finishModule SexpProg.SexpProg_env_37 (mlit "Sexp") h g1 rfl
  exact h

theorem prefix94 (ffi : ffi_state φ) (po : Nat → Nat → Prop) :
    Decls init_env (startState ffi po)
      [dec_0, dec_1, dec_2, dec_3, dec_4, dec_5, dec_6, dec_7, dec_8,
       dec_9, dec_10, dec_11, dec_12, dec_13, dec_14, dec_15, dec_16, dec_17,
       dec_18, dec_19, dec_20, dec_21, dec_22, dec_23, dec_24, dec_27, dec_28,
       dec_38, dec_52, dec_129, dec_136, dec_177, dec_231, dec_232, dec_233, dec_234,
       dec_235, dec_236, dec_237, dec_238, dec_239, dec_240, dec_241, dec_65, dec_242,
       dec_243, dec_244, dec_245, dec_246, dec_247, dec_248, dec_253, dec_257, dec_258,
       dec_285, dec_310, dec_311, dec_312, dec_313, dec_314, dec_315, dec_316, dec_317,
       dec_318, dec_319, dec_320, dec_321, dec_322, dec_323, dec_324, dec_325, dec_326,
       dec_327, dec_328, dec_329, dec_355, dec_375, dec_396, dec_397, dec_418, dec_419,
       dec_434, dec_488, dec_489, dec_490, dec_565, dec_588, dec_606, dec_614, dec_670,
       dec_673, dec_754, dec_793, dec_838]
      SocketIOProg.SocketIOProg_env_43
      { startState ffi po with next_type_stamp := 21, next_exn_stamp := 11, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))] } := by
  have h := prefix93 ffi po
  have g1 := enterDecls h
  have g2 := enterDecls g1
  have g2 := stepDecl dec_794 SocketIOProg.SocketIOProg_env g2 rfl rfl rfl
  have g2 := stepDecl dec_795 SocketIOProg.SocketIOProg_env_0 g2 rfl rfl rfl
  have g2 := stepDecl dec_796 SocketIOProg.SocketIOProg_env_1 g2 rfl rfl rfl
  have g2 := stepDecl dec_797 SocketIOProg.SocketIOProg_env_2 g2 rfl rfl rfl
  have g2 := stepDecl dec_798 SocketIOProg.SocketIOProg_env_3 g2 rfl rfl rfl
  have g2 := stepDecl dec_799 SocketIOProg.SocketIOProg_env_4 g2 rfl rfl rfl
  have g2 := stepDecl dec_800 SocketIOProg.SocketIOProg_env_5 g2 rfl rfl rfl
  have g2 := stepDecl dec_801 SocketIOProg.SocketIOProg_env_6 g2 rfl rfl rfl
  have g2 := stepDecl dec_802 SocketIOProg.SocketIOProg_env_7 g2 rfl rfl rfl
  have g2 := stepDecl dec_803 SocketIOProg.SocketIOProg_env_8 g2 rfl rfl rfl
  have g2 := stepDecl dec_804 SocketIOProg.SocketIOProg_env_9 g2 rfl rfl rfl
  have g3 := enterDecls g2
  have g3 := stepDecl dec_805 empty_env g3 rfl rfl rfl
  have g3 := stepDecl dec_806 SocketIOProg.SocketIOProg_env_10 g3 rfl rfl rfl
  have g3 := stepDecl dec_685 SocketIOProg.SocketIOProg_env_11 g3 rfl rfl rfl
  have g4 := enterDecls g3
  have g4 := stepDecl dec_807 SocketIOProg.SocketIOProg_env_12 g4 rfl rfl rfl
  have g4 := stepDecl dec_808 SocketIOProg.SocketIOProg_env_13 g4 rfl rfl rfl
  have g4 := stepDecl dec_809 SocketIOProg.SocketIOProg_env_14 g4 rfl rfl rfl
  have g4 := stepDecl dec_810 SocketIOProg.SocketIOProg_env_15 g4 rfl rfl rfl
  have g4 := stepDecl dec_811 SocketIOProg.SocketIOProg_env_16 g4 rfl rfl rfl
  have g4 := stepDecl dec_812 SocketIOProg.SocketIOProg_env_17 g4 rfl rfl rfl
  have g4 := stepDecl dec_813 SocketIOProg.SocketIOProg_env_18 g4 rfl rfl rfl
  have g5 := enterDecls g4
  have g5 := stepDecl dec_814 SocketIOProg.SocketIOProg_env_19 g5 rfl rfl rfl
  have g5 := stepDecl dec_815 SocketIOProg.SocketIOProg_env_20 g5 rfl rfl rfl
  have g5 := stepDecl dec_816 SocketIOProg.SocketIOProg_env_21 g5 rfl rfl rfl
  have g5 := stepDecl dec_817 SocketIOProg.SocketIOProg_env_22 g5 rfl rfl rfl
  have g5 := stepDecl dec_818 SocketIOProg.SocketIOProg_env_23 g5 rfl rfl rfl
  have g5 := stepDecl dec_819 SocketIOProg.SocketIOProg_env_24 g5 rfl rfl rfl
  have g5 := stepDecl dec_820 SocketIOProg.SocketIOProg_env_25 g5 rfl rfl rfl
  have g5 := stepDecl dec_821 SocketIOProg.SocketIOProg_env_26 g5 rfl rfl rfl
  have g5 := stepDecl dec_822 SocketIOProg.SocketIOProg_env_27 g5 rfl rfl rfl
  have g5 := stepDecl dec_823 SocketIOProg.SocketIOProg_env_28 g5 rfl rfl rfl
  have g5 := stepDecl dec_824 SocketIOProg.SocketIOProg_env_29 g5 rfl rfl rfl
  have g5 := stepDecl dec_825 SocketIOProg.SocketIOProg_env_30 g5 rfl rfl rfl
  have g5 := stepDecl dec_826 SocketIOProg.SocketIOProg_env_31 g5 rfl rfl rfl
  have g5 := stepDecl dec_827 SocketIOProg.SocketIOProg_env_32 g5 rfl rfl rfl
  have g5 := stepDecl dec_828 SocketIOProg.SocketIOProg_env_33 g5 rfl rfl rfl
  have g5 := stepDecl dec_829 SocketIOProg.SocketIOProg_env_34 g5 rfl rfl rfl
  have g5 := stepDecl dec_830 SocketIOProg.SocketIOProg_env_35 g5 rfl rfl rfl
  have g5 := stepDecl dec_831 SocketIOProg.SocketIOProg_env_36 g5 rfl rfl rfl
  have g5 := stepDecl dec_832 SocketIOProg.SocketIOProg_env_37 g5 rfl rfl rfl
  have g5 := stepDecl dec_833 SocketIOProg.SocketIOProg_env_38 g5 rfl rfl rfl
  have g5 := stepDecl dec_834 SocketIOProg.SocketIOProg_env_39 g5 rfl rfl rfl
  have g5 := stepDecl dec_835 SocketIOProg.SocketIOProg_env_40 g5 rfl rfl rfl
  have g3 := finishLocal SocketIOProg.SocketIOProg_env_41 g3 g4 g5 rfl
  have g1 := finishLocal SocketIOProg.SocketIOProg_env_42 g1 g2 g3 rfl
  have h := finishModule SocketIOProg.SocketIOProg_env_43 (mlit "SocketIO") h g1 rfl
  exact h

end Aux.M7PartB
