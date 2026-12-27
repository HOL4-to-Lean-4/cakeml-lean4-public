import CakeML.Aux.M16PartX.Expressions

noncomputable section
open Classical HOL semanticPrimitives ml_translator std_prelude hol_baseProg
open AstProg explorerProg from_labProg
namespace Aux.M16PartX
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

theorem CLOS_KNOWN_VAL_APPROX_v_aux_1_eq (l : List clos_known.val_approx) :
    CLOS_KNOWN_VAL_APPROX_v_aux_1 l = LIST_v CLOS_KNOWN_VAL_APPROX_v l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [CLOS_KNOWN_VAL_APPROX_v_aux_1, LIST_v, ih]
    rfl

theorem validProduct {α β : Type} {f : α → v} {r : α → v → Prop}
    {g : β → v} {s : β → v → Prop} (p : α × β) (ha : Valid f r p.1) (hb : Valid g s p.2) :
    Valid (PAIR_v f g) (PAIR_TYPE r s) p :=
  validPair ha hb

theorem namespaceChildren {α β γ : Type} (m : α → v) (n : β → v) (w : γ → v)
    (l : List (α × «namespace».namespace α β γ)) :
    NAMESPACE_NAMESPACE_v_aux_1 m n w l =
      LIST_v (PAIR_v m (NAMESPACE_NAMESPACE_v m n w)) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨_, _⟩ := a
    rw [NAMESPACE_NAMESPACE_v_aux_1, LIST_v, ih]
    rfl

theorem validNamespace {α β γ : Type} {m : α → v} {n : β → v} {w : γ → v}
    {M : α → v → Prop} {N : β → v → Prop} {W : γ → v → Prop}
    (x : «namespace».namespace α β γ)
    (hm : ∀ a, Valid m M a) (hn : ∀ b, Valid n N b) (hw : ∀ c, Valid w W c) :
    Valid (NAMESPACE_NAMESPACE_v m n w) (NAMESPACE_NAMESPACE_TYPE M N W) x := by
  induction x using (_root_.measure (sizeOf : «namespace».namespace α β γ → Nat)).wf.induction with
  | h x ih =>
    obtain ⟨l, sub⟩ := x
    have hl := validList l (fun p _ => validProduct p (hn p.1) (hw p.2))
    have hs : Valid (LIST_v (PAIR_v m (NAMESPACE_NAMESPACE_v m n w)))
        (LIST_TYPE (PAIR_TYPE M (NAMESPACE_NAMESPACE_TYPE M N W))) sub := by
      apply validList
      rintro ⟨key, child⟩ h
      have lt := List.sizeOf_lt_of_mem h
      simp at lt
      exact validPair (hm key) (ih child (by simp_wf; omega))
    refine ⟨fun u => ?_, ?_, fun y => ?_⟩
    · simp [NAMESPACE_NAMESPACE_TYPE, NAMESPACE_NAMESPACE_v, namespaceChildren, hl.graph, hs.graph]
    · simp [NAMESPACE_NAMESPACE_v, namespaceChildren, cleanConv, hl.clean, hs.clean]
    · cases y
      simp only [NAMESPACE_NAMESPACE_v, namespaceChildren]
      apply tagged
      intro _
      simp [types_match_list, hl.inj, hs.inj, hl.matching, hs.matching]

theorem valid_BVL_TO_BVI_CONFIG_v (x : bvl_to_bvi.config) : Valid BVL_TO_BVI_CONFIG_v BVL_TO_BVI_CONFIG_TYPE x := by
  cases x with
  | mk n n0 b b0 b1 n1 n2 n3 s s0 =>
    have h0 := validNum n
    have h1 := validNum n0
    have h2 := validBool b
    have h3 := validNum n1
    have h4 := validNum n2
    have h5 := validNum n3
    have h6 := validBool b0
    have h7 := validBool b1
    have h8 := validTree s (fun z0 => validProduct z0 (validNum z0.1) (valid_BVL_EXP_v z0.2))
    have h9 := validTree s0 (fun z0 => validProduct z0 (validNum z0.1) (valid_BVI_EXP_v z0.2))
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [BVL_TO_BVI_CONFIG_TYPE, BVL_TO_BVI_CONFIG_v, h0.graph, h1.graph, h2.graph, h3.graph, h4.graph, h5.graph, h6.graph, h7.graph, h8.graph, h9.graph, ← and_assoc]
    · simp [BVL_TO_BVI_CONFIG_v, cleanConv, h0.clean, h1.clean, h2.clean, h3.clean, h4.clean, h5.clean, h6.clean, h7.clean, h8.clean, h9.clean]
    · cases y <;> simp only [BVL_TO_BVI_CONFIG_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching, h2.inj, h2.matching, h3.inj, h3.matching, h4.inj, h4.matching, h5.inj, h5.matching, h6.inj, h6.matching, h7.inj, h7.matching, h8.inj, h8.matching, h9.inj, h9.matching]
      intros
      repeat' (first | assumption | apply And.intro)

theorem valid_CLOS_KNOWN_VAL_APPROX_v (x : clos_known.val_approx) : Valid CLOS_KNOWN_VAL_APPROX_v CLOS_KNOWN_VAL_APPROX_TYPE x := by
  induction x using (_root_.measure (sizeOf : clos_known.val_approx → Nat)).wf.induction with
  | h x ih =>
    cases x with
    | ClosNoInline n n0 =>
      have h0 := validNum n
      have h1 := validNum n0
      refine ⟨fun w => ?_, ?_, fun y => ?_⟩
      · simp [CLOS_KNOWN_VAL_APPROX_TYPE, CLOS_KNOWN_VAL_APPROX_v, h0.graph, h1.graph]
      · simp [CLOS_KNOWN_VAL_APPROX_v, cleanConv, h0.clean, h1.clean]
      · cases y <;> simp only [CLOS_KNOWN_VAL_APPROX_v] <;> apply tagged <;> intro ht <;> try contradiction
        simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching]
    | Clos n n0 e n1 =>
      have h0 := validNum n
      have h1 := validNum n0
      have h2 := valid_CLOSLANG_EXP_v e
      have h3 := validNum n1
      refine ⟨fun w => ?_, ?_, fun y => ?_⟩
      · simp [CLOS_KNOWN_VAL_APPROX_TYPE, CLOS_KNOWN_VAL_APPROX_v, h0.graph, h1.graph, h2.graph, h3.graph, ← and_assoc]
      · simp [CLOS_KNOWN_VAL_APPROX_v, cleanConv, h0.clean, h1.clean, h2.clean, h3.clean]
      · cases y <;> simp only [CLOS_KNOWN_VAL_APPROX_v] <;> apply tagged <;> intro ht <;> try contradiction
        simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching, h2.inj, h2.matching, h3.inj, h3.matching]
    | Tuple n l =>
      have h0 := validNum n
      have h1 := validList (f := CLOS_KNOWN_VAL_APPROX_v) (r := CLOS_KNOWN_VAL_APPROX_TYPE) l (fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; simp_wf; omega))
      refine ⟨fun w => ?_, ?_, fun y => ?_⟩
      · simp [CLOS_KNOWN_VAL_APPROX_TYPE, CLOS_KNOWN_VAL_APPROX_v, CLOS_KNOWN_VAL_APPROX_v_aux_1_eq, h0.graph, h1.graph]
      · simp [CLOS_KNOWN_VAL_APPROX_v, CLOS_KNOWN_VAL_APPROX_v_aux_1_eq, cleanConv, h0.clean, h1.clean]
      · cases y <;> simp only [CLOS_KNOWN_VAL_APPROX_v, CLOS_KNOWN_VAL_APPROX_v_aux_1_eq] <;> apply tagged <;> intro ht <;> try contradiction
        simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching]
    | Int i =>
      have h0 := validInt i
      refine ⟨fun w => ?_, ?_, fun y => ?_⟩
      · simp [CLOS_KNOWN_VAL_APPROX_TYPE, CLOS_KNOWN_VAL_APPROX_v, h0.graph]
      · simp [CLOS_KNOWN_VAL_APPROX_v, cleanConv, h0.clean]
      · cases y <;> simp only [CLOS_KNOWN_VAL_APPROX_v] <;> apply tagged <;> intro ht <;> try contradiction
        simp [types_match_list, h0.inj, h0.matching]
    | _ =>
      refine ⟨fun w => ?_, ?_, fun y => ?_⟩
      · simp [CLOS_KNOWN_VAL_APPROX_TYPE, CLOS_KNOWN_VAL_APPROX_v]
      · simp [CLOS_KNOWN_VAL_APPROX_v, cleanConv]
      · cases y <;> simp [CLOS_KNOWN_VAL_APPROX_v, types_match, ctor_same_type, same_type, types_match_list]

theorem valid_CLOS_KNOWN_CONFIG_v (x : clos_known.config) : Valid CLOS_KNOWN_CONFIG_v CLOS_KNOWN_CONFIG_TYPE x := by
  cases x with
  | mk n n0 n1 s =>
    have h0 := validNum n
    have h1 := validNum n0
    have h2 := validNum n1
    have h3 := validTree s (fun z0 => valid_CLOS_KNOWN_VAL_APPROX_v z0)
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [CLOS_KNOWN_CONFIG_TYPE, CLOS_KNOWN_CONFIG_v, h0.graph, h1.graph, h2.graph, h3.graph, ← and_assoc]
    · simp [CLOS_KNOWN_CONFIG_v, cleanConv, h0.clean, h1.clean, h2.clean, h3.clean]
    · cases y <;> simp only [CLOS_KNOWN_CONFIG_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching, h2.inj, h2.matching, h3.inj, h3.matching]

theorem valid_CLOS_TO_BVL_CONFIG_v (x : clos_to_bvl.config) : Valid CLOS_TO_BVL_CONFIG_v CLOS_TO_BVL_CONFIG_TYPE x := by
  cases x with
  | mk n n0 b o b0 p n1 =>
    have h0 := validNum n
    have h1 := validNum n0
    have h2 := validBool b
    have h3 := validOption o (fun z0 _ => valid_CLOS_KNOWN_CONFIG_v z0)
    have h4 := validBool b0
    have h5 := validProduct p (validTree p.1 (fun z1 => validUnit z1)) (validList p.2 (fun z1 _ => validProduct z1 (validNum z1.1) (validProduct z1.2 (validNum z1.2.1) (valid_CLOSLANG_EXP_v z1.2.2))))
    have h6 := validNum n1
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [CLOS_TO_BVL_CONFIG_TYPE, CLOS_TO_BVL_CONFIG_v, h0.graph, h1.graph, h2.graph, h3.graph, h4.graph, h5.graph, h6.graph, ← and_assoc]
    · simp [CLOS_TO_BVL_CONFIG_v, cleanConv, h0.clean, h1.clean, h2.clean, h3.clean, h4.clean, h5.clean, h6.clean]
    · cases y <;> simp only [CLOS_TO_BVL_CONFIG_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching, h2.inj, h2.matching, h3.inj, h3.matching, h4.inj, h4.matching, h5.inj, h5.matching, h6.inj, h6.matching]

theorem valid_ASM_ARCH_WIDTH_v (x : asm.arch_width) : Valid ASM_ARCH_WIDTH_v ASM_ARCH_WIDTH_TYPE x := by
  cases x with
  | _ =>
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [ASM_ARCH_WIDTH_TYPE, ASM_ARCH_WIDTH_v]
    · simp [ASM_ARCH_WIDTH_v, cleanConv]
    · cases y <;> simp [ASM_ARCH_WIDTH_v, types_match, ctor_same_type, same_type, types_match_list]

theorem valid_DATA_TO_WORD_GC_KIND_v (x : data_to_word.gc_kind) : Valid DATA_TO_WORD_GC_KIND_v DATA_TO_WORD_GC_KIND_TYPE x := by
  cases x with
  | Generational l =>
    have h0 := validList l (fun z0 _ => validNum z0)
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [DATA_TO_WORD_GC_KIND_TYPE, DATA_TO_WORD_GC_KIND_v, h0.graph]
    · simp [DATA_TO_WORD_GC_KIND_v, cleanConv, h0.clean]
    · cases y <;> simp only [DATA_TO_WORD_GC_KIND_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching]
  | _ =>
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [DATA_TO_WORD_GC_KIND_TYPE, DATA_TO_WORD_GC_KIND_v]
    · simp [DATA_TO_WORD_GC_KIND_v, cleanConv]
    · cases y <;> simp [DATA_TO_WORD_GC_KIND_v, types_match, ctor_same_type, same_type, types_match_list]

theorem valid_DATA_TO_WORD_CONFIG_v (x : data_to_word.config) : Valid DATA_TO_WORD_CONFIG_v DATA_TO_WORD_CONFIG_TYPE x := by
  cases x with
  | mk n n0 n1 n2 a b b0 b1 b2 b3 b4 b5 b6 g =>
    have h0 := validNum n
    have h1 := validNum n0
    have h2 := validNum n1
    have h3 := validNum n2
    have h4 := valid_ASM_ARCH_WIDTH_v a
    have h5 := validBool b
    have h6 := validBool b0
    have h7 := validBool b1
    have h8 := validBool b2
    have h9 := validBool b3
    have h10 := validBool b4
    have h11 := validBool b5
    have h12 := validBool b6
    have h13 := valid_DATA_TO_WORD_GC_KIND_v g
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [DATA_TO_WORD_CONFIG_TYPE, DATA_TO_WORD_CONFIG_v, h0.graph, h1.graph, h2.graph, h3.graph, h4.graph, h5.graph, h6.graph, h7.graph, h8.graph, h9.graph, h10.graph, h11.graph, h12.graph, h13.graph, ← and_assoc]
    · simp [DATA_TO_WORD_CONFIG_v, cleanConv, h0.clean, h1.clean, h2.clean, h3.clean, h4.clean, h5.clean, h6.clean, h7.clean, h8.clean, h9.clean, h10.clean, h11.clean, h12.clean, h13.clean]
    · cases y <;> simp only [DATA_TO_WORD_CONFIG_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching, h2.inj, h2.matching, h3.inj, h3.matching, h4.inj, h4.matching, h5.inj, h5.matching, h6.inj, h6.matching, h7.inj, h7.matching, h8.inj, h8.matching, h9.inj, h9.matching, h10.inj, h10.matching, h11.inj, h11.matching, h12.inj, h12.matching, h13.inj, h13.matching]

theorem valid_FFI_SHMEM_OP_v (x : ffi.shmem_op) : Valid FFI_SHMEM_OP_v FFI_SHMEM_OP_TYPE x := by
  cases x with
  | _ =>
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [FFI_SHMEM_OP_TYPE, FFI_SHMEM_OP_v]
    · simp [FFI_SHMEM_OP_v, cleanConv]
    · cases y <;> simp [FFI_SHMEM_OP_v, types_match, ctor_same_type, same_type, types_match_list]

theorem valid_FFI_FFINAME_v (x : ffi.ffiname) : Valid FFI_FFINAME_v FFI_FFINAME_TYPE x := by
  cases x with
  | ExtCall m =>
    have h0 := validString m
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [FFI_FFINAME_TYPE, FFI_FFINAME_v, h0.graph]
    · simp [FFI_FFINAME_v, cleanConv, h0.clean]
    · cases y <;> simp only [FFI_FFINAME_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching]
  | SharedMem s =>
    have h0 := valid_FFI_SHMEM_OP_v s
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [FFI_FFINAME_TYPE, FFI_FFINAME_v, h0.graph]
    · simp [FFI_FFINAME_v, cleanConv, h0.clean]
    · cases y <;> simp only [FFI_FFINAME_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching]

theorem valid_LAB_TO_TARGET_SHMEM_INFO_NUM_v (x : lab_to_target.shmem_info_num) : Valid LAB_TO_TARGET_SHMEM_INFO_NUM_v LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE x := by
  cases x with
  | mk n c n0 i n1 n2 =>
    have h0 := validNum n
    have h1 := validWord8 c
    have h2 := validNum n0
    have h3 := validInt i
    have h4 := validNum n1
    have h5 := validNum n2
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE, LAB_TO_TARGET_SHMEM_INFO_NUM_v, h0.graph, h1.graph, h2.graph, h3.graph, h4.graph, h5.graph, ← and_assoc]
    · simp [LAB_TO_TARGET_SHMEM_INFO_NUM_v, cleanConv, h0.clean, h1.clean, h2.clean, h3.clean, h4.clean, h5.clean]
    · cases y <;> simp only [LAB_TO_TARGET_SHMEM_INFO_NUM_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching, h2.inj, h2.matching, h3.inj, h3.matching, h4.inj, h4.matching, h5.inj, h5.matching]

theorem valid_LAB_TO_TARGET_CONFIG_v (x : lab_to_target.config) : Valid LAB_TO_TARGET_CONFIG_v LAB_TO_TARGET_CONFIG_TYPE x := by
  cases x with
  | mk s l n n0 o l0 n1 =>
    have h0 := validTree s (fun z0 => validTree z0 (fun z1 => validNum z1))
    have h1 := validList l (fun z0 _ => validProduct z0 (validString z0.1) (validProduct z0.2 (validNum z0.2.1) (validNum z0.2.2)))
    have h2 := validNum n
    have h3 := validNum n0
    have h4 := validOption o (fun z0 _ => validList z0 (fun z1 _ => valid_FFI_FFINAME_v z1))
    have h5 := validList l0 (fun z0 _ => valid_LAB_TO_TARGET_SHMEM_INFO_NUM_v z0)
    have h6 := validNum n1
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [LAB_TO_TARGET_CONFIG_TYPE, LAB_TO_TARGET_CONFIG_v, h0.graph, h1.graph, h2.graph, h3.graph, h4.graph, h5.graph, h6.graph, ← and_assoc]
    · simp [LAB_TO_TARGET_CONFIG_v, cleanConv, h0.clean, h1.clean, h2.clean, h3.clean, h4.clean, h5.clean, h6.clean]
    · cases y <;> simp only [LAB_TO_TARGET_CONFIG_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching, h2.inj, h2.matching, h3.inj, h3.matching, h4.inj, h4.matching, h5.inj, h5.matching, h6.inj, h6.matching]

theorem valid_PRESLANG_TAP_CONFIG_v (x : presLang.tap_config) : Valid PRESLANG_TAP_CONFIG_v PRESLANG_TAP_CONFIG_TYPE x := by
  cases x with
  | mk b =>
    have h0 := validBool b
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [PRESLANG_TAP_CONFIG_TYPE, PRESLANG_TAP_CONFIG_v, h0.graph]
    · simp [PRESLANG_TAP_CONFIG_v, cleanConv, h0.clean]
    · cases y <;> simp only [PRESLANG_TAP_CONFIG_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching]

theorem valid_FLAT_PATTERN_CONFIG_v (x : flat_pattern.config) : Valid FLAT_PATTERN_CONFIG_v FLAT_PATTERN_CONFIG_TYPE x := by
  cases x with
  | mk n =>
    have h0 := validNum n
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [FLAT_PATTERN_CONFIG_TYPE, FLAT_PATTERN_CONFIG_v, h0.graph]
    · simp [FLAT_PATTERN_CONFIG_v, cleanConv, h0.clean]
    · cases y <;> simp only [FLAT_PATTERN_CONFIG_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching]

theorem valid_SOURCE_TO_FLAT_GLOB_INFO_v (x : source_to_flat.glob_info) : Valid SOURCE_TO_FLAT_GLOB_INFO_v SOURCE_TO_FLAT_GLOB_INFO_TYPE x := by
  cases x with
  | InfoLit l =>
    have h0 := valid_LIT_v l
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [SOURCE_TO_FLAT_GLOB_INFO_TYPE, SOURCE_TO_FLAT_GLOB_INFO_v, h0.graph]
    · simp [SOURCE_TO_FLAT_GLOB_INFO_v, cleanConv, h0.clean]
    · cases y <;> simp only [SOURCE_TO_FLAT_GLOB_INFO_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching]
  | InfoPrim n o =>
    have h0 := validNum n
    have h1 := valid_OP_v o
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [SOURCE_TO_FLAT_GLOB_INFO_TYPE, SOURCE_TO_FLAT_GLOB_INFO_v, h0.graph, h1.graph]
    · simp [SOURCE_TO_FLAT_GLOB_INFO_v, cleanConv, h0.clean, h1.clean]
    · cases y <;> simp only [SOURCE_TO_FLAT_GLOB_INFO_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching]
  | _ =>
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [SOURCE_TO_FLAT_GLOB_INFO_TYPE, SOURCE_TO_FLAT_GLOB_INFO_v]
    · simp [SOURCE_TO_FLAT_GLOB_INFO_v, cleanConv]
    · cases y <;> simp [SOURCE_TO_FLAT_GLOB_INFO_v, types_match, ctor_same_type, same_type, types_match_list]

theorem valid_SOURCE_TO_FLAT_VAR_NAME_v (x : source_to_flat.var_name) : Valid SOURCE_TO_FLAT_VAR_NAME_v SOURCE_TO_FLAT_VAR_NAME_TYPE x := by
  cases x with
  | Glob t n g =>
    have h0 := valid_BACKEND_COMMON_TRA_v t
    have h1 := validNum n
    have h2 := valid_SOURCE_TO_FLAT_GLOB_INFO_v g
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [SOURCE_TO_FLAT_VAR_NAME_TYPE, SOURCE_TO_FLAT_VAR_NAME_v, h0.graph, h1.graph, h2.graph, ← and_assoc]
    · simp [SOURCE_TO_FLAT_VAR_NAME_v, cleanConv, h0.clean, h1.clean, h2.clean]
    · cases y <;> simp only [SOURCE_TO_FLAT_VAR_NAME_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching, h2.inj, h2.matching]
  | Local t m =>
    have h0 := valid_BACKEND_COMMON_TRA_v t
    have h1 := validString m
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [SOURCE_TO_FLAT_VAR_NAME_TYPE, SOURCE_TO_FLAT_VAR_NAME_v, h0.graph, h1.graph]
    · simp [SOURCE_TO_FLAT_VAR_NAME_v, cleanConv, h0.clean, h1.clean]
    · cases y <;> simp only [SOURCE_TO_FLAT_VAR_NAME_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching]

theorem valid_SOURCE_TO_FLAT_ENVIRONMENT_v (x : source_to_flat.environment) : Valid SOURCE_TO_FLAT_ENVIRONMENT_v SOURCE_TO_FLAT_ENVIRONMENT_TYPE x := by
  cases x with
  | mk n n0 =>
    have h0 := validNamespace n (fun z => validString z) (fun z => validString z) (fun z => validProduct z (validNum z.1) (validOption z.2 (fun z2 _ => validProduct z2 (validNum z2.1) (validList z2.2 (fun z4 _ => validProduct z4 (validNum z4.1) (validNum z4.2))))))
    have h1 := validNamespace n0 (fun z => validString z) (fun z => validString z) (fun z => valid_SOURCE_TO_FLAT_VAR_NAME_v z)
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [SOURCE_TO_FLAT_ENVIRONMENT_TYPE, SOURCE_TO_FLAT_ENVIRONMENT_v, h0.graph, h1.graph]
    · simp [SOURCE_TO_FLAT_ENVIRONMENT_v, cleanConv, h0.clean, h1.clean]
    · cases y <;> simp only [SOURCE_TO_FLAT_ENVIRONMENT_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching]

theorem valid_SOURCE_TO_FLAT_ENVIRONMENT_STORE_v (x : source_to_flat.environment_store) : Valid SOURCE_TO_FLAT_ENVIRONMENT_STORE_v SOURCE_TO_FLAT_ENVIRONMENT_STORE_TYPE x := by
  cases x with
  | mk n s =>
    have h0 := validNum n
    have h1 := validTree s (fun z0 => validTree z0 (fun z1 => valid_SOURCE_TO_FLAT_ENVIRONMENT_v z1))
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [SOURCE_TO_FLAT_ENVIRONMENT_STORE_TYPE, SOURCE_TO_FLAT_ENVIRONMENT_STORE_v, h0.graph, h1.graph]
    · simp [SOURCE_TO_FLAT_ENVIRONMENT_STORE_v, cleanConv, h0.clean, h1.clean]
    · cases y <;> simp only [SOURCE_TO_FLAT_ENVIRONMENT_STORE_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching]

theorem valid_SOURCE_TO_FLAT_NEXT_INDICES_v (x : source_to_flat.next_indices) : Valid SOURCE_TO_FLAT_NEXT_INDICES_v SOURCE_TO_FLAT_NEXT_INDICES_TYPE x := by
  cases x with
  | mk n n0 n1 =>
    have h0 := validNum n
    have h1 := validNum n0
    have h2 := validNum n1
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [SOURCE_TO_FLAT_NEXT_INDICES_TYPE, SOURCE_TO_FLAT_NEXT_INDICES_v, h0.graph, h1.graph, h2.graph, ← and_assoc]
    · simp [SOURCE_TO_FLAT_NEXT_INDICES_v, cleanConv, h0.clean, h1.clean, h2.clean]
    · cases y <;> simp only [SOURCE_TO_FLAT_NEXT_INDICES_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching, h2.inj, h2.matching]

theorem valid_SOURCE_TO_FLAT_CONFIG_v (x : source_to_flat.config) : Valid SOURCE_TO_FLAT_CONFIG_v SOURCE_TO_FLAT_CONFIG_TYPE x := by
  cases x with
  | mk n e c e0 =>
    have h0 := valid_SOURCE_TO_FLAT_NEXT_INDICES_v n
    have h1 := valid_SOURCE_TO_FLAT_ENVIRONMENT_v e
    have h2 := valid_FLAT_PATTERN_CONFIG_v c
    have h3 := valid_SOURCE_TO_FLAT_ENVIRONMENT_STORE_v e0
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [SOURCE_TO_FLAT_CONFIG_TYPE, SOURCE_TO_FLAT_CONFIG_v, h0.graph, h1.graph, h2.graph, h3.graph, ← and_assoc]
    · simp [SOURCE_TO_FLAT_CONFIG_v, cleanConv, h0.clean, h1.clean, h2.clean, h3.clean]
    · cases y <;> simp only [SOURCE_TO_FLAT_CONFIG_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching, h2.inj, h2.matching, h3.inj, h3.matching]

theorem valid_STACK_TO_LAB_CONFIG_v (x : stack_to_lab.config) : Valid STACK_TO_LAB_CONFIG_v STACK_TO_LAB_CONFIG_TYPE x := by
  cases x with
  | mk s b b0 =>
    have h0 := validTree s (fun z0 => validNum z0)
    have h1 := validBool b
    have h2 := validBool b0
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [STACK_TO_LAB_CONFIG_TYPE, STACK_TO_LAB_CONFIG_v, h0.graph, h1.graph, h2.graph, ← and_assoc]
    · simp [STACK_TO_LAB_CONFIG_v, cleanConv, h0.clean, h1.clean, h2.clean]
    · cases y <;> simp only [STACK_TO_LAB_CONFIG_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching, h2.inj, h2.matching]

theorem valid_WORD_TO_STACK_CONFIG_v (x : word_to_stack.config) : Valid WORD_TO_STACK_CONFIG_v WORD_TO_STACK_CONFIG_TYPE x := by
  cases x with
  | mk n s =>
    have h0 := validNum n
    have h1 := validTree s (fun z0 => validNum z0)
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [WORD_TO_STACK_CONFIG_TYPE, WORD_TO_STACK_CONFIG_v, h0.graph, h1.graph]
    · simp [WORD_TO_STACK_CONFIG_v, cleanConv, h0.clean, h1.clean]
    · cases y <;> simp only [WORD_TO_STACK_CONFIG_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching]

theorem valid_WORD_TO_WORD_CONFIG_v (x : word_to_word.config) : Valid WORD_TO_WORD_CONFIG_v WORD_TO_WORD_CONFIG_TYPE x := by
  cases x with
  | mk n l =>
    have h0 := validNum n
    have h1 := validList l (fun z0 _ => validOption z0 (fun z1 _ => validTree z1 (fun z2 => validNum z2)))
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [WORD_TO_WORD_CONFIG_TYPE, WORD_TO_WORD_CONFIG_v, h0.graph, h1.graph]
    · simp [WORD_TO_WORD_CONFIG_v, cleanConv, h0.clean, h1.clean]
    · cases y <;> simp only [WORD_TO_WORD_CONFIG_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching]

theorem valid_BACKEND_CONFIG_v (x : backend.config) : Valid BACKEND_CONFIG_v BACKEND_CONFIG_TYPE x := by
  cases x with
  | mk c c0 c1 c2 c3 c4 c5 c6 l t l0 =>
    have h0 := valid_SOURCE_TO_FLAT_CONFIG_v c
    have h1 := valid_CLOS_TO_BVL_CONFIG_v c0
    have h2 := valid_BVL_TO_BVI_CONFIG_v c1
    have h3 := valid_DATA_TO_WORD_CONFIG_v c2
    have h4 := valid_WORD_TO_WORD_CONFIG_v c3
    have h5 := valid_WORD_TO_STACK_CONFIG_v c4
    have h6 := valid_STACK_TO_LAB_CONFIG_v c5
    have h7 := valid_LAB_TO_TARGET_CONFIG_v c6
    have h8 := validList l (fun z0 _ => validProduct z0 (validString z0.1) (validProduct z0.2 (validNum z0.2.1) (validNum z0.2.2)))
    have h9 := valid_PRESLANG_TAP_CONFIG_v t
    have h10 := validList l0 (fun z0 _ => validString z0)
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [BACKEND_CONFIG_TYPE, BACKEND_CONFIG_v, h0.graph, h1.graph, h2.graph, h3.graph, h4.graph, h5.graph, h6.graph, h7.graph, h8.graph, h9.graph, h10.graph, ← and_assoc]
    · simp [BACKEND_CONFIG_v, cleanConv, h0.clean, h1.clean, h2.clean, h3.clean, h4.clean, h5.clean, h6.clean, h7.clean, h8.clean, h9.clean, h10.clean]
    · cases y <;> simp only [BACKEND_CONFIG_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching, h2.inj, h2.matching, h3.inj, h3.matching, h4.inj, h4.matching, h5.inj, h5.matching, h6.inj, h6.matching, h7.inj, h7.matching, h8.inj, h8.matching, h9.inj, h9.matching, h10.inj, h10.matching]

end Aux.M16PartX
