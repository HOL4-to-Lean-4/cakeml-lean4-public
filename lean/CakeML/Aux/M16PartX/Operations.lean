import CakeML.Aux.M16PartX.Syntax

noncomputable section
open Classical HOL semanticPrimitives ml_translator std_prelude hol_baseProg
open AstProg explorerProg from_labProg
namespace Aux.M16PartX
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

theorem CLOSLANG_CONST_v_aux_1_eq (l : List closLang.const) :
    CLOSLANG_CONST_v_aux_1 l = LIST_v CLOSLANG_CONST_v l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [CLOSLANG_CONST_v_aux_1, LIST_v, ih]
    rfl

theorem valid_CLOSLANG_CONST_PART_v (x : closLang.const_part) : Valid CLOSLANG_CONST_PART_v CLOSLANG_CONST_PART_TYPE x := by
  cases x with
  | Con n l =>
    have h0 := validNum n
    have h1 := validList l (fun z0 _ => validNum z0)
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [CLOSLANG_CONST_PART_TYPE, CLOSLANG_CONST_PART_v, h0.graph, h1.graph]
    · simp [CLOSLANG_CONST_PART_v, cleanConv, h0.clean, h1.clean]
    · cases y <;> simp only [CLOSLANG_CONST_PART_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching]
  | Int i =>
    have h0 := validInt i
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [CLOSLANG_CONST_PART_TYPE, CLOSLANG_CONST_PART_v, h0.graph]
    · simp [CLOSLANG_CONST_PART_v, cleanConv, h0.clean]
    · cases y <;> simp only [CLOSLANG_CONST_PART_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching]
  | Str m =>
    have h0 := validString m
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [CLOSLANG_CONST_PART_TYPE, CLOSLANG_CONST_PART_v, h0.graph]
    · simp [CLOSLANG_CONST_PART_v, cleanConv, h0.clean]
    · cases y <;> simp only [CLOSLANG_CONST_PART_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching]
  | W64 c =>
    have h0 := validWord64 c
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [CLOSLANG_CONST_PART_TYPE, CLOSLANG_CONST_PART_v, h0.graph]
    · simp [CLOSLANG_CONST_PART_v, cleanConv, h0.clean]
    · cases y <;> simp only [CLOSLANG_CONST_PART_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching]

theorem valid_CLOSLANG_CONST_v (x : closLang.const) : Valid CLOSLANG_CONST_v CLOSLANG_CONST_TYPE x := by
  induction x using (_root_.measure (sizeOf : closLang.const → Nat)).wf.induction with
  | h x ih =>
    cases x with
    | ConstCons n l =>
      have h0 := validNum n
      have h1 := validList (f := CLOSLANG_CONST_v) (r := CLOSLANG_CONST_TYPE) l (fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; simp_wf; omega))
      refine ⟨fun w => ?_, ?_, fun y => ?_⟩
      · simp [CLOSLANG_CONST_TYPE, CLOSLANG_CONST_v, CLOSLANG_CONST_v_aux_1_eq, h0.graph, h1.graph]
      · simp [CLOSLANG_CONST_v, CLOSLANG_CONST_v_aux_1_eq, cleanConv, h0.clean, h1.clean]
      · cases y <;> simp only [CLOSLANG_CONST_v, CLOSLANG_CONST_v_aux_1_eq] <;> apply tagged <;> intro ht <;> try contradiction
        simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching]
    | ConstInt i =>
      have h0 := validInt i
      refine ⟨fun w => ?_, ?_, fun y => ?_⟩
      · simp [CLOSLANG_CONST_TYPE, CLOSLANG_CONST_v, h0.graph]
      · simp [CLOSLANG_CONST_v, cleanConv, h0.clean]
      · cases y <;> simp only [CLOSLANG_CONST_v] <;> apply tagged <;> intro ht <;> try contradiction
        simp [types_match_list, h0.inj, h0.matching]
    | ConstStr m =>
      have h0 := validString m
      refine ⟨fun w => ?_, ?_, fun y => ?_⟩
      · simp [CLOSLANG_CONST_TYPE, CLOSLANG_CONST_v, h0.graph]
      · simp [CLOSLANG_CONST_v, cleanConv, h0.clean]
      · cases y <;> simp only [CLOSLANG_CONST_v] <;> apply tagged <;> intro ht <;> try contradiction
        simp [types_match_list, h0.inj, h0.matching]
    | ConstWord64 c =>
      have h0 := validWord64 c
      refine ⟨fun w => ?_, ?_, fun y => ?_⟩
      · simp [CLOSLANG_CONST_TYPE, CLOSLANG_CONST_v, h0.graph]
      · simp [CLOSLANG_CONST_v, cleanConv, h0.clean]
      · cases y <;> simp only [CLOSLANG_CONST_v] <;> apply tagged <;> intro ht <;> try contradiction
        simp [types_match_list, h0.inj, h0.matching]

def fields_CLOSLANG_BLOCK_OP_v : Nat → closLang.block_op → List v → Prop
  | 0, y, ys => ∃ n, y = .Cons n ∧ ys = [NUM_v n]
  | 1, y, ys => ∃ n, y = .ElemAt n ∧ ys = [NUM_v n]
  | 2, y, ys => ∃ n n0, y = .TagLenEq n n0 ∧ ys = [NUM_v n, NUM_v n0]
  | 3, y, ys => ∃ n, y = .LenEq n ∧ ys = [NUM_v n]
  | 4, y, ys => ∃ n, y = .TagEq n ∧ ys = [NUM_v n]
  | 5, y, ys => y = .LengthBlock ∧ ys = []
  | 6, y, ys => ∃ t, y = .BoolTest t ∧ ys = [TEST_v t]
  | 7, y, ys => y = .BoolNot ∧ ys = []
  | 8, y, ys => y = .BoundsCheckBlock ∧ ys = []
  | 9, y, ys => ∃ n, y = .ConsExtend n ∧ ys = [NUM_v n]
  | 10, y, ys => ∃ n, y = .FromList n ∧ ys = [NUM_v n]
  | 11, y, ys => y = .ListAppend ∧ ys = []
  | 12, y, ys => ∃ c, y = .Constant c ∧ ys = [CLOSLANG_CONST_v c]
  | 13, y, ys => y = .Equal ∧ ys = []
  | 14, y, ys => y = .PolyCompare ∧ ys = []
  | 15, y, ys => y = .PtrEqual ∧ ys = []
  | 16, y, ys => ∃ c, y = .EqualConst c ∧ ys = [CLOSLANG_CONST_PART_v c]
  | 17, y, ys => ∃ l, y = .Build l ∧ ys = [LIST_v CLOSLANG_CONST_PART_v l]
  | _, _, _ => False

theorem describes_CLOSLANG_BLOCK_OP_v : Describes CLOSLANG_BLOCK_OP_v 85 fields_CLOSLANG_BLOCK_OP_v := by
  intro y
  cases y <;> rw [CLOSLANG_BLOCK_OP_v] <;> refine ⟨_, _, _, rfl, ?_⟩
  all_goals rw [fields_CLOSLANG_BLOCK_OP_v]
  all_goals first | exact ⟨_,rfl, rfl⟩ | exact ⟨_,_,rfl, rfl⟩ | exact ⟨rfl, rfl⟩

theorem valid_CLOSLANG_BLOCK_OP_v (x : closLang.block_op) : Valid CLOSLANG_BLOCK_OP_v CLOSLANG_BLOCK_OP_TYPE x := by
  cases x with
  | Cons n =>
    have h0 := validNum n
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_BLOCK_OP_TYPE, CLOSLANG_BLOCK_OP_v, h0.graph]
    · simp [CLOSLANG_BLOCK_OP_v, cleanConv, h0.clean]
    · rw [CLOSLANG_BLOCK_OP_v]
      apply compareFields describes_CLOSLANG_BLOCK_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_BLOCK_OP_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | ElemAt n =>
    have h0 := validNum n
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_BLOCK_OP_TYPE, CLOSLANG_BLOCK_OP_v, h0.graph]
    · simp [CLOSLANG_BLOCK_OP_v, cleanConv, h0.clean]
    · rw [CLOSLANG_BLOCK_OP_v]
      apply compareFields describes_CLOSLANG_BLOCK_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_BLOCK_OP_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | TagLenEq n n0 =>
    have h0 := validNum n
    have h1 := validNum n0
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_BLOCK_OP_TYPE, CLOSLANG_BLOCK_OP_v, h0.graph, h1.graph]
    · simp [CLOSLANG_BLOCK_OP_v, cleanConv, h0.clean, h1.clean]
    · rw [CLOSLANG_BLOCK_OP_v]
      apply compareFields describes_CLOSLANG_BLOCK_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_BLOCK_OP_v] at hy
      obtain ⟨_,_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching]
  | LenEq n =>
    have h0 := validNum n
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_BLOCK_OP_TYPE, CLOSLANG_BLOCK_OP_v, h0.graph]
    · simp [CLOSLANG_BLOCK_OP_v, cleanConv, h0.clean]
    · rw [CLOSLANG_BLOCK_OP_v]
      apply compareFields describes_CLOSLANG_BLOCK_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_BLOCK_OP_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | TagEq n =>
    have h0 := validNum n
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_BLOCK_OP_TYPE, CLOSLANG_BLOCK_OP_v, h0.graph]
    · simp [CLOSLANG_BLOCK_OP_v, cleanConv, h0.clean]
    · rw [CLOSLANG_BLOCK_OP_v]
      apply compareFields describes_CLOSLANG_BLOCK_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_BLOCK_OP_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | BoolTest t =>
    have h0 := valid_TEST_v t
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_BLOCK_OP_TYPE, CLOSLANG_BLOCK_OP_v, h0.graph]
    · simp [CLOSLANG_BLOCK_OP_v, cleanConv, h0.clean]
    · rw [CLOSLANG_BLOCK_OP_v]
      apply compareFields describes_CLOSLANG_BLOCK_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_BLOCK_OP_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | ConsExtend n =>
    have h0 := validNum n
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_BLOCK_OP_TYPE, CLOSLANG_BLOCK_OP_v, h0.graph]
    · simp [CLOSLANG_BLOCK_OP_v, cleanConv, h0.clean]
    · rw [CLOSLANG_BLOCK_OP_v]
      apply compareFields describes_CLOSLANG_BLOCK_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_BLOCK_OP_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | FromList n =>
    have h0 := validNum n
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_BLOCK_OP_TYPE, CLOSLANG_BLOCK_OP_v, h0.graph]
    · simp [CLOSLANG_BLOCK_OP_v, cleanConv, h0.clean]
    · rw [CLOSLANG_BLOCK_OP_v]
      apply compareFields describes_CLOSLANG_BLOCK_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_BLOCK_OP_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | Constant c =>
    have h0 := valid_CLOSLANG_CONST_v c
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_BLOCK_OP_TYPE, CLOSLANG_BLOCK_OP_v, h0.graph]
    · simp [CLOSLANG_BLOCK_OP_v, cleanConv, h0.clean]
    · rw [CLOSLANG_BLOCK_OP_v]
      apply compareFields describes_CLOSLANG_BLOCK_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_BLOCK_OP_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | EqualConst c =>
    have h0 := valid_CLOSLANG_CONST_PART_v c
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_BLOCK_OP_TYPE, CLOSLANG_BLOCK_OP_v, h0.graph]
    · simp [CLOSLANG_BLOCK_OP_v, cleanConv, h0.clean]
    · rw [CLOSLANG_BLOCK_OP_v]
      apply compareFields describes_CLOSLANG_BLOCK_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_BLOCK_OP_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | Build l =>
    have h0 := validList l (fun z0 _ => valid_CLOSLANG_CONST_PART_v z0)
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_BLOCK_OP_TYPE, CLOSLANG_BLOCK_OP_v, h0.graph]
    · simp [CLOSLANG_BLOCK_OP_v, cleanConv, h0.clean]
    · rw [CLOSLANG_BLOCK_OP_v]
      apply compareFields describes_CLOSLANG_BLOCK_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_BLOCK_OP_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | _ =>
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_BLOCK_OP_TYPE, CLOSLANG_BLOCK_OP_v]
    · simp [CLOSLANG_BLOCK_OP_v, cleanConv]
    · rw [CLOSLANG_BLOCK_OP_v]
      apply compareFields describes_CLOSLANG_BLOCK_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_BLOCK_OP_v] at hy
      obtain ⟨rfl, rfl⟩ := hy
      simp [types_match_list]

theorem valid_CLOSLANG_GLOB_OP_v (x : closLang.glob_op) : Valid CLOSLANG_GLOB_OP_v CLOSLANG_GLOB_OP_TYPE x := by
  cases x with
  | Global n =>
    have h0 := validNum n
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [CLOSLANG_GLOB_OP_TYPE, CLOSLANG_GLOB_OP_v, h0.graph]
    · simp [CLOSLANG_GLOB_OP_v, cleanConv, h0.clean]
    · cases y <;> simp only [CLOSLANG_GLOB_OP_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching]
  | SetGlobal n =>
    have h0 := validNum n
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [CLOSLANG_GLOB_OP_TYPE, CLOSLANG_GLOB_OP_v, h0.graph]
    · simp [CLOSLANG_GLOB_OP_v, cleanConv, h0.clean]
    · cases y <;> simp only [CLOSLANG_GLOB_OP_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching]
  | _ =>
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [CLOSLANG_GLOB_OP_TYPE, CLOSLANG_GLOB_OP_v]
    · simp [CLOSLANG_GLOB_OP_v, cleanConv]
    · cases y <;> simp [CLOSLANG_GLOB_OP_v, types_match, ctor_same_type, same_type, types_match_list]

def fields_BACKEND_COMMON_SMALLNUM_OP_v : Nat → backend_common.smallnum_op → List v → Prop
  | 0, y, ys => y = .SmallAdd ∧ ys = []
  | 3, y, ys => y = .SmallDiv ∧ ys = []
  | 9, y, ys => y = .SmallEqual ∧ ys = []
  | 7, y, ys => y = .SmallGreater ∧ ys = []
  | 8, y, ys => y = .SmallGreaterEq ∧ ys = []
  | 5, y, ys => y = .SmallLess ∧ ys = []
  | 6, y, ys => y = .SmallLessEq ∧ ys = []
  | 4, y, ys => y = .SmallMod ∧ ys = []
  | 2, y, ys => y = .SmallMult ∧ ys = []
  | 1, y, ys => y = .SmallSub ∧ ys = []
  | _, _, _ => False

theorem describes_BACKEND_COMMON_SMALLNUM_OP_v : Describes BACKEND_COMMON_SMALLNUM_OP_v 92 fields_BACKEND_COMMON_SMALLNUM_OP_v := by
  intro y
  cases y <;> rw [BACKEND_COMMON_SMALLNUM_OP_v] <;> refine ⟨_, _, _, rfl, ?_⟩
  all_goals rw [fields_BACKEND_COMMON_SMALLNUM_OP_v]
  all_goals first | exact ⟨rfl, rfl⟩

theorem valid_BACKEND_COMMON_SMALLNUM_OP_v (x : backend_common.smallnum_op) : Valid BACKEND_COMMON_SMALLNUM_OP_v BACKEND_COMMON_SMALLNUM_OP_TYPE x := by
  cases x with
  | _ =>
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [BACKEND_COMMON_SMALLNUM_OP_TYPE, BACKEND_COMMON_SMALLNUM_OP_v]
    · simp [BACKEND_COMMON_SMALLNUM_OP_v, cleanConv]
    · rw [BACKEND_COMMON_SMALLNUM_OP_v]
      apply compareFields describes_BACKEND_COMMON_SMALLNUM_OP_v
      intro y ys hy
      rw [fields_BACKEND_COMMON_SMALLNUM_OP_v] at hy
      obtain ⟨rfl, rfl⟩ := hy
      simp [types_match_list]

def fields_CLOSLANG_INT_OP_v : Nat → closLang.int_op → List v → Prop
  | 0, y, ys => ∃ i, y = .Const i ∧ ys = [INT_v i]
  | 1, y, ys => y = .Add ∧ ys = []
  | 2, y, ys => y = .Sub ∧ ys = []
  | 3, y, ys => y = .Mult ∧ ys = []
  | 4, y, ys => y = .Div ∧ ys = []
  | 5, y, ys => y = .Mod ∧ ys = []
  | 6, y, ys => y = .Less ∧ ys = []
  | 7, y, ys => y = .LessEq ∧ ys = []
  | 8, y, ys => y = .Greater ∧ ys = []
  | 9, y, ys => y = .GreaterEq ∧ ys = []
  | 10, y, ys => ∃ b, y = .IsSmallnum b ∧ ys = [BOOL_v b]
  | 11, y, ys => ∃ s, y = .Smallnum s ∧ ys = [BACKEND_COMMON_SMALLNUM_OP_v s]
  | _, _, _ => False

theorem describes_CLOSLANG_INT_OP_v : Describes CLOSLANG_INT_OP_v 93 fields_CLOSLANG_INT_OP_v := by
  intro y
  cases y <;> rw [CLOSLANG_INT_OP_v] <;> refine ⟨_, _, _, rfl, ?_⟩
  all_goals rw [fields_CLOSLANG_INT_OP_v]
  all_goals first | exact ⟨_,rfl, rfl⟩ | exact ⟨rfl, rfl⟩

theorem valid_CLOSLANG_INT_OP_v (x : closLang.int_op) : Valid CLOSLANG_INT_OP_v CLOSLANG_INT_OP_TYPE x := by
  cases x with
  | Const i =>
    have h0 := validInt i
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_INT_OP_TYPE, CLOSLANG_INT_OP_v, h0.graph]
    · simp [CLOSLANG_INT_OP_v, cleanConv, h0.clean]
    · rw [CLOSLANG_INT_OP_v]
      apply compareFields describes_CLOSLANG_INT_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_INT_OP_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | IsSmallnum b =>
    have h0 := validBool b
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_INT_OP_TYPE, CLOSLANG_INT_OP_v, h0.graph]
    · simp [CLOSLANG_INT_OP_v, cleanConv, h0.clean]
    · rw [CLOSLANG_INT_OP_v]
      apply compareFields describes_CLOSLANG_INT_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_INT_OP_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | Smallnum s =>
    have h0 := valid_BACKEND_COMMON_SMALLNUM_OP_v s
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_INT_OP_TYPE, CLOSLANG_INT_OP_v, h0.graph]
    · simp [CLOSLANG_INT_OP_v, cleanConv, h0.clean]
    · rw [CLOSLANG_INT_OP_v]
      apply compareFields describes_CLOSLANG_INT_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_INT_OP_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | _ =>
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_INT_OP_TYPE, CLOSLANG_INT_OP_v]
    · simp [CLOSLANG_INT_OP_v, cleanConv]
    · rw [CLOSLANG_INT_OP_v]
      apply compareFields describes_CLOSLANG_INT_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_INT_OP_v] at hy
      obtain ⟨rfl, rfl⟩ := hy
      simp [types_match_list]

def fields_CLOSLANG_MEM_OP_v : Nat → closLang.mem_op → List v → Prop
  | 0, y, ys => y = .Ref ∧ ys = []
  | 1, y, ys => y = .Update ∧ ys = []
  | 2, y, ys => y = .El ∧ ys = []
  | 3, y, ys => y = .Length ∧ ys = []
  | 4, y, ys => y = .LengthByte ∧ ys = []
  | 5, y, ys => ∃ b, y = .RefByte b ∧ ys = [BOOL_v b]
  | 6, y, ys => y = .RefArray ∧ ys = []
  | 7, y, ys => ∃ b, y = .ScanByte b ∧ ys = [BOOL_v b]
  | 8, y, ys => y = .DerefByte ∧ ys = []
  | 9, y, ys => y = .UpdateByte ∧ ys = []
  | 10, y, ys => y = .DerefBit ∧ ys = []
  | 11, y, ys => y = .UpdateBit ∧ ys = []
  | 12, y, ys => y = .ConcatByteVec ∧ ys = []
  | 13, y, ys => ∃ b, y = .CopyWord b ∧ ys = [BOOL_v b]
  | 14, y, ys => ∃ b, y = .CopyByte b ∧ ys = [BOOL_v b]
  | 15, y, ys => y = .FromListByte ∧ ys = []
  | 16, y, ys => y = .ToListByte ∧ ys = []
  | 17, y, ys => y = .LengthByteVec ∧ ys = []
  | 18, y, ys => y = .DerefByteVec ∧ ys = []
  | 19, y, ys => ∃ b o, y = .StringCmp b o ∧ ys = [BOOL_v b, OPB_v o]
  | 20, y, ys => y = .XorByte ∧ ys = []
  | 21, y, ys => y = .BoundsCheckArray ∧ ys = []
  | 22, y, ys => y = .BoundsCheckBit ∧ ys = []
  | 23, y, ys => ∃ b, y = .BoundsCheckByte b ∧ ys = [BOOL_v b]
  | 24, y, ys => ∃ n n0, y = .MutCons n n0 ∧ ys = [NUM_v n, NUM_v n0]
  | 25, y, ys => y = .UpdateCons ∧ ys = []
  | 26, y, ys => y = .FinaliseCons ∧ ys = []
  | 27, y, ys => y = .ConfigGC ∧ ys = []
  | _, _, _ => False

theorem describes_CLOSLANG_MEM_OP_v : Describes CLOSLANG_MEM_OP_v 81 fields_CLOSLANG_MEM_OP_v := by
  intro y
  cases y <;> rw [CLOSLANG_MEM_OP_v] <;> refine ⟨_, _, _, rfl, ?_⟩
  all_goals rw [fields_CLOSLANG_MEM_OP_v]
  all_goals first | exact ⟨rfl, rfl⟩ | exact ⟨_,rfl, rfl⟩ | exact ⟨_,_,rfl, rfl⟩

theorem valid_CLOSLANG_MEM_OP_v (x : closLang.mem_op) : Valid CLOSLANG_MEM_OP_v CLOSLANG_MEM_OP_TYPE x := by
  cases x with
  | RefByte b =>
    have h0 := validBool b
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_MEM_OP_TYPE, CLOSLANG_MEM_OP_v, h0.graph]
    · simp [CLOSLANG_MEM_OP_v, cleanConv, h0.clean]
    · rw [CLOSLANG_MEM_OP_v]
      apply compareFields describes_CLOSLANG_MEM_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_MEM_OP_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | ScanByte b =>
    have h0 := validBool b
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_MEM_OP_TYPE, CLOSLANG_MEM_OP_v, h0.graph]
    · simp [CLOSLANG_MEM_OP_v, cleanConv, h0.clean]
    · rw [CLOSLANG_MEM_OP_v]
      apply compareFields describes_CLOSLANG_MEM_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_MEM_OP_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | CopyWord b =>
    have h0 := validBool b
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_MEM_OP_TYPE, CLOSLANG_MEM_OP_v, h0.graph]
    · simp [CLOSLANG_MEM_OP_v, cleanConv, h0.clean]
    · rw [CLOSLANG_MEM_OP_v]
      apply compareFields describes_CLOSLANG_MEM_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_MEM_OP_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | CopyByte b =>
    have h0 := validBool b
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_MEM_OP_TYPE, CLOSLANG_MEM_OP_v, h0.graph]
    · simp [CLOSLANG_MEM_OP_v, cleanConv, h0.clean]
    · rw [CLOSLANG_MEM_OP_v]
      apply compareFields describes_CLOSLANG_MEM_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_MEM_OP_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | StringCmp b o =>
    have h0 := validBool b
    have h1 := valid_OPB_v o
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_MEM_OP_TYPE, CLOSLANG_MEM_OP_v, h0.graph, h1.graph]
    · simp [CLOSLANG_MEM_OP_v, cleanConv, h0.clean, h1.clean]
    · rw [CLOSLANG_MEM_OP_v]
      apply compareFields describes_CLOSLANG_MEM_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_MEM_OP_v] at hy
      obtain ⟨_,_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching]
  | BoundsCheckByte b =>
    have h0 := validBool b
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_MEM_OP_TYPE, CLOSLANG_MEM_OP_v, h0.graph]
    · simp [CLOSLANG_MEM_OP_v, cleanConv, h0.clean]
    · rw [CLOSLANG_MEM_OP_v]
      apply compareFields describes_CLOSLANG_MEM_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_MEM_OP_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | MutCons n n0 =>
    have h0 := validNum n
    have h1 := validNum n0
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_MEM_OP_TYPE, CLOSLANG_MEM_OP_v, h0.graph, h1.graph]
    · simp [CLOSLANG_MEM_OP_v, cleanConv, h0.clean, h1.clean]
    · rw [CLOSLANG_MEM_OP_v]
      apply compareFields describes_CLOSLANG_MEM_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_MEM_OP_v] at hy
      obtain ⟨_,_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching]
  | _ =>
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_MEM_OP_TYPE, CLOSLANG_MEM_OP_v]
    · simp [CLOSLANG_MEM_OP_v, cleanConv]
    · rw [CLOSLANG_MEM_OP_v]
      apply compareFields describes_CLOSLANG_MEM_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_MEM_OP_v] at hy
      obtain ⟨rfl, rfl⟩ := hy
      simp [types_match_list]

theorem valid_BACKEND_COMMON_OPW_v (x : backend_common.opw) : Valid BACKEND_COMMON_OPW_v BACKEND_COMMON_OPW_TYPE x := by
  cases x with
  | _ =>
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [BACKEND_COMMON_OPW_TYPE, BACKEND_COMMON_OPW_v]
    · simp [BACKEND_COMMON_OPW_v, cleanConv]
    · cases y <;> simp [BACKEND_COMMON_OPW_v, types_match, ctor_same_type, same_type, types_match_list]

theorem valid_FPSEM_FP_BOP_v (x : fpSem.fp_bop) : Valid FPSEM_FP_BOP_v FPSEM_FP_BOP_TYPE x := by
  cases x with
  | _ =>
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [FPSEM_FP_BOP_TYPE, FPSEM_FP_BOP_v]
    · simp [FPSEM_FP_BOP_v, cleanConv]
    · cases y <;> simp [FPSEM_FP_BOP_v, types_match, ctor_same_type, same_type, types_match_list]

theorem valid_FPSEM_FP_CMP_v (x : fpSem.fp_cmp_t) : Valid FPSEM_FP_CMP_v FPSEM_FP_CMP_TYPE x := by
  cases x with
  | _ =>
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [FPSEM_FP_CMP_TYPE, FPSEM_FP_CMP_v]
    · simp [FPSEM_FP_CMP_v, cleanConv]
    · cases y <;> simp [FPSEM_FP_CMP_v, types_match, ctor_same_type, same_type, types_match_list]

theorem valid_FPSEM_FP_TOP_v (x : fpSem.fp_top) : Valid FPSEM_FP_TOP_v FPSEM_FP_TOP_TYPE x := by
  cases x with
  | _ =>
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [FPSEM_FP_TOP_TYPE, FPSEM_FP_TOP_v]
    · simp [FPSEM_FP_TOP_v, cleanConv]
    · cases y <;> simp [FPSEM_FP_TOP_v, types_match, ctor_same_type, same_type, types_match_list]

theorem valid_FPSEM_FP_UOP_v (x : fpSem.fp_uop) : Valid FPSEM_FP_UOP_v FPSEM_FP_UOP_TYPE x := by
  cases x with
  | _ =>
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [FPSEM_FP_UOP_TYPE, FPSEM_FP_UOP_v]
    · simp [FPSEM_FP_UOP_v, cleanConv]
    · cases y <;> simp [FPSEM_FP_UOP_v, types_match, ctor_same_type, same_type, types_match_list]

def fields_CLOSLANG_WORD_OP_v : Nat → closLang.word_op → List v → Prop
  | 0, y, ys => ∃ w o, y = .WordOpw w o ∧ ys = [WORD_SIZE_v w, BACKEND_COMMON_OPW_v o]
  | 1, y, ys => ∃ w s n, y = .WordShift w s n ∧ ys = [WORD_SIZE_v w, SHIFT_v s, NUM_v n]
  | 2, y, ys => ∃ w s, y = .WordShiftVar w s ∧ ys = [WORD_SIZE_v w, SHIFT_v s]
  | 3, y, ys => ∃ w t, y = .WordTest w t ∧ ys = [WORD_SIZE_v w, TEST_v t]
  | 4, y, ys => y = .WordFromInt ∧ ys = []
  | 5, y, ys => y = .WordToInt ∧ ys = []
  | 6, y, ys => ∃ b, y = .WordFromWord b ∧ ys = [BOOL_v b]
  | 7, y, ys => ∃ f, y = .FP_cmp f ∧ ys = [FPSEM_FP_CMP_v f]
  | 8, y, ys => ∃ f, y = .FP_uop f ∧ ys = [FPSEM_FP_UOP_v f]
  | 9, y, ys => ∃ f, y = .FP_bop f ∧ ys = [FPSEM_FP_BOP_v f]
  | 10, y, ys => ∃ f, y = .FP_top f ∧ ys = [FPSEM_FP_TOP_v f]
  | _, _, _ => False

theorem describes_CLOSLANG_WORD_OP_v : Describes CLOSLANG_WORD_OP_v 91 fields_CLOSLANG_WORD_OP_v := by
  intro y
  cases y <;> rw [CLOSLANG_WORD_OP_v] <;> refine ⟨_, _, _, rfl, ?_⟩
  all_goals rw [fields_CLOSLANG_WORD_OP_v]
  all_goals first | exact ⟨_,_,rfl, rfl⟩ | exact ⟨_,_,_,rfl, rfl⟩ | exact ⟨rfl, rfl⟩ | exact ⟨_,rfl, rfl⟩

theorem valid_CLOSLANG_WORD_OP_v (x : closLang.word_op) : Valid CLOSLANG_WORD_OP_v CLOSLANG_WORD_OP_TYPE x := by
  cases x with
  | WordOpw w o =>
    have h0 := valid_WORD_SIZE_v w
    have h1 := valid_BACKEND_COMMON_OPW_v o
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_WORD_OP_TYPE, CLOSLANG_WORD_OP_v, h0.graph, h1.graph]
    · simp [CLOSLANG_WORD_OP_v, cleanConv, h0.clean, h1.clean]
    · rw [CLOSLANG_WORD_OP_v]
      apply compareFields describes_CLOSLANG_WORD_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_WORD_OP_v] at hy
      obtain ⟨_,_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching]
  | WordShift w s n =>
    have h0 := valid_WORD_SIZE_v w
    have h1 := valid_SHIFT_v s
    have h2 := validNum n
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_WORD_OP_TYPE, CLOSLANG_WORD_OP_v, h0.graph, h1.graph, h2.graph, ← and_assoc]
    · simp [CLOSLANG_WORD_OP_v, cleanConv, h0.clean, h1.clean, h2.clean]
    · rw [CLOSLANG_WORD_OP_v]
      apply compareFields describes_CLOSLANG_WORD_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_WORD_OP_v] at hy
      obtain ⟨_,_,_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching, h2.inj, h2.matching]
  | WordShiftVar w s =>
    have h0 := valid_WORD_SIZE_v w
    have h1 := valid_SHIFT_v s
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_WORD_OP_TYPE, CLOSLANG_WORD_OP_v, h0.graph, h1.graph]
    · simp [CLOSLANG_WORD_OP_v, cleanConv, h0.clean, h1.clean]
    · rw [CLOSLANG_WORD_OP_v]
      apply compareFields describes_CLOSLANG_WORD_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_WORD_OP_v] at hy
      obtain ⟨_,_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching]
  | WordTest w t =>
    have h0 := valid_WORD_SIZE_v w
    have h1 := valid_TEST_v t
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_WORD_OP_TYPE, CLOSLANG_WORD_OP_v, h0.graph, h1.graph]
    · simp [CLOSLANG_WORD_OP_v, cleanConv, h0.clean, h1.clean]
    · rw [CLOSLANG_WORD_OP_v]
      apply compareFields describes_CLOSLANG_WORD_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_WORD_OP_v] at hy
      obtain ⟨_,_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching]
  | WordFromWord b =>
    have h0 := validBool b
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_WORD_OP_TYPE, CLOSLANG_WORD_OP_v, h0.graph]
    · simp [CLOSLANG_WORD_OP_v, cleanConv, h0.clean]
    · rw [CLOSLANG_WORD_OP_v]
      apply compareFields describes_CLOSLANG_WORD_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_WORD_OP_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | FP_cmp f =>
    have h0 := valid_FPSEM_FP_CMP_v f
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_WORD_OP_TYPE, CLOSLANG_WORD_OP_v, h0.graph]
    · simp [CLOSLANG_WORD_OP_v, cleanConv, h0.clean]
    · rw [CLOSLANG_WORD_OP_v]
      apply compareFields describes_CLOSLANG_WORD_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_WORD_OP_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | FP_uop f =>
    have h0 := valid_FPSEM_FP_UOP_v f
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_WORD_OP_TYPE, CLOSLANG_WORD_OP_v, h0.graph]
    · simp [CLOSLANG_WORD_OP_v, cleanConv, h0.clean]
    · rw [CLOSLANG_WORD_OP_v]
      apply compareFields describes_CLOSLANG_WORD_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_WORD_OP_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | FP_bop f =>
    have h0 := valid_FPSEM_FP_BOP_v f
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_WORD_OP_TYPE, CLOSLANG_WORD_OP_v, h0.graph]
    · simp [CLOSLANG_WORD_OP_v, cleanConv, h0.clean]
    · rw [CLOSLANG_WORD_OP_v]
      apply compareFields describes_CLOSLANG_WORD_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_WORD_OP_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | FP_top f =>
    have h0 := valid_FPSEM_FP_TOP_v f
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_WORD_OP_TYPE, CLOSLANG_WORD_OP_v, h0.graph]
    · simp [CLOSLANG_WORD_OP_v, cleanConv, h0.clean]
    · rw [CLOSLANG_WORD_OP_v]
      apply compareFields describes_CLOSLANG_WORD_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_WORD_OP_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.matching]
  | _ =>
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_WORD_OP_TYPE, CLOSLANG_WORD_OP_v]
    · simp [CLOSLANG_WORD_OP_v, cleanConv]
    · rw [CLOSLANG_WORD_OP_v]
      apply compareFields describes_CLOSLANG_WORD_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_WORD_OP_v] at hy
      obtain ⟨rfl, rfl⟩ := hy
      simp [types_match_list]

def fields_CLOSLANG_OP_v : Nat → closLang.op → List v → Prop
  | 0, y, ys => ∃ n, y = .Label n ∧ ys = [NUM_v n]
  | 1, y, ys => ∃ m, y = .FFI m ∧ ys = [STRING_v m]
  | 2, y, ys => ∃ i, y = .IntOp i ∧ ys = [CLOSLANG_INT_OP_v i]
  | 3, y, ys => ∃ w, y = .WordOp w ∧ ys = [CLOSLANG_WORD_OP_v w]
  | 4, y, ys => ∃ b, y = .BlockOp b ∧ ys = [CLOSLANG_BLOCK_OP_v b]
  | 5, y, ys => ∃ g, y = .GlobOp g ∧ ys = [CLOSLANG_GLOB_OP_v g]
  | 6, y, ys => ∃ m, y = .MemOp m ∧ ys = [CLOSLANG_MEM_OP_v m]
  | 7, y, ys => y = .Install ∧ ys = []
  | 8, y, ys => ∃ t, y = .ThunkOp t ∧ ys = [THUNK_OP_v t]
  | _, _, _ => False

theorem describes_CLOSLANG_OP_v : Describes CLOSLANG_OP_v 94 fields_CLOSLANG_OP_v := by
  intro y
  cases y <;> rw [CLOSLANG_OP_v] <;> refine ⟨_, _, _, rfl, ?_⟩
  all_goals rw [fields_CLOSLANG_OP_v]
  all_goals first | exact ⟨_,rfl, rfl⟩ | exact ⟨rfl, rfl⟩

theorem valid_CLOSLANG_OP_v (x : closLang.op) : Valid CLOSLANG_OP_v CLOSLANG_OP_TYPE x := by
  cases x with
  | Label n =>
    have h0 := validNum n
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_OP_TYPE, CLOSLANG_OP_v, h0.graph]
    · simp [CLOSLANG_OP_v, cleanConv, h0.clean]
    · rw [CLOSLANG_OP_v]
      apply compareFields describes_CLOSLANG_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_OP_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | FFI m =>
    have h0 := validString m
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_OP_TYPE, CLOSLANG_OP_v, h0.graph]
    · simp [CLOSLANG_OP_v, cleanConv, h0.clean]
    · rw [CLOSLANG_OP_v]
      apply compareFields describes_CLOSLANG_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_OP_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | IntOp i =>
    have h0 := valid_CLOSLANG_INT_OP_v i
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_OP_TYPE, CLOSLANG_OP_v, h0.graph]
    · simp [CLOSLANG_OP_v, cleanConv, h0.clean]
    · rw [CLOSLANG_OP_v]
      apply compareFields describes_CLOSLANG_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_OP_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | WordOp w =>
    have h0 := valid_CLOSLANG_WORD_OP_v w
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_OP_TYPE, CLOSLANG_OP_v, h0.graph]
    · simp [CLOSLANG_OP_v, cleanConv, h0.clean]
    · rw [CLOSLANG_OP_v]
      apply compareFields describes_CLOSLANG_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_OP_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | BlockOp b =>
    have h0 := valid_CLOSLANG_BLOCK_OP_v b
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_OP_TYPE, CLOSLANG_OP_v, h0.graph]
    · simp [CLOSLANG_OP_v, cleanConv, h0.clean]
    · rw [CLOSLANG_OP_v]
      apply compareFields describes_CLOSLANG_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_OP_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | GlobOp g =>
    have h0 := valid_CLOSLANG_GLOB_OP_v g
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_OP_TYPE, CLOSLANG_OP_v, h0.graph]
    · simp [CLOSLANG_OP_v, cleanConv, h0.clean]
    · rw [CLOSLANG_OP_v]
      apply compareFields describes_CLOSLANG_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_OP_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | MemOp m =>
    have h0 := valid_CLOSLANG_MEM_OP_v m
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_OP_TYPE, CLOSLANG_OP_v, h0.graph]
    · simp [CLOSLANG_OP_v, cleanConv, h0.clean]
    · rw [CLOSLANG_OP_v]
      apply compareFields describes_CLOSLANG_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_OP_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | ThunkOp t =>
    have h0 := valid_THUNK_OP_v t
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_OP_TYPE, CLOSLANG_OP_v, h0.graph]
    · simp [CLOSLANG_OP_v, cleanConv, h0.clean]
    · rw [CLOSLANG_OP_v]
      apply compareFields describes_CLOSLANG_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_OP_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | _ =>
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [CLOSLANG_OP_TYPE, CLOSLANG_OP_v]
    · simp [CLOSLANG_OP_v, cleanConv]
    · rw [CLOSLANG_OP_v]
      apply compareFields describes_CLOSLANG_OP_v
      intro y ys hy
      rw [fields_CLOSLANG_OP_v] at hy
      obtain ⟨rfl, rfl⟩ := hy
      simp [types_match_list]

end Aux.M16PartX
