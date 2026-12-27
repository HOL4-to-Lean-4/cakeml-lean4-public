import CakeML.Aux.M16PartX.Encoding

noncomputable section
open Classical HOL semanticPrimitives ml_translator std_prelude hol_baseProg
open AstProg explorerProg from_labProg
namespace Aux.M16PartX
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

theorem valid_LIT_v (x : ast.lit) : Valid LIT_v LIT_TYPE x := by
  cases x with
  | IntLit i =>
    have h0 := validInt i
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [LIT_TYPE, LIT_v, h0.graph]
    · simp [LIT_v, cleanConv, h0.clean]
    · cases y <;> simp only [LIT_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching]
  | Char c =>
    have h0 := validChar c
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [LIT_TYPE, LIT_v, h0.graph]
    · simp [LIT_v, cleanConv, h0.clean]
    · cases y <;> simp only [LIT_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching]
  | StrLit m =>
    have h0 := validString m
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [LIT_TYPE, LIT_v, h0.graph]
    · simp [LIT_v, cleanConv, h0.clean]
    · cases y <;> simp only [LIT_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching]
  | Word8 c =>
    have h0 := validWord8 c
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [LIT_TYPE, LIT_v, h0.graph]
    · simp [LIT_v, cleanConv, h0.clean]
    · cases y <;> simp only [LIT_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching]
  | Word64 c =>
    have h0 := validWord64 c
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [LIT_TYPE, LIT_v, h0.graph]
    · simp [LIT_v, cleanConv, h0.clean]
    · cases y <;> simp only [LIT_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching]
  | Float64 c =>
    have h0 := validWord64 c
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [LIT_TYPE, LIT_v, h0.graph]
    · simp [LIT_v, cleanConv, h0.clean]
    · cases y <;> simp only [LIT_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching]

theorem valid_SHIFT_v (x : ast.shift) : Valid SHIFT_v SHIFT_TYPE x := by
  cases x with
  | _ =>
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [SHIFT_TYPE, SHIFT_v]
    · simp [SHIFT_v, cleanConv]
    · cases y <;> simp [SHIFT_v, types_match, ctor_same_type, same_type, types_match_list]

theorem valid_WORD_SIZE_v (x : ast.word_size) : Valid WORD_SIZE_v WORD_SIZE_TYPE x := by
  cases x with
  | _ =>
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [WORD_SIZE_TYPE, WORD_SIZE_v]
    · simp [WORD_SIZE_v, cleanConv]
    · cases y <;> simp [WORD_SIZE_v, types_match, ctor_same_type, same_type, types_match_list]

theorem valid_PRIM_v_v (x : ast.prim_type) : Valid PRIM_v_v PRIM_TYPE_TYPE x := by
  cases x with
  | WordT w =>
    have h0 := valid_WORD_SIZE_v w
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [PRIM_TYPE_TYPE, PRIM_v_v, h0.graph]
    · simp [PRIM_v_v, cleanConv, h0.clean]
    · cases y <;> simp only [PRIM_v_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching]
  | _ =>
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [PRIM_TYPE_TYPE, PRIM_v_v]
    · simp [PRIM_v_v, cleanConv]
    · cases y <;> simp [PRIM_v_v, types_match, ctor_same_type, same_type, types_match_list]

theorem valid_DIV_ROUND_v (x : ast.div_round) : Valid DIV_ROUND_v DIV_ROUND_TYPE x := by
  cases x with
  | _ =>
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [DIV_ROUND_TYPE, DIV_ROUND_v]
    · simp [DIV_ROUND_v, cleanConv]
    · cases y <;> simp [DIV_ROUND_v, types_match, ctor_same_type, same_type, types_match_list]

def fields_ARITH_v : Nat → ast.arith → List v → Prop
  | 0, y, ys => y = .Add ∧ ys = []
  | 1, y, ys => y = .Sub ∧ ys = []
  | 2, y, ys => y = .Mul ∧ ys = []
  | 3, y, ys => ∃ d, y = .Div d ∧ ys = [DIV_ROUND_v d]
  | 4, y, ys => ∃ d, y = .Mod d ∧ ys = [DIV_ROUND_v d]
  | 5, y, ys => y = .Neg ∧ ys = []
  | 6, y, ys => y = .And ∧ ys = []
  | 7, y, ys => y = .Xor ∧ ys = []
  | 8, y, ys => y = .Or ∧ ys = []
  | 9, y, ys => y = .Not ∧ ys = []
  | 10, y, ys => y = .Absolute ∧ ys = []
  | 11, y, ys => y = .Sqrt ∧ ys = []
  | 12, y, ys => y = .FMA ∧ ys = []
  | 13, y, ys => ∃ s, y = .Shift s ∧ ys = [SHIFT_v s]
  | _, _, _ => False

theorem describes_ARITH_v : Describes ARITH_v 30 fields_ARITH_v := by
  intro y
  cases y <;> rw [ARITH_v] <;> refine ⟨_, _, _, rfl, ?_⟩
  all_goals rw [fields_ARITH_v]
  all_goals first | exact ⟨rfl, rfl⟩ | exact ⟨_,rfl, rfl⟩

theorem valid_ARITH_v (x : ast.arith) : Valid ARITH_v ARITH_TYPE x := by
  cases x with
  | Div d =>
    have h0 := valid_DIV_ROUND_v d
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [ARITH_TYPE, ARITH_v, h0.graph]
    · simp [ARITH_v, cleanConv, h0.clean]
    · rw [ARITH_v]
      apply compareFields describes_ARITH_v
      intro y ys hy
      rw [fields_ARITH_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | Mod d =>
    have h0 := valid_DIV_ROUND_v d
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [ARITH_TYPE, ARITH_v, h0.graph]
    · simp [ARITH_v, cleanConv, h0.clean]
    · rw [ARITH_v]
      apply compareFields describes_ARITH_v
      intro y ys hy
      rw [fields_ARITH_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | Shift s =>
    have h0 := valid_SHIFT_v s
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [ARITH_TYPE, ARITH_v, h0.graph]
    · simp [ARITH_v, cleanConv, h0.clean]
    · rw [ARITH_v]
      apply compareFields describes_ARITH_v
      intro y ys hy
      rw [fields_ARITH_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | _ =>
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [ARITH_TYPE, ARITH_v]
    · simp [ARITH_v, cleanConv]
    · rw [ARITH_v]
      apply compareFields describes_ARITH_v
      intro y ys hy
      rw [fields_ARITH_v] at hy
      obtain ⟨rfl, rfl⟩ := hy
      simp [types_match_list]

theorem valid_OPB_v (x : ast.opb) : Valid OPB_v OPB_TYPE x := by
  cases x with
  | _ =>
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [OPB_TYPE, OPB_v]
    · simp [OPB_v, cleanConv]
    · cases y <;> simp [OPB_v, types_match, ctor_same_type, same_type, types_match_list]

theorem valid_TEST_v (x : ast.test) : Valid TEST_v TEST_TYPE x := by
  cases x with
  | Compare o =>
    have h0 := valid_OPB_v o
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [TEST_TYPE, TEST_v, h0.graph]
    · simp [TEST_v, cleanConv, h0.clean]
    · cases y <;> simp only [TEST_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching]
  | AltCompare o =>
    have h0 := valid_OPB_v o
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [TEST_TYPE, TEST_v, h0.graph]
    · simp [TEST_v, cleanConv, h0.clean]
    · cases y <;> simp only [TEST_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching]
  | _ =>
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [TEST_TYPE, TEST_v]
    · simp [TEST_v, cleanConv]
    · cases y <;> simp [TEST_v, types_match, ctor_same_type, same_type, types_match_list]

theorem valid_THUNK_MODE_v (x : ast.thunk_mode) : Valid THUNK_MODE_v THUNK_MODE_TYPE x := by
  cases x with
  | _ =>
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [THUNK_MODE_TYPE, THUNK_MODE_v]
    · simp [THUNK_MODE_v, cleanConv]
    · cases y <;> simp [THUNK_MODE_v, types_match, ctor_same_type, same_type, types_match_list]

theorem valid_THUNK_OP_v (x : ast.thunk_op) : Valid THUNK_OP_v THUNK_OP_TYPE x := by
  cases x with
  | AllocThunk t =>
    have h0 := valid_THUNK_MODE_v t
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [THUNK_OP_TYPE, THUNK_OP_v, h0.graph]
    · simp [THUNK_OP_v, cleanConv, h0.clean]
    · cases y <;> simp only [THUNK_OP_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching]
  | UpdateThunk t =>
    have h0 := valid_THUNK_MODE_v t
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [THUNK_OP_TYPE, THUNK_OP_v, h0.graph]
    · simp [THUNK_OP_v, cleanConv, h0.clean]
    · cases y <;> simp only [THUNK_OP_v] <;> apply tagged <;> intro ht <;> try contradiction
      simp [types_match_list, h0.inj, h0.matching]
  | _ =>
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [THUNK_OP_TYPE, THUNK_OP_v]
    · simp [THUNK_OP_v, cleanConv]
    · cases y <;> simp [THUNK_OP_v, types_match, ctor_same_type, same_type, types_match_list]

def fields_OP_v : Nat → ast.op → List v → Prop
  | 0, y, ys => ∃ a p, y = .Arith a p ∧ ys = [ARITH_v a, PRIM_v_v p]
  | 1, y, ys => ∃ a, y = .UnsafeIndexArith a ∧ ys = [ARITH_v a]
  | 2, y, ys => ∃ t, y = .UnsafeIndexTest t ∧ ys = [TEST_v t]
  | 3, y, ys => ∃ p p0, y = .FromTo p p0 ∧ ys = [PRIM_v_v p, PRIM_v_v p0]
  | 4, y, ys => y = .Equality ∧ ys = []
  | 5, y, ys => y = .PolyCompare ∧ ys = []
  | 6, y, ys => y = .PtrEq ∧ ys = []
  | 7, y, ys => ∃ t p, y = .Test t p ∧ ys = [TEST_v t, PRIM_v_v p]
  | 8, y, ys => y = .Opapp ∧ ys = []
  | 9, y, ys => y = .Opassign ∧ ys = []
  | 10, y, ys => y = .Opref ∧ ys = []
  | 11, y, ys => y = .Opderef ∧ ys = []
  | 12, y, ys => y = .Aw8alloc ∧ ys = []
  | 13, y, ys => y = .Aw8sub ∧ ys = []
  | 14, y, ys => y = .Aw8length ∧ ys = []
  | 15, y, ys => y = .Aw8ScanEq ∧ ys = []
  | 16, y, ys => y = .Aw8ScanNeq ∧ ys = []
  | 17, y, ys => y = .Aw8update ∧ ys = []
  | 18, y, ys => y = .Aw8subBit ∧ ys = []
  | 19, y, ys => y = .Aw8updateBit ∧ ys = []
  | 20, y, ys => y = .CopyStrStr ∧ ys = []
  | 21, y, ys => y = .CopyStrAw8 ∧ ys = []
  | 22, y, ys => y = .CopyAw8Str ∧ ys = []
  | 23, y, ys => y = .CopyAw8Aw8 ∧ ys = []
  | 24, y, ys => y = .CopyVecVec ∧ ys = []
  | 25, y, ys => y = .CopyVecArr ∧ ys = []
  | 26, y, ys => y = .CopyArrVec ∧ ys = []
  | 27, y, ys => y = .CopyArrArr ∧ ys = []
  | 28, y, ys => y = .XorAw8Str_unsafe ∧ ys = []
  | 29, y, ys => y = .Implode ∧ ys = []
  | 30, y, ys => y = .Explode ∧ ys = []
  | 31, y, ys => y = .Strsub ∧ ys = []
  | 32, y, ys => y = .Strlen ∧ ys = []
  | 33, y, ys => y = .StrScanEq ∧ ys = []
  | 34, y, ys => y = .StrScanNeq ∧ ys = []
  | 35, y, ys => y = .Strcat ∧ ys = []
  | 36, y, ys => y = .VfromList ∧ ys = []
  | 37, y, ys => y = .Vsub ∧ ys = []
  | 38, y, ys => y = .Vlength ∧ ys = []
  | 39, y, ys => y = .Aalloc ∧ ys = []
  | 40, y, ys => y = .AallocEmpty ∧ ys = []
  | 41, y, ys => y = .AallocFixed ∧ ys = []
  | 42, y, ys => y = .Asub ∧ ys = []
  | 43, y, ys => y = .Alength ∧ ys = []
  | 44, y, ys => y = .Aupdate ∧ ys = []
  | 45, y, ys => y = .Strsub_unsafe ∧ ys = []
  | 46, y, ys => y = .Vsub_unsafe ∧ ys = []
  | 47, y, ys => y = .Asub_unsafe ∧ ys = []
  | 48, y, ys => y = .Aupdate_unsafe ∧ ys = []
  | 49, y, ys => y = .Aw8sub_unsafe ∧ ys = []
  | 50, y, ys => y = .Aw8update_unsafe ∧ ys = []
  | 51, y, ys => y = .Aw8subBit_unsafe ∧ ys = []
  | 52, y, ys => y = .Aw8updateBit_unsafe ∧ ys = []
  | 53, y, ys => ∃ t, y = .ThunkOp t ∧ ys = [THUNK_OP_v t]
  | 54, y, ys => y = .ListAppend ∧ ys = []
  | 55, y, ys => y = .ConfigGC ∧ ys = []
  | 56, y, ys => ∃ m, y = .FFI m ∧ ys = [STRING_v m]
  | 57, y, ys => y = .Eval ∧ ys = []
  | 58, y, ys => y = .Env_id ∧ ys = []
  | _, _, _ => False

theorem describes_OP_v : Describes OP_v 35 fields_OP_v := by
  intro y
  cases y <;> rw [OP_v] <;> refine ⟨_, _, _, rfl, ?_⟩
  all_goals rw [fields_OP_v]
  all_goals first | exact ⟨_,_,rfl, rfl⟩ | exact ⟨_,rfl, rfl⟩ | exact ⟨rfl, rfl⟩

theorem valid_OP_v (x : ast.op) : Valid OP_v OP_TYPE x := by
  cases x with
  | Arith a p =>
    have h0 := valid_ARITH_v a
    have h1 := valid_PRIM_v_v p
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [OP_TYPE, OP_v, h0.graph, h1.graph]
    · simp [OP_v, cleanConv, h0.clean, h1.clean]
    · rw [OP_v]
      apply compareFields describes_OP_v
      intro y ys hy
      rw [fields_OP_v] at hy
      obtain ⟨_,_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching]
  | UnsafeIndexArith a =>
    have h0 := valid_ARITH_v a
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [OP_TYPE, OP_v, h0.graph]
    · simp [OP_v, cleanConv, h0.clean]
    · rw [OP_v]
      apply compareFields describes_OP_v
      intro y ys hy
      rw [fields_OP_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | UnsafeIndexTest t =>
    have h0 := valid_TEST_v t
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [OP_TYPE, OP_v, h0.graph]
    · simp [OP_v, cleanConv, h0.clean]
    · rw [OP_v]
      apply compareFields describes_OP_v
      intro y ys hy
      rw [fields_OP_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | FromTo p p0 =>
    have h0 := valid_PRIM_v_v p
    have h1 := valid_PRIM_v_v p0
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [OP_TYPE, OP_v, h0.graph, h1.graph]
    · simp [OP_v, cleanConv, h0.clean, h1.clean]
    · rw [OP_v]
      apply compareFields describes_OP_v
      intro y ys hy
      rw [fields_OP_v] at hy
      obtain ⟨_,_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching]
  | Test t p =>
    have h0 := valid_TEST_v t
    have h1 := valid_PRIM_v_v p
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [OP_TYPE, OP_v, h0.graph, h1.graph]
    · simp [OP_v, cleanConv, h0.clean, h1.clean]
    · rw [OP_v]
      apply compareFields describes_OP_v
      intro y ys hy
      rw [fields_OP_v] at hy
      obtain ⟨_,_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching]
  | ThunkOp t =>
    have h0 := valid_THUNK_OP_v t
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [OP_TYPE, OP_v, h0.graph]
    · simp [OP_v, cleanConv, h0.clean]
    · rw [OP_v]
      apply compareFields describes_OP_v
      intro y ys hy
      rw [fields_OP_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | FFI m =>
    have h0 := validString m
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [OP_TYPE, OP_v, h0.graph]
    · simp [OP_v, cleanConv, h0.clean]
    · rw [OP_v]
      apply compareFields describes_OP_v
      intro y ys hy
      rw [fields_OP_v] at hy
      obtain ⟨_,rfl, rfl⟩ := hy
      simp [types_match_list, h0.inj, h0.matching]
  | _ =>
    refine ⟨fun w => ?_, ?_, ?_⟩
    · simp [OP_TYPE, OP_v]
    · simp [OP_v, cleanConv]
    · rw [OP_v]
      apply compareFields describes_OP_v
      intro y ys hy
      rw [fields_OP_v] at hy
      obtain ⟨rfl, rfl⟩ := hy
      simp [types_match_list]

end Aux.M16PartX
