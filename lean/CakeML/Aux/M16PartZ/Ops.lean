import CakeML.Aux.M16PartZ.Values

noncomputable section
namespace Aux.M16PartZ
open HOL semanticPrimitives std_prelude AstProg
open ml_translator hiding Eq And
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem goodLIT (x : ast.lit) : Good LIT_v LIT_TYPE x := by
  cases x <;> (
    constructor
    · simp [LIT_v, LIT_TYPE, Word8Prog.WORD8, fun a => (goodINT a).graph, fun a => (goodCHAR a).graph, fun a => (goodSTRING a).graph, fun a => (goodW8 a).graph, fun a => (goodW64 a).graph]
    · simp [LIT_v, no_closures, fun a => (goodINT a).closed, fun a => (goodCHAR a).closed, fun a => (goodSTRING a).closed, fun a => (goodW8 a).closed, fun a => (goodW64 a).closed]
    · intro y; cases y <;>
        simp [LIT_v, no_closures, types_match, types_match_list, ctor_same_type, same_type, fun a => (goodINT a).eq, fun a => (goodCHAR a).eq, fun a => (goodSTRING a).eq, fun a => (goodW8 a).eq, fun a => (goodW64 a).eq, fun a => (goodINT a).matches, fun a => (goodCHAR a).matches, fun a => (goodSTRING a).matches, fun a => (goodW8 a).matches, fun a => (goodW64 a).matches])

theorem goodLOP (x : ast.lop) : Good LOP_v LOP_TYPE x := by
  cases x <;> (
    constructor
    · simp [LOP_v, LOP_TYPE]
    · simp [LOP_v, no_closures]
    · intro y; cases y <;>
        simp [LOP_v, no_closures, types_match, types_match_list, ctor_same_type, same_type])

theorem goodSHIFT (x : ast.shift) : Good SHIFT_v SHIFT_TYPE x := by
  cases x <;> (
    constructor
    · simp [SHIFT_v, SHIFT_TYPE]
    · simp [SHIFT_v, no_closures]
    · intro y; cases y <;>
        simp [SHIFT_v, no_closures, types_match, types_match_list, ctor_same_type, same_type])

theorem goodWORD_SIZE (x : ast.word_size) : Good WORD_SIZE_v WORD_SIZE_TYPE x := by
  cases x <;> (
    constructor
    · simp [WORD_SIZE_v, WORD_SIZE_TYPE]
    · simp [WORD_SIZE_v, no_closures]
    · intro y; cases y <;>
        simp [WORD_SIZE_v, no_closures, types_match, types_match_list, ctor_same_type, same_type])

theorem goodPRIM_TYPE (x : ast.prim_type) : Good PRIM_v_v PRIM_TYPE_TYPE x := by
  cases x <;> (
    constructor
    · simp [PRIM_v_v, PRIM_TYPE_TYPE, fun a => (goodWORD_SIZE a).graph]
    · simp [PRIM_v_v, no_closures, fun a => (goodWORD_SIZE a).closed]
    · intro y; cases y <;>
        simp [PRIM_v_v, no_closures, types_match, types_match_list, ctor_same_type, same_type, fun a => (goodWORD_SIZE a).eq, fun a => (goodWORD_SIZE a).matches])

theorem goodDIV_ROUND (x : ast.div_round) : Good DIV_ROUND_v DIV_ROUND_TYPE x := by
  cases x <;> (
    constructor
    · simp [DIV_ROUND_v, DIV_ROUND_TYPE]
    · simp [DIV_ROUND_v, no_closures]
    · intro y; cases y <;>
        simp [DIV_ROUND_v, no_closures, types_match, types_match_list, ctor_same_type, same_type])

theorem goodARITH (x : ast.arith) : Good ARITH_v ARITH_TYPE x := by
  cases x <;> (
    constructor
    · simp [ARITH_v, ARITH_TYPE, fun a => (goodDIV_ROUND a).graph, fun a => (goodSHIFT a).graph]
    · simp [ARITH_v, no_closures, fun a => (goodDIV_ROUND a).closed, fun a => (goodSHIFT a).closed]
    · intro y; cases y <;>
        simp [ARITH_v, no_closures, types_match, types_match_list, ctor_same_type, same_type, fun a => (goodDIV_ROUND a).eq, fun a => (goodSHIFT a).eq, fun a => (goodDIV_ROUND a).matches, fun a => (goodSHIFT a).matches])

theorem goodOPB (x : ast.opb) : Good OPB_v OPB_TYPE x := by
  cases x <;> (
    constructor
    · simp [OPB_v, OPB_TYPE]
    · simp [OPB_v, no_closures]
    · intro y; cases y <;>
        simp [OPB_v, no_closures, types_match, types_match_list, ctor_same_type, same_type])

theorem goodTEST (x : ast.test) : Good TEST_v TEST_TYPE x := by
  cases x <;> (
    constructor
    · simp [TEST_v, TEST_TYPE, fun a => (goodOPB a).graph]
    · simp [TEST_v, no_closures, fun a => (goodOPB a).closed]
    · intro y; cases y <;>
        simp [TEST_v, no_closures, types_match, types_match_list, ctor_same_type, same_type, fun a => (goodOPB a).eq, fun a => (goodOPB a).matches])

theorem goodTHUNK_MODE (x : ast.thunk_mode) : Good THUNK_MODE_v THUNK_MODE_TYPE x := by
  cases x <;> (
    constructor
    · simp [THUNK_MODE_v, THUNK_MODE_TYPE]
    · simp [THUNK_MODE_v, no_closures]
    · intro y; cases y <;>
        simp [THUNK_MODE_v, no_closures, types_match, types_match_list, ctor_same_type, same_type])

theorem goodTHUNK_OP (x : ast.thunk_op) : Good THUNK_OP_v THUNK_OP_TYPE x := by
  cases x <;> (
    constructor
    · simp [THUNK_OP_v, THUNK_OP_TYPE, fun a => (goodTHUNK_MODE a).graph]
    · simp [THUNK_OP_v, no_closures, fun a => (goodTHUNK_MODE a).closed]
    · intro y; cases y <;>
        simp [THUNK_OP_v, no_closures, types_match, types_match_list, ctor_same_type, same_type, fun a => (goodTHUNK_MODE a).eq, fun a => (goodTHUNK_MODE a).matches])

theorem goodLOCS (x : ast.locs) : Good LOCS_v LOCS_TYPE x := by
  cases x <;> (
    constructor
    · simp [LOCS_v, LOCS_TYPE, fun a => (goodPair goodINT goodINT a).graph]
    · simp [LOCS_v, no_closures, fun a => (goodPair goodINT goodINT a).closed]
    · intro y; cases y <;>
        simp [LOCS_v, no_closures, types_match, types_match_list, ctor_same_type, same_type, fun a => (goodPair goodINT goodINT a).eq, fun a => (goodPair goodINT goodINT a).matches])


/- Classify the operands by stamp so the comparison proof only considers
   the seven operators with operands and one common nullary case. -/
def nullary : Nat → ast.op
  | 4 => .Equality
  | 5 => .PolyCompare
  | 6 => .PtrEq
  | 8 => .Opapp
  | 9 => .Opassign
  | 10 => .Opref
  | 11 => .Opderef
  | 12 => .Aw8alloc
  | 13 => .Aw8sub
  | 14 => .Aw8length
  | 15 => .Aw8ScanEq
  | 16 => .Aw8ScanNeq
  | 17 => .Aw8update
  | 18 => .Aw8subBit
  | 19 => .Aw8updateBit
  | 20 => .CopyStrStr
  | 21 => .CopyStrAw8
  | 22 => .CopyAw8Str
  | 23 => .CopyAw8Aw8
  | 24 => .CopyVecVec
  | 25 => .CopyVecArr
  | 26 => .CopyArrVec
  | 27 => .CopyArrArr
  | 28 => .XorAw8Str_unsafe
  | 29 => .Implode
  | 30 => .Explode
  | 31 => .Strsub
  | 32 => .Strlen
  | 33 => .StrScanEq
  | 34 => .StrScanNeq
  | 35 => .Strcat
  | 36 => .VfromList
  | 37 => .Vsub
  | 38 => .Vlength
  | 39 => .Aalloc
  | 40 => .AallocEmpty
  | 41 => .AallocFixed
  | 42 => .Asub
  | 43 => .Alength
  | 44 => .Aupdate
  | 45 => .Strsub_unsafe
  | 46 => .Vsub_unsafe
  | 47 => .Asub_unsafe
  | 48 => .Aupdate_unsafe
  | 49 => .Aw8sub_unsafe
  | 50 => .Aw8update_unsafe
  | 51 => .Aw8subBit_unsafe
  | 52 => .Aw8updateBit_unsafe
  | 54 => .ListAppend
  | 55 => .ConfigGC
  | 57 => .Eval
  | 58 => .Env_id
  | _ => .Equality

def operands (i : Nat) (x : ast.op) (vs : List v) : Prop :=
  match i with
  | 0 => ∃ a b, x = .Arith a b ∧ vs = [ARITH_v a, PRIM_v_v b]
  | 1 => ∃ a, x = .UnsafeIndexArith a ∧ vs = [ARITH_v a]
  | 2 => ∃ a, x = .UnsafeIndexTest a ∧ vs = [TEST_v a]
  | 3 => ∃ a b, x = .FromTo a b ∧ vs = [PRIM_v_v a, PRIM_v_v b]
  | 7 => ∃ a b, x = .Test a b ∧ vs = [TEST_v a, PRIM_v_v b]
  | 53 => ∃ a, x = .ThunkOp a ∧ vs = [THUNK_OP_v a]
  | 56 => ∃ a, x = .FFI a ∧ vs = [STRING_v a]
  | _ => x = nullary i ∧ vs = []

theorem opView (x : ast.op) :
    ∃ s i vs, OP_v x = Conv (some (TypeStamp s 35 i)) vs ∧ operands i x vs := by
  cases x <;> rw [OP_v] <;> refine ⟨_, _, _, rfl, ?_⟩
  all_goals first | exact ⟨rfl, rfl⟩ | exact ⟨_, rfl, rfl⟩ | exact ⟨_, _, rfl, rfl⟩

theorem operandsCompare (i : Nat) (x y : ast.op) (us vs : List v) :
    operands i x us → operands i y vs → (us = vs → x = y) ∧ types_match_list us vs := by
  unfold operands
  split
  all_goals
    simp only [exists_imp, and_imp]
    intros
    subst_vars
    simp [types_match_list, fun a => (goodARITH a).eq,
        fun a => (goodPRIM_TYPE a).eq,
        fun a => (goodTEST a).eq,
        fun a => (goodTHUNK_OP a).eq,
        fun a => (goodSTRING a).eq,
        fun a => (goodARITH a).matches,
        fun a => (goodPRIM_TYPE a).matches,
        fun a => (goodTEST a).matches,
        fun a => (goodTHUNK_OP a).matches,
        fun a => (goodSTRING a).matches]

theorem goodOP (x : ast.op) : Good OP_v OP_TYPE x := by
  constructor
  · cases x <;> simp [OP_v, OP_TYPE, fun a => (goodARITH a).graph,
        fun a => (goodPRIM_TYPE a).graph,
        fun a => (goodTEST a).graph,
        fun a => (goodTHUNK_OP a).graph,
        fun a => (goodSTRING a).graph]
  · cases x <;> simp [OP_v, no_closures, fun a => (goodARITH a).closed,
        fun a => (goodPRIM_TYPE a).closed,
        fun a => (goodTEST a).closed,
        fun a => (goodTHUNK_OP a).closed,
        fun a => (goodSTRING a).closed]
  · intro y
    obtain ⟨s,i,us,hx,hu⟩ := opView x
    obtain ⟨t,j,vs,hy,hv⟩ := opView y
    refine ⟨⟨?_, fun e => congrArg OP_v e⟩, ?_⟩
    · rw [hx, hy]
      intro h
      simp only [v.Conv.injEq, Option.some.injEq, stamp.TypeStamp.injEq] at h
      obtain ⟨⟨_, _, rfl⟩, e⟩ := h
      exact (operandsCompare i x y us vs hu hv).1 e
    · rw [hx, hy, types_match]
      refine ⟨rfl, ?_⟩
      intro h
      simp only [Option.some.injEq, stamp.TypeStamp.injEq] at h
      obtain ⟨_, _, rfl⟩ := h
      exact (operandsCompare i x y us vs hu hv).2

end Aux.M16PartZ
