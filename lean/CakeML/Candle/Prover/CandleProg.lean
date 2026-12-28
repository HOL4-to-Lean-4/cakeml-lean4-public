/-
  The rest of `candle_kernelProg` (milestone 16): the code of the Candle kernel as one constant, its final state and `candle_prog_thm`.
  A file of its own, so that the finished modules that rest on CandleKernelProg.lean are not built again.
-/
import CakeML.Candle.Prover.CandleKernelProg
import CakeML.Candle.Prover.Programs
import CakeML.Aux.M24PartD.Replay

noncomputable section
open Classical
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace candle_kernelProg
open HOL
open ast (Aalloc AallocEmpty Absolute Alength AltCompare Andalso App Arith Asr Assert Asub Atapp Atfun Attup Atvar Aupdate Aw8ScanEq Aw8ScanNeq Aw8alloc Aw8length Aw8sub Aw8subBit Aw8update Aw8updateBit BoolT CharT Compare Con ConfigGC ConsA CopyArrArr CopyArrVec CopyAw8Aw8 CopyAw8Str CopyStrAw8 CopyStrStr CopyVecArr CopyVecVec Dexn Dlet Dletrec Dlocal Dmod Dtabbrev Dtype Equality Explode FFI FMA Float64 Float64T FromTo Fun Geq Gt Handle Ident If Implode IntLit IntT Leq Let Letrec ListA ListAppend Lit Locs Log Lsl Lsr Lt Mat NoLocs Opapp Opassign Opderef Opref Orelse Pany Pcon Plit PolyCompare PrimA PtrEq Pvar Raise Ror RoundDown Shift Sqrt StrLit StrScanEq StrScanNeq StrT Strcat Strlen Strsub Test TowardsZero TupleA VfromList Vlength Vsub W64 W8 Word64 Word8 WordT Xor arith ast_t dec div_round exp locs lop op opb pat prim_type shape_assert shift test word_size)
open ffi (ffi_state)
open ml_hol_kernel_funsProg (init_axioms_v init_context_v init_term_constants_v init_type_constants_v)
open mlstring (implode mlstring)
open semanticPrimitives (Refv W8array source_eval_state state store_v v)

/- HOL4: <pretty text omitted: 2984257 term nodes> -/
def candle_code : List ast.dec := Aux.M16Programs.candle_code


/- HOL4: ∀ffi po.
    candle_init_state (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         Refv init_type_constants_v; Refv init_term_constants_v; Refv init_axioms_v; Refv init_context_v]; ffi := ffi;
      next_type_stamp := 50; next_exn_stamp := 13; eval_state := NONE; ptr_eq_oracle := cv_f_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
/- HOL4: candle_kernelProg$cv_f_po, introduced by its property alone (a Skolem function of `declare_new_ref` or of a reference in the kernel). It is the identity: `candle_prog_thm` and `ml_prog.Decls_preserves_oracle` leave no other value. -/
def cv_f_po (po : Nat → Nat → Prop) : Nat → Nat → Prop := po
def candle_init_state {α : Type} [Nonempty α] : ffi_state α × (Nat → Nat → Prop) → state α
  | (ffi, po) =>
    {
      clock := 0,
      refs :=
        [W8array
            [n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0],
          W8array
            [n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
              n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0],
          Refv init_type_constants_v, Refv init_term_constants_v, Refv init_axioms_v, Refv init_context_v],
      ffi := ffi, next_type_stamp := 50, next_exn_stamp := 13, eval_state := none, ptr_eq_oracle := cv_f_po po,
      eval_oracle := K (False, K (K (K 0))) : state α }

end candle_kernelProg

/-! the constants of the kernel that are given by a property, and the list `compute_thms` as an expression -/
namespace Aux.M16PartSK
open HOL mlstring ast «namespace» semanticPrimitives ml_translator candle_kernelProg compute compute_exec
open holSyntax (type term)
open ml_hol_kernel_funsProg Aux.M24PartD
open Aux.M7PartE (getName)

def con0 (n : mlstring) : exp := Con (some (Short n)) []
def con2 (n : mlstring) (a b : exp) : exp := Con (some (Short n)) [a,b]

mutual
def typeExp : type → exp
  | .Tyvar n => Con (some (Short (mlit "Tyvar"))) [Lit (StrLit n)]
  | .Tyapp n l => con2 (mlit "Tyapp") (Lit (StrLit n)) (typesExp l)
termination_by structural t => t
def typesExp : List type → exp
  | [] => con0 (mlit "[]")
  | t :: l => con2 (mlit "::") (typeExp t) (typesExp l)
termination_by structural l => l
end

def termExp : term → exp
  | .Var n t => con2 (mlit "Var") (Lit (StrLit n)) (typeExp t)
  | .Const n t => con2 (mlit "Const") (Lit (StrLit n)) (typeExp t)
  | .Comb a b => con2 (mlit "Comb") (termExp a) (termExp b)
  | .Abs a b => con2 (mlit "Abs") (termExp a) (termExp b)

def listExp {α : Type} (f : α → exp) : List α → exp
  | [] => con0 (mlit "[]")
  | x :: l => con2 (mlit "::") (f x) (listExp f l)

def thmExp : holKernel.thm → exp
  | .Sequent l t => con2 (mlit "Sequent") (listExp termExp l) (termExp t)

/-- the constructors of the kernel in an environment -/
structure Names (e : sem_env v) : Prop where
  nil : getName e.c (Short (mlit "[]")) = some (0,TypeStamp (mlit "[]") 1 0)
  cons : getName e.c (Short (mlit "::")) = some (2,TypeStamp (mlit "::") 1 1)
  tyvar : getName e.c (Short (mlit "Tyvar")) = some (1,TypeStamp (mlit "Tyvar") 41 0)
  tyapp : getName e.c (Short (mlit "Tyapp")) = some (2,TypeStamp (mlit "Tyapp") 41 1)
  var : getName e.c (Short (mlit "Var")) = some (2,TypeStamp (mlit "Var") 42 0)
  const : getName e.c (Short (mlit "Const")) = some (2,TypeStamp (mlit "Const") 42 1)
  comb : getName e.c (Short (mlit "Comb")) = some (2,TypeStamp (mlit "Comb") 42 2)
  abs : getName e.c (Short (mlit "Abs")) = some (2,TypeStamp (mlit "Abs") 42 3)
  seq : getName e.c (Short (mlit "Sequent")) = some (2,TypeStamp (mlit "Sequent") 43 0)

variable {e : sem_env v}

mutual
theorem typeEval (h : Names e) : ∀ t, PureE e (typeExp t) (TYPE_v t)
  | .Tyvar n => by
    simp only [typeExp,TYPE_v]
    exact pureCon1 h.tyvar (pureLit _)
  | .Tyapp n l => by
    simp only [typeExp,TYPE_v]
    exact pureCon2 h.tyapp (pureLit _) (typesEval h l)
theorem typesEval (h : Names e) : ∀ l, PureE e (typesExp l) (LIST_v id (l.map TYPE_v))
  | [] => by simpa only [typesExp,List.map,LIST_v] using pureCon0 h.nil
  | t :: l => by
    simp only [typesExp,List.map,LIST_v]
    exact pureCon2 h.cons (typeEval h t) (typesEval h l)
end

theorem termEval (h : Names e) (t : term) : PureE e (termExp t) (Aux.M16PartY.termVal t) := by
  induction t with
  | Var n t => exact pureCon2 h.var (pureLit _) (typeEval h t)
  | Const n t => exact pureCon2 h.const (pureLit _) (typeEval h t)
  | Comb a b ha hb => exact pureCon2 h.comb ha hb
  | Abs a b ha hb => exact pureCon2 h.abs ha hb

theorem listEval {α : Type} {f : α → exp} {g : α → v} (h : Names e) (hf : ∀ x, PureE e (f x) (g x))
    (l : List α) : PureE e (listExp f l) (LIST_v g l) := by
  induction l with
  | nil => simpa only [listExp,LIST_v] using pureCon0 h.nil
  | cons x l ih =>
    simp only [listExp,LIST_v]
    exact pureCon2 h.cons (hf x) ih

theorem thmEval (h : Names e) (t : holKernel.thm) : PureE e (thmExp t) (Aux.M16PartY.thmVal t) := by
  cases t with
  | Sequent l t => exact pureCon2 h.seq (listEval h (termEval h) l) (termEval h t)

theorem thmsVal : LIST_v Aux.M16PartY.thmVal compute_thms = compute_thms_v := by
  have key := Aux.M16PartY.listRel Aux.M16PartY.thmRel compute_thms
  exact ((key _).mp ((HOL.Aux.specPick fun x => LIST_TYPE THM_TYPE compute_thms x).property
    ⟨_,(key _).mpr rfl⟩)).symm

theorem thmsEval (h : Names e) : PureE e (listExp thmExp compute_thms) compute_thms_v :=
  thmsVal ▸ listEval h (thmEval h) compute_thms

theorem clockVal : compute_default_clock_v = Litv (IntLit 1000000000) :=
  (HOL.Aux.specPick fun x => NUM compute_default_clock x).property ⟨_,rfl⟩

theorem cvtVal : cv_t_v = Conv (some (TypeStamp (mlit "Num_1") 48 0)) [Litv (IntLit 1)] := by
  obtain ⟨u,h,k⟩ := (HOL.Aux.specPick fun x => COMPUTE_EXEC_CV_TYPE cv_T x).property ⟨_,_,rfl,rfl⟩
  exact h.trans (by rw [show u = _ from k]; rfl)

theorem cvfVal : cv_f_v = Conv (some (TypeStamp (mlit "Num_1") 48 0)) [Litv (IntLit 0)] := by
  obtain ⟨u,h,k⟩ := (HOL.Aux.specPick fun x => COMPUTE_EXEC_CV_TYPE cv_F x).property ⟨_,_,rfl,rfl⟩
  exact h.trans (by rw [show u = _ from k]; rfl)
end Aux.M16PartSK

namespace candle_kernelProg
open HOL
open ast (dec)
open ffi (ffi_state)
open ml_prog (Decls init_env init_state)
open basisProg (basisProg_env_9)
open semanticPrimitives (sem_env state v)
open ml_hol_kernel_funsProg

/- HOL4: Decls init_env (init_state ffi with ptr_eq_oracle := po) candle_code candle_init_env (candle_init_state (ffi,po)) -/
theorem candle_prog_thm {α : Type} [Nonempty α] (po : Nat → Nat → Prop) (ffi : ffi_state α) :
    Decls init_env { init_state ffi with ptr_eq_oracle := po } candle_code candle_init_env (candle_init_state (ffi, po)) := by
  set_option maxHeartbeats 4000000 in
  set_option maxRecDepth 100000 in
  open Aux.M24PartD Aux.M16PartSK mlstring ml_translator in
  unfold candle_code
  refine (?_ : Rest init_env (basisProg.basisProg_st_0 (ffi,po)) basisProg_env_9 _ candle_init_env
    (candle_init_state (ffi,po))) _ _ (basisProg.basis_Decls_thm ffi po)
  refine restType ml_hol_kernel_funsProg_env rfl rfl ?_
  refine restType ml_hol_kernel_funsProg_env_0 rfl rfl ?_
  refine restType ml_hol_kernel_funsProg_env_1 rfl rfl ?_
  refine restExn ml_hol_kernel_funsProg_env_2 rfl ?_
  refine restExn ml_hol_kernel_funsProg_env_3 rfl ?_
  refine restType ml_hol_kernel_funsProg_env_4 rfl rfl ?_
  refine restAbbrev ?_
  refine restMod (b := candle_kernelProg_env_71) ?_ rfl
  refine restLocal (b := ml_hol_kernel_funsProg_env_20) (c := candle_kernelProg_env_70)
    (t := { candle_init_state (ffi,po) with next_type_stamp := 45 }) ?_ ?_ rfl
  · refine restVal (w := init_type_constants_v) ml_hol_kernel_funsProg_env_5 (pureCast
      (pureCon2 rfl (purePair (pureLit _) (pureLit _)) (pureCon2 rfl (purePair (pureLit _) (pureLit _))
        (pureCon0 rfl))) ?_) rfl ?_
    · rfl
    refine restRef (w := init_type_constants_v) ml_hol_kernel_funsProg_env_6 2 rfl rfl rfl ?_
    refine restVal (w := init_term_constants_v) ml_hol_kernel_funsProg_env_7 (pureCast
      (pureCon2 rfl (purePair (pureLit _) (pureCon2 rfl (pureLit _) (pureCon2 rfl (pureCon1 rfl (pureLit _))
        (pureCon2 rfl (pureCon2 rfl (pureLit _) (pureCon2 rfl (pureCon1 rfl (pureLit _))
          (pureCon2 rfl (pureCon2 rfl (pureLit _) (pureCon0 rfl)) (pureCon0 rfl)))) (pureCon0 rfl)))))
        (pureCon0 rfl)) ?_) rfl ?_
    · simp [init_term_constants_v,init_term_constants,LIST_v,PAIR_v,STRING_v,TYPE_v,holKernel.aty,
        holSyntax.Fun,holSyntax.Bool]
    refine restRef (w := init_term_constants_v) ml_hol_kernel_funsProg_env_8 3 rfl rfl rfl ?_
    refine restVal (w := init_axioms_v) ml_hol_kernel_funsProg_env_9 (pureMat
      (pureCon2 rfl (pureCon2 rfl (pureCon0 rfl) (pureCon2 rfl (pureLit _) (pureCon1 rfl (pureLit _))))
        (pureCon0 rfl)) (by simp [EVERY,evaluateProps.no_ptr_eq]) rfl (pureVar rfl)) rfl ?_
    refine restRef (w := init_axioms_v) ml_hol_kernel_funsProg_env_10 4 rfl rfl rfl ?_
    refine restVal (w := init_context_v) ml_hol_kernel_funsProg_env_11 (pureCast
      (pureCon2 rfl (pureCon2 rfl (pureLit _) (pureCon2 rfl (pureLit _) (pureCon2 rfl (pureCon1 rfl (pureLit _))
        (pureCon2 rfl (pureCon2 rfl (pureLit _) (pureCon2 rfl (pureCon1 rfl (pureLit _))
          (pureCon2 rfl (pureCon2 rfl (pureLit _) (pureCon0 rfl)) (pureCon0 rfl)))) (pureCon0 rfl)))))
        (pureCon2 rfl (pureCon2 rfl (pureLit _) (pureLit _)) (pureCon2 rfl (pureCon2 rfl (pureLit _) (pureLit _))
          (pureCon0 rfl)))) ?_) rfl ?_
    · simp [init_context_v,LIST_v,STRING_v,NUM_v,TYPE_v,holKernel.aty,holSyntax.Fun,holSyntax.Bool]
    refine restRef (w := init_context_v) ml_hol_kernel_funsProg_env_12 5 rfl rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_13 rfl rfl ?_
    refine restFun ml_hol_kernel_funsProg_env_14 rfl rfl ?_
    refine restFun ml_hol_kernel_funsProg_env_15 rfl rfl ?_
    refine restFun ml_hol_kernel_funsProg_env_16 rfl rfl ?_
    refine restFun ml_hol_kernel_funsProg_env_17 rfl rfl ?_
    refine restFun ml_hol_kernel_funsProg_env_18 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_19 rfl rfl ?_
    refine restFun ml_hol_kernel_funsProg_env_20 rfl rfl ?_
    exact restNil
  refine restFun ml_hol_kernel_funsProg_env_21 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_22 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_23 rfl rfl ?_
  refine restLocal (b := ml_hol_kernel_funsProg_env_25) (c := candle_kernelProg_env_69)
    (t := { candle_init_state (ffi,po) with next_type_stamp := 45 }) ?_ ?_ rfl
  · refine restRec ml_hol_kernel_funsProg_env_24 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_25 rfl rfl ?_
    exact restNil
  refine restFun ml_hol_kernel_funsProg_env_26 rfl rfl ?_
  refine restLocal (b := ml_hol_kernel_funsProg_env_29) (c := candle_kernelProg_env_68)
    (t := { candle_init_state (ffi,po) with next_type_stamp := 45 }) ?_ ?_ rfl
  · refine restRec ml_hol_kernel_funsProg_env_27 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_28 rfl rfl ?_
    refine restFun ml_hol_kernel_funsProg_env_29 rfl rfl ?_
    exact restNil
  refine restFun ml_hol_kernel_funsProg_env_30 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_31 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_32 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_33 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_34 rfl rfl ?_
  refine restLocal (b := ml_hol_kernel_funsProg_env_41) (c := candle_kernelProg_env_67)
    (t := { candle_init_state (ffi,po) with next_type_stamp := 45 }) ?_ ?_ rfl
  · refine restRec ml_hol_kernel_funsProg_env_35 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_36 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_37 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_38 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_39 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_40 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_41 rfl rfl ?_
    exact restNil
  refine restFun ml_hol_kernel_funsProg_env_42 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_43 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_44 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_45 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_46 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_47 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_48 rfl rfl ?_
  refine restLocal (b := ml_hol_kernel_funsProg_env_49) (c := candle_kernelProg_env_66)
    (t := { candle_init_state (ffi,po) with next_type_stamp := 45 }) ?_ ?_ rfl
  · refine restFun ml_hol_kernel_funsProg_env_49 rfl rfl ?_
    exact restNil
  refine restFun ml_hol_kernel_funsProg_env_50 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_51 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_52 rfl rfl ?_
  refine restLocal (b := ml_hol_kernel_funsProg_env_64) (c := candle_kernelProg_env_65)
    (t := { candle_init_state (ffi,po) with next_type_stamp := 45 }) ?_ ?_ rfl
  · refine restRec ml_hol_kernel_funsProg_env_53 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_54 rfl rfl ?_
    refine restFun ml_hol_kernel_funsProg_env_55 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_56 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_57 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_58 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_59 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_60 rfl rfl ?_
    refine restFun ml_hol_kernel_funsProg_env_61 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_62 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_63 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_64 rfl rfl ?_
    exact restNil
  refine restFun ml_hol_kernel_funsProg_env_65 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_66 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_67 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_68 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_69 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_70 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_71 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_72 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_73 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_74 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_75 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_76 rfl rfl ?_
  refine restLocal (b := ml_hol_kernel_funsProg_env_83) (c := candle_kernelProg_env_64)
    (t := { candle_init_state (ffi,po) with next_type_stamp := 45 }) ?_ ?_ rfl
  · refine restVal (w := bool_ty_v) ml_hol_kernel_funsProg_env_77 (pureCast (pureCon2 rfl (pureLit _) (pureCon0 rfl)) ?_) rfl ?_
    · simp [bool_ty_v,holKernel.bool_ty,TYPE_v,LIST_v,STRING_v]
    refine restFun ml_hol_kernel_funsProg_env_78 rfl rfl ?_
    refine restVal (w := aty_v) ml_hol_kernel_funsProg_env_79 (pureCast (pureCon1 rfl (pureLit _)) ?_) rfl ?_
    · simp [aty_v,holKernel.aty,TYPE_v,STRING_v]
    refine restVal (w := bty_v) ml_hol_kernel_funsProg_env_80 (pureCast (pureCon1 rfl (pureLit _)) ?_) rfl ?_
    · simp [bty_v,holKernel.bty,TYPE_v,STRING_v]
    refine restRec ml_hol_kernel_funsProg_env_81 rfl rfl ?_
    refine restFun ml_hol_kernel_funsProg_env_82 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_83 rfl rfl ?_
    exact restNil
  refine restFun ml_hol_kernel_funsProg_env_84 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_85 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_86 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_87 rfl rfl ?_
  refine restLocal (b := ml_hol_kernel_funsProg_env_90) (c := candle_kernelProg_env_63)
    (t := { candle_init_state (ffi,po) with next_type_stamp := 45 }) ?_ ?_ rfl
  · refine restRec ml_hol_kernel_funsProg_env_88 rfl rfl ?_
    refine restFun ml_hol_kernel_funsProg_env_89 rfl rfl ?_
    refine restFun ml_hol_kernel_funsProg_env_90 rfl rfl ?_
    exact restNil
  refine restFun ml_hol_kernel_funsProg_env_91 rfl rfl ?_
  refine restLocal (b := ml_hol_kernel_funsProg_env_93) (c := candle_kernelProg_env_62)
    (t := { candle_init_state (ffi,po) with next_type_stamp := 45 }) ?_ ?_ rfl
  · refine restFun ml_hol_kernel_funsProg_env_92 rfl rfl ?_
    refine restFun ml_hol_kernel_funsProg_env_93 rfl rfl ?_
    exact restNil
  refine restFun ml_hol_kernel_funsProg_env_94 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_95 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_96 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_97 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_98 rfl rfl ?_
  refine restLocal (b := ml_hol_kernel_funsProg_env_99) (c := candle_kernelProg_env_61)
    (t := { candle_init_state (ffi,po) with next_type_stamp := 45 }) ?_ ?_ rfl
  · refine restRec ml_hol_kernel_funsProg_env_99 rfl rfl ?_
    exact restNil
  refine restFun ml_hol_kernel_funsProg_env_100 rfl rfl ?_
  refine restLocal (b := ml_hol_kernel_funsProg_env_103) (c := candle_kernelProg_env_60)
    (t := { candle_init_state (ffi,po) with next_type_stamp := 45 }) ?_ ?_ rfl
  · refine restFun ml_hol_kernel_funsProg_env_101 rfl rfl ?_
    refine restFun ml_hol_kernel_funsProg_env_102 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_103 rfl rfl ?_
    exact restNil
  refine restFun ml_hol_kernel_funsProg_env_104 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_105 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_106 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_107 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_108 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_109 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_110 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_111 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_112 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_113 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_114 rfl rfl ?_
  refine restLocal (b := ml_hol_kernel_funsProg_env_115) (c := candle_kernelProg_env_59)
    (t := { candle_init_state (ffi,po) with next_type_stamp := 45 }) ?_ ?_ rfl
  · refine restRec ml_hol_kernel_funsProg_env_115 rfl rfl ?_
    exact restNil
  refine restFun ml_hol_kernel_funsProg_env_116 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_117 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_118 rfl rfl ?_
  refine restLocal (b := candle_kernelProg_env_3) (c := candle_kernelProg_env_58)
    (t := { candle_init_state (ffi,po) with next_type_stamp := 45 }) ?_ ?_ rfl
  · refine restRec candle_kernelProg_env rfl rfl ?_
    refine restRec candle_kernelProg_env_0 rfl rfl ?_
    refine restFun candle_kernelProg_env_1 rfl rfl ?_
    refine restFun candle_kernelProg_env_2 rfl rfl ?_
    refine restFun candle_kernelProg_env_3 rfl rfl ?_
    exact restNil
  refine restFun candle_kernelProg_env_4 rfl rfl ?_
  refine restLocal (b := candle_kernelProg_env_55) (c := candle_kernelProg_env_57)
    (t := candle_init_state (ffi,po)) ?_ ?_ rfl
  · refine restRec candle_kernelProg_env_5 rfl rfl ?_
    refine restFun candle_kernelProg_env_6 rfl rfl ?_
    refine restFun candle_kernelProg_env_7 rfl rfl ?_
    refine restRec candle_kernelProg_env_8 rfl rfl ?_
    refine restRec candle_kernelProg_env_9 rfl rfl ?_
    refine restFun candle_kernelProg_env_10 rfl rfl ?_
    refine restType candle_kernelProg_env_11 rfl rfl ?_
    refine restType candle_kernelProg_env_12 rfl rfl ?_
    refine restType candle_kernelProg_env_13 rfl rfl ?_
    refine restRec candle_kernelProg_env_14 rfl rfl ?_
    refine restFun candle_kernelProg_env_15 rfl rfl ?_
    refine restFun candle_kernelProg_env_16 rfl rfl ?_
    refine restFun candle_kernelProg_env_17 rfl rfl ?_
    refine restFun candle_kernelProg_env_18 rfl rfl ?_
    refine restRec candle_kernelProg_env_19 rfl rfl ?_
    refine restType candle_kernelProg_env_20 rfl rfl ?_
    refine restRec candle_kernelProg_env_21 rfl rfl ?_
    refine restVal (w := compute_thms_v) candle_kernelProg_env_22 (thmsEval ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩) rfl ?_
    refine restFun candle_kernelProg_env_23 rfl rfl ?_
    refine restFun candle_kernelProg_env_24 rfl rfl ?_
    refine restFun candle_kernelProg_env_25 rfl rfl ?_
    refine restRec candle_kernelProg_env_26 rfl rfl ?_
    refine restRec candle_kernelProg_env_27 rfl rfl ?_
    refine restRec candle_kernelProg_env_28 rfl rfl ?_
    refine restRec candle_kernelProg_env_29 rfl rfl ?_
    refine restFun candle_kernelProg_env_30 rfl rfl ?_
    refine restFun candle_kernelProg_env_31 rfl rfl ?_
    refine restVal (w := compute_default_clock_v) candle_kernelProg_env_32 (pureCast (pureLit _) clockVal.symm) rfl ?_
    refine restRec candle_kernelProg_env_33 rfl rfl ?_
    refine restFun candle_kernelProg_env_34 rfl rfl ?_
    refine restFun candle_kernelProg_env_35 rfl rfl ?_
    refine restFun candle_kernelProg_env_36 rfl rfl ?_
    refine restFun candle_kernelProg_env_37 rfl rfl ?_
    refine restFun candle_kernelProg_env_38 rfl rfl ?_
    refine restVal (w := cv_t_v) candle_kernelProg_env_39 (pureCast (pureCon1 rfl (pureLit _)) cvtVal.symm) rfl ?_
    refine restVal (w := cv_f_v) candle_kernelProg_env_40 (pureCast (pureCon1 rfl (pureLit _)) cvfVal.symm) rfl ?_
    refine restFun candle_kernelProg_env_41 rfl rfl ?_
    refine restFun candle_kernelProg_env_42 rfl rfl ?_
    refine restFun candle_kernelProg_env_43 rfl rfl ?_
    refine restFun candle_kernelProg_env_44 rfl rfl ?_
    refine restFun candle_kernelProg_env_45 rfl rfl ?_
    refine restFun candle_kernelProg_env_46 rfl rfl ?_
    refine restFun candle_kernelProg_env_47 rfl rfl ?_
    refine restFun candle_kernelProg_env_48 rfl rfl ?_
    refine restType candle_kernelProg_env_49 rfl rfl ?_
    refine restRec candle_kernelProg_env_50 rfl rfl ?_
    refine restFun candle_kernelProg_env_51 rfl rfl ?_
    refine restFun candle_kernelProg_env_52 rfl rfl ?_
    refine restRec candle_kernelProg_env_53 rfl rfl ?_
    refine restFun candle_kernelProg_env_54 rfl rfl ?_
    refine restRec candle_kernelProg_env_55 rfl rfl ?_
    exact restNil
  refine restFun candle_kernelProg_env_56 rfl rfl ?_
  refine restFun candle_kernelProg_env_57 rfl rfl ?_
  exact restNil

end candle_kernelProg
