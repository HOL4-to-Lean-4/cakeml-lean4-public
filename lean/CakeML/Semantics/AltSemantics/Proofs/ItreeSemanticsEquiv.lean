import CakeML.Semantics.Namespace
import CakeML.Semantics.Ast
import CakeML.Semantics.Ffi.Ffi
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Semantics
import CakeML.Semantics.Proofs.EvaluateProps
import CakeML.Semantics.AltSemantics.SmallStep
import CakeML.Semantics.AltSemantics.Proofs.SmallStepProps
import CakeML.Semantics.Proofs.PrimSemEnv
import CakeML.Semantics.AltSemantics.ItreeSemantics
import CakeML.Semantics.AltSemantics.Proofs.ItreeSemanticsProps
import CakeML.Aux.M8PartB.LocalDeclarations

noncomputable section
open Classical
namespace itree_semanticsEquiv
open HOL semanticPrimitives itree_semantics

/- HOL4: THE (prim_sem_env ffi)
   The state component is inhabited for every HOL foreign state type. -/
scoped instance stateNonempty {φ : Type} [h : Nonempty φ] : Nonempty (state φ) := by
  obtain ⟨x⟩ := h
  exact ⟨{ clock := 0, refs := [], next_type_stamp := 0, next_exn_stamp := 0,
           ffi := ffi.initial_ffi_state (fun _ _ _ _ => .Oracle_final .FFI_failed) x,
           eval_state := none, ptr_eq_oracle := K (K False),
           eval_oracle := K (False, K (K (K 0))) }⟩

/- HOL4: Definition dstate_of_def:
  dstate_of (st :α semanticPrimitives$state) :dstate = <|
    refs := st.refs;
    next_type_stamp := st.next_type_stamp;
    next_exn_stamp := st.next_exn_stamp;
    eval_state := st.eval_state;
    ptr_eq_oracle := st.ptr_eq_oracle;
  |>
End -/
def dstate_of {α : Type} (st : state α) : dstate :=
  ⟨st.refs, st.next_type_stamp, st.next_exn_stamp, st.eval_state, st.ptr_eq_oracle⟩

/- HOL4: Definition itree_of_def:
  itree_of st env prog =
  interp env (Dstep (dstate_of st) (Decl (Dlocal [] prog)) [])
End -/
def itree_of {α : Type} (st : state α) (env : sem_env v) (prog : List ast.dec) :=
  interp env (.Dstep (dstate_of st) (.Decl (.Dlocal [] prog)) [])

/- HOL4: Overload itree_ffi = `` λst. (st.ffi.oracle,st.ffi.ffi_state)``; -/
abbrev itree_ffi {α : Type} (st : state α) := (st.ffi.oracle, st.ffi.ffi_state)

open ast ffi mlstring smallStepProps
open itree_semanticsProps hiding interp   -- the theorem `interp` of itree_semanticsProps; `interp` here is the function
open smallStep (decl_step decl_step_reln e_step Eabort Estuck Dabort)
open smallStep (Exp Val small_eval_dec empty_dec_env)
open primTypes (prim_sem_env)

/- HOL4: do_app st op vs = SOME (st',v) ⇔
  (∃a ty exn. op = Arith a ty ∧ EVERY (check_type ty) vs ∧ do_arith a ty vs = SOME (INL exn) ∧ st = st' ∧ Rraise exn = v) ∨
  (∃a ty res. op = Arith a ty ∧ EVERY (check_type ty) vs ∧ do_arith a ty vs = SOME (INR res) ∧ st = st' ∧ Rval res = v) ∨
  (∃a'' exn. op = UnsafeIndexArith a'' ∧ do_unsafe_index_arith st a'' vs = SOME (INL exn) ∧ st = st' ∧ Rraise exn = v) ∨
  (∃a'' res. op = UnsafeIndexArith a'' ∧ do_unsafe_index_arith st a'' vs = SOME (INR res) ∧ st = st' ∧ Rval res = v) ∨
  (∃test result.
     op = UnsafeIndexTest test ∧ do_unsafe_index_test st test vs = SOME result ∧ st = st' ∧ Rval (Boolv result) = v) ∨
  (∃ty1 ty2 v' exn.
     op = FromTo ty1 ty2 ∧ vs = [v'] ∧ check_type ty1 v' ∧ do_conversion v' ty1 ty2 = SOME (INL exn) ∧ st = st' ∧
     Rraise exn = v) ∨
  (∃ty1 ty2 v' res.
     op = FromTo ty1 ty2 ∧ vs = [v'] ∧ check_type ty1 v' ∧ do_conversion v' ty1 ty2 = SOME (INR res) ∧ st = st' ∧
     Rval res = v) ∨
  (∃v1 v2 b. op = Equality ∧ vs = [v1; v2] ∧ do_eq v1 v2 = Eq_val b ∧ st = st' ∧ Rval (Boolv b) = v) ∨
  (∃v1' v2' result.
     op = PolyCompare ∧ vs = [v1'; v2'] ∧ do_compare v1' v2' = Cmp_val result ∧ st = st' ∧
     Rval (Litv (IntLit result)) = v) ∨
  (∃test' test_ty v1'' v2'' b.
     op = Test test' test_ty ∧ vs = [v1''; v2''] ∧ do_test test' test_ty v1'' v2'' = Eq_val b ∧ st = st' ∧
     Rval (Boolv b) = v) ∨
  (∃v126 lnum v'.
     op = Opassign ∧ vs = [Loc v126 lnum; v'] ∧ store_assign lnum (Refv v') st = SOME st' ∧ v = Rval (Conv NONE [])) ∨
  (∃v''. op = Opref ∧ vs = [v''] ∧ (λ(s',n). SOME (s',Rval (Loc T n))) (store_alloc (Refv v'') st) = SOME (st',v)) ∨
  (∃v174 n v'. op = Opderef ∧ vs = [Loc v174 n] ∧ store_lookup n st = SOME (Refv v') ∧ st = st' ∧ Rval v' = v) ∨
  (∃w n'. op = Aw8alloc ∧ vs = [Litv (IntLit n'); Litv (Word8 w)] ∧ n' < 0 ∧ st = st' ∧ v = Rraise sub_exn_v) ∨
  (∃w n'.
     op = Aw8alloc ∧ vs = [Litv (IntLit n'); Litv (Word8 w)] ∧ ¬(n' < 0) ∧
     (λ(s',lnum). SOME (s',Rval (Loc T lnum))) (store_alloc (W8array (REPLICATE (Num (ABS n')) w)) st) = SOME (st',v)) ∨
  (∃v302 lnum' i ws.
     op = Aw8sub ∧ vs = [Loc v302 lnum'; Litv (IntLit i)] ∧ store_lookup lnum' st = SOME (W8array ws) ∧ i < 0 ∧
     st = st' ∧ v = Rraise sub_exn_v) ∨
  (∃v302 lnum' i ws.
     op = Aw8sub ∧ vs = [Loc v302 lnum'; Litv (IntLit i)] ∧ store_lookup lnum' st = SOME (W8array ws) ∧ ¬(i < 0) ∧
     Num (ABS i) ≥ LENGTH ws ∧ st = st' ∧ v = Rraise sub_exn_v) ∨
  (∃v302 lnum' i ws.
     op = Aw8sub ∧ vs = [Loc v302 lnum'; Litv (IntLit i)] ∧ store_lookup lnum' st = SOME (W8array ws) ∧ ¬(i < 0) ∧
     ¬(Num (ABS i) ≥ LENGTH ws) ∧ st = st' ∧ Rval (Litv (Word8 ws❲Num (ABS i)❳)) = v) ∨
  (∃v382 n'' ws.
     op = Aw8length ∧ vs = [Loc v382 n''] ∧ store_lookup n'' st = SOME (W8array ws) ∧ st = st' ∧
     Rval (Litv (IntLit (&LENGTH ws))) = v) ∨
  (∃v430 lnum'³' w' end start ws.
     op = Aw8ScanEq ∧ vs = [Litv (IntLit start); Litv (IntLit end); Litv (Word8 w'); Loc v430 lnum'³'] ∧
     store_lookup lnum'³' st = SOME (W8array ws) ∧ 0 ≤ start ∧ start ≤ &LENGTH ws ∧ 0 ≤ end ∧ end ≤ &LENGTH ws ∧
     st = st' ∧
     Rval
       (Litv
          (IntLit
             (&if Num end ≤ Num start then Num end
              else Num start + LENGTH (FST (SPLITP (λx. x = w') (DROP (Num start) (TAKE (Num end) ws))))))) = v) ∨
  (∃v430 lnum'³' w' end start ws.
     op = Aw8ScanEq ∧ vs = [Litv (IntLit start); Litv (IntLit end); Litv (Word8 w'); Loc v430 lnum'³'] ∧
     store_lookup lnum'³' st = SOME (W8array ws) ∧ ¬(0 ≤ start) ∧ st = st' ∧ v = Rraise sub_exn_v) ∨
  (∃v430 lnum'³' w' end start ws.
     op = Aw8ScanEq ∧ vs = [Litv (IntLit start); Litv (IntLit end); Litv (Word8 w'); Loc v430 lnum'³'] ∧
     store_lookup lnum'³' st = SOME (W8array ws) ∧ ¬(start ≤ &LENGTH ws) ∧ st = st' ∧ v = Rraise sub_exn_v) ∨
  (∃v430 lnum'³' w' end start ws.
     op = Aw8ScanEq ∧ vs = [Litv (IntLit start); Litv (IntLit end); Litv (Word8 w'); Loc v430 lnum'³'] ∧
     store_lookup lnum'³' st = SOME (W8array ws) ∧ ¬(0 ≤ end) ∧ st = st' ∧ v = Rraise sub_exn_v) ∨
  (∃v430 lnum'³' w' end start ws.
     op = Aw8ScanEq ∧ vs = [Litv (IntLit start); Litv (IntLit end); Litv (Word8 w'); Loc v430 lnum'³'] ∧
     store_lookup lnum'³' st = SOME (W8array ws) ∧ ¬(end ≤ &LENGTH ws) ∧ st = st' ∧ v = Rraise sub_exn_v) ∨
  (∃v598 lnum'⁴' w'' end' start' ws.
     op = Aw8ScanNeq ∧ vs = [Litv (IntLit start'); Litv (IntLit end'); Litv (Word8 w''); Loc v598 lnum'⁴'] ∧
     store_lookup lnum'⁴' st = SOME (W8array ws) ∧ 0 ≤ start' ∧ start' ≤ &LENGTH ws ∧ 0 ≤ end' ∧ end' ≤ &LENGTH ws ∧
     st = st' ∧
     Rval
       (Litv
          (IntLit
             (&if Num end' ≤ Num start' then Num end'
              else Num start' + LENGTH (FST (SPLITP (λx. x ≠ w'') (DROP (Num start') (TAKE (Num end') ws))))))) = v) ∨
  (∃v598 lnum'⁴' w'' end' start' ws.
     op = Aw8ScanNeq ∧ vs = [Litv (IntLit start'); Litv (IntLit end'); Litv (Word8 w''); Loc v598 lnum'⁴'] ∧
     store_lookup lnum'⁴' st = SOME (W8array ws) ∧ ¬(0 ≤ start') ∧ st = st' ∧ v = Rraise sub_exn_v) ∨
  (∃v598 lnum'⁴' w'' end' start' ws.
     op = Aw8ScanNeq ∧ vs = [Litv (IntLit start'); Litv (IntLit end'); Litv (Word8 w''); Loc v598 lnum'⁴'] ∧
     store_lookup lnum'⁴' st = SOME (W8array ws) ∧ ¬(start' ≤ &LENGTH ws) ∧ st = st' ∧ v = Rraise sub_exn_v) ∨
  (∃v598 lnum'⁴' w'' end' start' ws.
     op = Aw8ScanNeq ∧ vs = [Litv (IntLit start'); Litv (IntLit end'); Litv (Word8 w''); Loc v598 lnum'⁴'] ∧
     store_lookup lnum'⁴' st = SOME (W8array ws) ∧ ¬(0 ≤ end') ∧ st = st' ∧ v = Rraise sub_exn_v) ∨
  (∃v598 lnum'⁴' w'' end' start' ws.
     op = Aw8ScanNeq ∧ vs = [Litv (IntLit start'); Litv (IntLit end'); Litv (Word8 w''); Loc v598 lnum'⁴'] ∧
     store_lookup lnum'⁴' st = SOME (W8array ws) ∧ ¬(end' ≤ &LENGTH ws) ∧ st = st' ∧ v = Rraise sub_exn_v) ∨
  (∃v754 lnum'⁵' w'³' i'' ws.
     op = Aw8update ∧ vs = [Loc v754 lnum'⁵'; Litv (IntLit i''); Litv (Word8 w'³')] ∧
     store_lookup lnum'⁵' st = SOME (W8array ws) ∧ i'' < 0 ∧ st = st' ∧ v = Rraise sub_exn_v) ∨
  (∃v754 lnum'⁵' w'³' i'' ws.
     op = Aw8update ∧ vs = [Loc v754 lnum'⁵'; Litv (IntLit i''); Litv (Word8 w'³')] ∧
     store_lookup lnum'⁵' st = SOME (W8array ws) ∧ ¬(i'' < 0) ∧ Num (ABS i'') ≥ LENGTH ws ∧ st = st' ∧
     v = Rraise sub_exn_v) ∨
  (∃v754 lnum'⁵' w'³' i'' ws.
     op = Aw8update ∧ vs = [Loc v754 lnum'⁵'; Litv (IntLit i''); Litv (Word8 w'³')] ∧
     store_lookup lnum'⁵' st = SOME (W8array ws) ∧ ¬(i'' < 0) ∧ ¬(Num (ABS i'') ≥ LENGTH ws) ∧
     store_assign lnum'⁵' (W8array ws❲Num (ABS i'') ↦ w'³'❳) st = SOME st' ∧ v = Rval (Conv NONE [])) ∨
  (∃v878 lnum'⁷' i'⁴' ws.
     op = Aw8subBit ∧ vs = [Loc v878 lnum'⁷'; Litv (IntLit i'⁴')] ∧ store_lookup lnum'⁷' st = SOME (W8array ws) ∧
     0 ≤ i'⁴' ∧ i'⁴' < &(8 * LENGTH ws) ∧ st = st' ∧ Rval (Boolv (ws❲Num i'⁴' DIV 8❳ ' (Num i'⁴' MOD 8))) = v) ∨
  (∃v878 lnum'⁷' i'⁴' ws.
     op = Aw8subBit ∧ vs = [Loc v878 lnum'⁷'; Litv (IntLit i'⁴')] ∧ store_lookup lnum'⁷' st = SOME (W8array ws) ∧
     ¬(0 ≤ i'⁴') ∧ st = st' ∧ v = Rraise sub_exn_v) ∨
  (∃v878 lnum'⁷' i'⁴' ws.
     op = Aw8subBit ∧ vs = [Loc v878 lnum'⁷'; Litv (IntLit i'⁴')] ∧ store_lookup lnum'⁷' st = SOME (W8array ws) ∧
     ¬(i'⁴' < &(8 * LENGTH ws)) ∧ st = st' ∧ v = Rraise sub_exn_v) ∨
  (∃v958 lnum'⁸' i'⁵' ws.
     op = Aw8updateBit ∧ vs = [Loc v958 lnum'⁸'; Litv (IntLit i'⁵'); Boolv T] ∧
     store_lookup lnum'⁸' st = SOME (W8array ws) ∧ 0 ≤ i'⁵' ∧ i'⁵' < &(8 * LENGTH ws) ∧
     store_assign lnum'⁸' (W8array ws❲Num i'⁵' DIV 8 ↦ (Num i'⁵' MOD 8 :+ T) ws❲Num i'⁵' DIV 8❳❳) st = SOME st' ∧
     v = Rval (Conv NONE [])) ∨
  (∃v958 lnum'⁸' i'⁵' ws.
     op = Aw8updateBit ∧ vs = [Loc v958 lnum'⁸'; Litv (IntLit i'⁵'); Boolv T] ∧
     store_lookup lnum'⁸' st = SOME (W8array ws) ∧ ¬(0 ≤ i'⁵') ∧ st = st' ∧ v = Rraise sub_exn_v) ∨
  (∃v958 lnum'⁸' i'⁵' ws.
     op = Aw8updateBit ∧ vs = [Loc v958 lnum'⁸'; Litv (IntLit i'⁵'); Boolv T] ∧
     store_lookup lnum'⁸' st = SOME (W8array ws) ∧ ¬(i'⁵' < &(8 * LENGTH ws)) ∧ st = st' ∧ v = Rraise sub_exn_v) ∨
  (∃v958 lnum'⁸' i'⁵' ws.
     op = Aw8updateBit ∧ vs = [Loc v958 lnum'⁸'; Litv (IntLit i'⁵'); Boolv F] ∧
     store_lookup lnum'⁸' st = SOME (W8array ws) ∧ 0 ≤ i'⁵' ∧ i'⁵' < &(8 * LENGTH ws) ∧
     store_assign lnum'⁸' (W8array ws❲Num i'⁵' DIV 8 ↦ (Num i'⁵' MOD 8 :+ F) ws❲Num i'⁵' DIV 8❳❳) st = SOME st' ∧
     v = Rval (Conv NONE [])) ∨
  (∃v958 lnum'⁸' i'⁵' ws.
     op = Aw8updateBit ∧ vs = [Loc v958 lnum'⁸'; Litv (IntLit i'⁵'); Boolv F] ∧
     store_lookup lnum'⁸' st = SOME (W8array ws) ∧ ¬(0 ≤ i'⁵') ∧ st = st' ∧ v = Rraise sub_exn_v) ∨
  (∃v958 lnum'⁸' i'⁵' ws.
     op = Aw8updateBit ∧ vs = [Loc v958 lnum'⁸'; Litv (IntLit i'⁵'); Boolv F] ∧
     store_lookup lnum'⁸' st = SOME (W8array ws) ∧ ¬(i'⁵' < &(8 * LENGTH ws)) ∧ st = st' ∧ v = Rraise sub_exn_v) ∨
  (∃len off str.
     op = CopyStrStr ∧ vs = [Litv (StrLit str); Litv (IntLit off); Litv (IntLit len)] ∧ st = st' ∧
     copy_array (explode str,off) len NONE = NONE ∧ v = Rraise sub_exn_v) ∨
  (∃len off str cs.
     op = CopyStrStr ∧ vs = [Litv (StrLit str); Litv (IntLit off); Litv (IntLit len)] ∧ st = st' ∧
     copy_array (explode str,off) len NONE = SOME cs ∧ Rval (Litv (StrLit (implode cs))) = v) ∨
  (∃v1190 dst dstoff len' off' str' ws.
     op = CopyStrAw8 ∧
     vs = [Litv (StrLit str'); Litv (IntLit off'); Litv (IntLit len'); Loc v1190 dst; Litv (IntLit dstoff)] ∧
     store_lookup dst st = SOME (W8array ws) ∧
     copy_array (explode str',off') len' (SOME (ws_to_chars ws,dstoff)) = NONE ∧ st = st' ∧ v = Rraise sub_exn_v) ∨
  (∃v1190 dst dstoff len' off' str' ws cs.
     op = CopyStrAw8 ∧
     vs = [Litv (StrLit str'); Litv (IntLit off'); Litv (IntLit len'); Loc v1190 dst; Litv (IntLit dstoff)] ∧
     store_lookup dst st = SOME (W8array ws) ∧
     copy_array (explode str',off') len' (SOME (ws_to_chars ws,dstoff)) = SOME cs ∧
     store_assign dst (W8array (chars_to_ws cs)) st = SOME st' ∧ v = Rval (Conv NONE [])) ∨
  (∃v1390 src len'' off'' ws.
     op = CopyAw8Str ∧ vs = [Loc v1390 src; Litv (IntLit off''); Litv (IntLit len'')] ∧
     store_lookup src st = SOME (W8array ws) ∧ st = st' ∧ copy_array (ws,off'') len'' NONE = NONE ∧ v = Rraise sub_exn_v) ∨
  (∃v1390 src len'' off'' ws ws'.
     op = CopyAw8Str ∧ vs = [Loc v1390 src; Litv (IntLit off''); Litv (IntLit len'')] ∧
     store_lookup src st = SOME (W8array ws) ∧ st = st' ∧ copy_array (ws,off'') len'' NONE = SOME ws' ∧
     Rval (Litv (StrLit (implode (ws_to_chars ws')))) = v) ∨
  (∃v1514 src' v1554 dst' dstoff' len'³' off'³' ws ds.
     op = CopyAw8Aw8 ∧
     vs = [Loc v1514 src'; Litv (IntLit off'³'); Litv (IntLit len'³'); Loc v1554 dst'; Litv (IntLit dstoff')] ∧
     store_lookup src' st = SOME (W8array ws) ∧ store_lookup dst' st = SOME (W8array ds) ∧
     copy_array (ws,off'³') len'³' (SOME (ds,dstoff')) = NONE ∧ st = st' ∧ v = Rraise sub_exn_v) ∨
  (∃v1514 src' v1554 dst' dstoff' len'³' off'³' ws ds ws'.
     op = CopyAw8Aw8 ∧
     vs = [Loc v1514 src'; Litv (IntLit off'³'); Litv (IntLit len'³'); Loc v1554 dst'; Litv (IntLit dstoff')] ∧
     store_lookup src' st = SOME (W8array ws) ∧ store_lookup dst' st = SOME (W8array ds) ∧
     copy_array (ws,off'³') len'³' (SOME (ds,dstoff')) = SOME ws' ∧ store_assign dst' (W8array ws') st = SOME st' ∧
     v = Rval (Conv NONE [])) ∨
  (∃len'⁴' off'⁴' vs'.
     op = CopyVecVec ∧ vs = [Vectorv vs'; Litv (IntLit off'⁴'); Litv (IntLit len'⁴')] ∧ st = st' ∧
     copy_array (vs',off'⁴') len'⁴' NONE = NONE ∧ v = Rraise sub_exn_v) ∨
  (∃len'⁴' off'⁴' vs' cs.
     op = CopyVecVec ∧ vs = [Vectorv vs'; Litv (IntLit off'⁴'); Litv (IntLit len'⁴')] ∧ st = st' ∧
     copy_array (vs',off'⁴') len'⁴' NONE = SOME cs ∧ Rval (Vectorv cs) = v) ∨
  (∃v1850 dst'' dstoff'' len'⁵' off'⁵' vs'' ws.
     op = CopyVecArr ∧
     vs = [Vectorv vs''; Litv (IntLit off'⁵'); Litv (IntLit len'⁵'); Loc v1850 dst''; Litv (IntLit dstoff'')] ∧
     store_lookup dst'' st = SOME (Varray ws) ∧ copy_array (vs'',off'⁵') len'⁵' (SOME (ws,dstoff'')) = NONE ∧ st = st' ∧
     v = Rraise sub_exn_v) ∨
  (∃v1850 dst'' dstoff'' len'⁵' off'⁵' vs'' ws cs.
     op = CopyVecArr ∧
     vs = [Vectorv vs''; Litv (IntLit off'⁵'); Litv (IntLit len'⁵'); Loc v1850 dst''; Litv (IntLit dstoff'')] ∧
     store_lookup dst'' st = SOME (Varray ws) ∧ copy_array (vs'',off'⁵') len'⁵' (SOME (ws,dstoff'')) = SOME cs ∧
     store_assign dst'' (Varray cs) st = SOME st' ∧ v = Rval (Conv NONE [])) ∨
  (∃v2038 src'' len'⁶' off'⁶' ws.
     op = CopyArrVec ∧ vs = [Loc v2038 src''; Litv (IntLit off'⁶'); Litv (IntLit len'⁶')] ∧
     store_lookup src'' st = SOME (Varray ws) ∧ st = st' ∧ copy_array (ws,off'⁶') len'⁶' NONE = NONE ∧
     v = Rraise sub_exn_v) ∨
  (∃v2038 src'' len'⁶' off'⁶' ws ws'.
     op = CopyArrVec ∧ vs = [Loc v2038 src''; Litv (IntLit off'⁶'); Litv (IntLit len'⁶')] ∧
     store_lookup src'' st = SOME (Varray ws) ∧ st = st' ∧ copy_array (ws,off'⁶') len'⁶' NONE = SOME ws' ∧
     Rval (Vectorv ws') = v) ∨
  (∃v2162 src'³' v2202 dst'³' dstoff'³' len'⁷' off'⁷' ws ds.
     op = CopyArrArr ∧
     vs = [Loc v2162 src'³'; Litv (IntLit off'⁷'); Litv (IntLit len'⁷'); Loc v2202 dst'³'; Litv (IntLit dstoff'³')] ∧
     store_lookup src'³' st = SOME (Varray ws) ∧ store_lookup dst'³' st = SOME (Varray ds) ∧
     copy_array (ws,off'⁷') len'⁷' (SOME (ds,dstoff'³')) = NONE ∧ st = st' ∧ v = Rraise sub_exn_v) ∨
  (∃v2162 src'³' v2202 dst'³' dstoff'³' len'⁷' off'⁷' ws ds ws'.
     op = CopyArrArr ∧
     vs = [Loc v2162 src'³'; Litv (IntLit off'⁷'); Litv (IntLit len'⁷'); Loc v2202 dst'³'; Litv (IntLit dstoff'³')] ∧
     store_lookup src'³' st = SOME (Varray ws) ∧ store_lookup dst'³' st = SOME (Varray ds) ∧
     copy_array (ws,off'⁷') len'⁷' (SOME (ds,dstoff'³')) = SOME ws' ∧ store_assign dst'³' (Varray ws') st = SOME st' ∧
     v = Rval (Conv NONE [])) ∨
  (∃v2362 dst'⁴' str_arg bs new_bs.
     op = XorAw8Str_unsafe ∧ vs = [Loc v2362 dst'⁴'; Litv (StrLit str_arg)] ∧
     store_lookup dst'⁴' st = SOME (W8array bs) ∧ xor_bytes (MAP (n2w ∘ ORD) (explode str_arg)) bs = SOME new_bs ∧
     store_assign dst'⁴' (W8array new_bs) st = SOME st' ∧ v = Rval (Conv NONE [])) ∨
  (∃v'⁵' ls.
     op = Implode ∧ vs = [v'⁵'] ∧ v_to_char_list v'⁵' = SOME ls ∧ st = st' ∧ Rval (Litv (StrLit (implode ls))) = v) ∨
  (∃str.
     op = Explode ∧ vs = [Litv (StrLit str)] ∧ st = st' ∧ Rval (list_to_v (MAP (λc. Litv (Char c)) (explode str))) = v) ∨
  (∃i'⁸' str''.
     op = Strsub ∧ vs = [Litv (StrLit str''); Litv (IntLit i'⁸')] ∧ i'⁸' < 0 ∧ st = st' ∧ v = Rraise sub_exn_v) ∨
  (∃i'⁸' str''.
     op = Strsub ∧ vs = [Litv (StrLit str''); Litv (IntLit i'⁸')] ∧ ¬(i'⁸' < 0) ∧ Num (ABS i'⁸') ≥ strlen str'' ∧
     st = st' ∧ v = Rraise sub_exn_v) ∨
  (∃i'⁸' str''.
     op = Strsub ∧ vs = [Litv (StrLit str''); Litv (IntLit i'⁸')] ∧ ¬(i'⁸' < 0) ∧ ¬(Num (ABS i'⁸') ≥ strlen str'') ∧
     st = st' ∧ Rval (Litv (Char (explode str'')❲Num (ABS i'⁸')❳)) = v) ∨
  (∃str'⁶'. op = Strlen ∧ vs = [Litv (StrLit str'⁶')] ∧ st = st' ∧ Rval (Litv (IntLit (&strlen str'⁶'))) = v) ∨
  (∃str'⁴' c end'' start''.
     op = StrScanEq ∧ vs = [Litv (IntLit start''); Litv (IntLit end''); Litv (Char c); Litv (StrLit str'⁴')] ∧
     0 ≤ start'' ∧ start'' ≤ &strlen str'⁴' ∧ 0 ≤ end'' ∧ end'' ≤ &strlen str'⁴' ∧ st = st' ∧
     Rval (Litv (IntLit (&scan_eq (Num start'') (Num end'') c str'⁴'))) = v) ∨
  (∃str'⁴' c end'' start''.
     op = StrScanEq ∧ vs = [Litv (IntLit start''); Litv (IntLit end''); Litv (Char c); Litv (StrLit str'⁴')] ∧
     ¬(0 ≤ start'') ∧ st = st' ∧ v = Rraise sub_exn_v) ∨
  (∃str'⁴' c end'' start''.
     op = StrScanEq ∧ vs = [Litv (IntLit start''); Litv (IntLit end''); Litv (Char c); Litv (StrLit str'⁴')] ∧
     ¬(start'' ≤ &strlen str'⁴') ∧ st = st' ∧ v = Rraise sub_exn_v) ∨
  (∃str'⁴' c end'' start''.
     op = StrScanEq ∧ vs = [Litv (IntLit start''); Litv (IntLit end''); Litv (Char c); Litv (StrLit str'⁴')] ∧
     ¬(0 ≤ end'') ∧ st = st' ∧ v = Rraise sub_exn_v) ∨
  (∃str'⁴' c end'' start''.
     op = StrScanEq ∧ vs = [Litv (IntLit start''); Litv (IntLit end''); Litv (Char c); Litv (StrLit str'⁴')] ∧
     ¬(end'' ≤ &strlen str'⁴') ∧ st = st' ∧ v = Rraise sub_exn_v) ∨
  (∃str'⁵' c' end'³' start'³'.
     op = StrScanNeq ∧ vs = [Litv (IntLit start'³'); Litv (IntLit end'³'); Litv (Char c'); Litv (StrLit str'⁵')] ∧
     0 ≤ start'³' ∧ start'³' ≤ &strlen str'⁵' ∧ 0 ≤ end'³' ∧ end'³' ≤ &strlen str'⁵' ∧ st = st' ∧
     Rval (Litv (IntLit (&scan_neq (Num start'³') (Num end'³') c' str'⁵'))) = v) ∨
  (∃str'⁵' c' end'³' start'³'.
     op = StrScanNeq ∧ vs = [Litv (IntLit start'³'); Litv (IntLit end'³'); Litv (Char c'); Litv (StrLit str'⁵')] ∧
     ¬(0 ≤ start'³') ∧ st = st' ∧ v = Rraise sub_exn_v) ∨
  (∃str'⁵' c' end'³' start'³'.
     op = StrScanNeq ∧ vs = [Litv (IntLit start'³'); Litv (IntLit end'³'); Litv (Char c'); Litv (StrLit str'⁵')] ∧
     ¬(start'³' ≤ &strlen str'⁵') ∧ st = st' ∧ v = Rraise sub_exn_v) ∨
  (∃str'⁵' c' end'³' start'³'.
     op = StrScanNeq ∧ vs = [Litv (IntLit start'³'); Litv (IntLit end'³'); Litv (Char c'); Litv (StrLit str'⁵')] ∧
     ¬(0 ≤ end'³') ∧ st = st' ∧ v = Rraise sub_exn_v) ∨
  (∃str'⁵' c' end'³' start'³'.
     op = StrScanNeq ∧ vs = [Litv (IntLit start'³'); Litv (IntLit end'³'); Litv (Char c'); Litv (StrLit str'⁵')] ∧
     ¬(end'³' ≤ &strlen str'⁵') ∧ st = st' ∧ v = Rraise sub_exn_v) ∨
  (∃v'⁶' vs' str.
     op = Strcat ∧ vs = [v'⁶'] ∧ v_to_list v'⁶' = SOME vs' ∧ vs_to_string vs' = SOME str ∧ st = st' ∧
     Rval (Litv (StrLit str)) = v) ∨
  (∃v'⁷' vs'. op = VfromList ∧ vs = [v'⁷'] ∧ v_to_list v'⁷' = SOME vs' ∧ st = st' ∧ Rval (Vectorv vs') = v) ∨
  (∃i'¹⁰' vs'³'. op = Vsub ∧ vs = [Vectorv vs'³'; Litv (IntLit i'¹⁰')] ∧ i'¹⁰' < 0 ∧ st = st' ∧ v = Rraise sub_exn_v) ∨
  (∃i'¹⁰' vs'³'.
     op = Vsub ∧ vs = [Vectorv vs'³'; Litv (IntLit i'¹⁰')] ∧ ¬(i'¹⁰' < 0) ∧ Num (ABS i'¹⁰') ≥ LENGTH vs'³' ∧ st = st' ∧
     v = Rraise sub_exn_v) ∨
  (∃i'¹⁰' vs'³'.
     op = Vsub ∧ vs = [Vectorv vs'³'; Litv (IntLit i'¹⁰')] ∧ ¬(i'¹⁰' < 0) ∧ ¬(Num (ABS i'¹⁰') ≥ LENGTH vs'³') ∧
     st = st' ∧ Rval vs'³'❲Num (ABS i'¹⁰')❳ = v) ∨
  (∃vs'⁵'. op = Vlength ∧ vs = [Vectorv vs'⁵'] ∧ st = st' ∧ Rval (Litv (IntLit (&LENGTH vs'⁵'))) = v) ∨
  (∃v'⁸' n'³'. op = Aalloc ∧ vs = [Litv (IntLit n'³'); v'⁸'] ∧ n'³' < 0 ∧ st = st' ∧ v = Rraise sub_exn_v) ∨
  (∃v'⁸' n'³'.
     op = Aalloc ∧ vs = [Litv (IntLit n'³'); v'⁸'] ∧ ¬(n'³' < 0) ∧
     (λ(s',lnum). SOME (s',Rval (Loc T lnum))) (store_alloc (Varray (REPLICATE (Num (ABS n'³')) v'⁸')) st) =
     SOME (st',v)) ∨
  op = AallocEmpty ∧ vs = [Conv NONE []] ∧
  (λ(s',lnum). SOME (s',Rval (Loc T lnum))) (store_alloc (Varray []) st) = SOME (st',v) ∨
  op = AallocFixed ∧ (λ(s',lnum). SOME (s',Rval (Loc T lnum))) (store_alloc (Varray vs) st) = SOME (st',v) ∨
  (∃v3184 lnum'¹¹' i'¹²' vs'.
     op = Asub ∧ vs = [Loc v3184 lnum'¹¹'; Litv (IntLit i'¹²')] ∧ store_lookup lnum'¹¹' st = SOME (Varray vs') ∧
     i'¹²' < 0 ∧ st = st' ∧ v = Rraise sub_exn_v) ∨
  (∃v3184 lnum'¹¹' i'¹²' vs'.
     op = Asub ∧ vs = [Loc v3184 lnum'¹¹'; Litv (IntLit i'¹²')] ∧ store_lookup lnum'¹¹' st = SOME (Varray vs') ∧
     ¬(i'¹²' < 0) ∧ Num (ABS i'¹²') ≥ LENGTH vs' ∧ st = st' ∧ v = Rraise sub_exn_v) ∨
  (∃v3184 lnum'¹¹' i'¹²' vs'.
     op = Asub ∧ vs = [Loc v3184 lnum'¹¹'; Litv (IntLit i'¹²')] ∧ store_lookup lnum'¹¹' st = SOME (Varray vs') ∧
     ¬(i'¹²' < 0) ∧ ¬(Num (ABS i'¹²') ≥ LENGTH vs') ∧ st = st' ∧ Rval vs'❲Num (ABS i'¹²')❳ = v) ∨
  (∃v3264 n'⁴' ws.
     op = Alength ∧ vs = [Loc v3264 n'⁴'] ∧ store_lookup n'⁴' st = SOME (Varray ws) ∧ st = st' ∧
     Rval (Litv (IntLit (&LENGTH ws))) = v) ∨
  (∃v3300 lnum'¹³' v'⁹' i'¹⁴' vs'.
     op = Aupdate ∧ vs = [Loc v3300 lnum'¹³'; Litv (IntLit i'¹⁴'); v'⁹'] ∧
     store_lookup lnum'¹³' st = SOME (Varray vs') ∧ i'¹⁴' < 0 ∧ st = st' ∧ v = Rraise sub_exn_v) ∨
  (∃v3300 lnum'¹³' v'⁹' i'¹⁴' vs'.
     op = Aupdate ∧ vs = [Loc v3300 lnum'¹³'; Litv (IntLit i'¹⁴'); v'⁹'] ∧
     store_lookup lnum'¹³' st = SOME (Varray vs') ∧ ¬(i'¹⁴' < 0) ∧ Num (ABS i'¹⁴') ≥ LENGTH vs' ∧ st = st' ∧
     v = Rraise sub_exn_v) ∨
  (∃v3300 lnum'¹³' v'⁹' i'¹⁴' vs'.
     op = Aupdate ∧ vs = [Loc v3300 lnum'¹³'; Litv (IntLit i'¹⁴'); v'⁹'] ∧
     store_lookup lnum'¹³' st = SOME (Varray vs') ∧ ¬(i'¹⁴' < 0) ∧ ¬(Num (ABS i'¹⁴') ≥ LENGTH vs') ∧
     store_assign lnum'¹³' (Varray vs'❲Num (ABS i'¹⁴') ↦ v'⁹'❳) st = SOME st' ∧ v = Rval (Conv NONE [])) ∨
  (∃i'⁹' str'³'.
     op = Strsub_unsafe ∧ vs = [Litv (StrLit str'³'); Litv (IntLit i'⁹')] ∧ 0 ≤ i'⁹' ∧ Num i'⁹' < strlen str'³' ∧
     st = st' ∧ Rval (Litv (Char (explode str'³')❲Num i'⁹'❳)) = v) ∨
  (∃i'¹¹' vs'⁴'.
     op = Vsub_unsafe ∧ vs = [Vectorv vs'⁴'; Litv (IntLit i'¹¹')] ∧ 0 ≤ i'¹¹' ∧ Num i'¹¹' < LENGTH vs'⁴' ∧ st = st' ∧
     Rval vs'⁴'❲Num i'¹¹'❳ = v) ∨
  (∃v3556 lnum'¹²' i'¹³' vs'.
     op = Asub_unsafe ∧ vs = [Loc v3556 lnum'¹²'; Litv (IntLit i'¹³')] ∧ store_lookup lnum'¹²' st = SOME (Varray vs') ∧
     ¬(i'¹³' < 0) ∧ ¬(Num (ABS i'¹³') ≥ LENGTH vs') ∧ st = st' ∧ Rval vs'❲Num (ABS i'¹³')❳ = v) ∨
  (∃v3636 lnum'¹⁴' v'¹⁰' i'¹⁵' vs'.
     op = Aupdate_unsafe ∧ vs = [Loc v3636 lnum'¹⁴'; Litv (IntLit i'¹⁵'); v'¹⁰'] ∧
     store_lookup lnum'¹⁴' st = SOME (Varray vs') ∧ ¬(i'¹⁵' < 0) ∧ ¬(Num (ABS i'¹⁵') ≥ LENGTH vs') ∧
     store_assign lnum'¹⁴' (Varray vs'❲Num (ABS i'¹⁵') ↦ v'¹⁰'❳) st = SOME st' ∧ v = Rval (Conv NONE [])) ∨
  (∃v3720 lnum'' i' ws.
     op = Aw8sub_unsafe ∧ vs = [Loc v3720 lnum''; Litv (IntLit i')] ∧ store_lookup lnum'' st = SOME (W8array ws) ∧
     ¬(i' < 0) ∧ ¬(Num (ABS i') ≥ LENGTH ws) ∧ st = st' ∧ Rval (Litv (Word8 ws❲Num (ABS i')❳)) = v) ∨
  (∃v3800 lnum'⁶' w'⁴' i'³' ws.
     op = Aw8update_unsafe ∧ vs = [Loc v3800 lnum'⁶'; Litv (IntLit i'³'); Litv (Word8 w'⁴')] ∧
     store_lookup lnum'⁶' st = SOME (W8array ws) ∧ ¬(i'³' < 0) ∧ ¬(Num (ABS i'³') ≥ LENGTH ws) ∧
     store_assign lnum'⁶' (W8array ws❲Num (ABS i'³') ↦ w'⁴'❳) st = SOME st' ∧ v = Rval (Conv NONE [])) ∨
  (∃v3924 lnum'⁹' i'⁶' ws.
     op = Aw8subBit_unsafe ∧ vs = [Loc v3924 lnum'⁹'; Litv (IntLit i'⁶')] ∧
     store_lookup lnum'⁹' st = SOME (W8array ws) ∧ 0 ≤ i'⁶' ∧ i'⁶' < &(8 * LENGTH ws) ∧ st = st' ∧
     Rval (Boolv (ws❲Num i'⁶' DIV 8❳ ' (Num i'⁶' MOD 8))) = v) ∨
  (∃v4004 lnum'¹⁰' i'⁷' ws.
     op = Aw8updateBit_unsafe ∧ vs = [Loc v4004 lnum'¹⁰'; Litv (IntLit i'⁷'); Boolv T] ∧
     store_lookup lnum'¹⁰' st = SOME (W8array ws) ∧ 0 ≤ i'⁷' ∧ i'⁷' < &(8 * LENGTH ws) ∧
     store_assign lnum'¹⁰' (W8array ws❲Num i'⁷' DIV 8 ↦ (Num i'⁷' MOD 8 :+ T) ws❲Num i'⁷' DIV 8❳❳) st = SOME st' ∧
     v = Rval (Conv NONE [])) ∨
  (∃v4004 lnum'¹⁰' i'⁷' ws.
     op = Aw8updateBit_unsafe ∧ vs = [Loc v4004 lnum'¹⁰'; Litv (IntLit i'⁷'); Boolv F] ∧
     store_lookup lnum'¹⁰' st = SOME (W8array ws) ∧ 0 ≤ i'⁷' ∧ i'⁷' < &(8 * LENGTH ws) ∧
     store_assign lnum'¹⁰' (W8array ws❲Num i'⁷' DIV 8 ↦ (Num i'⁷' MOD 8 :+ F) ws❲Num i'⁷' DIV 8❳❳) st = SOME st' ∧
     v = Rval (Conv NONE [])) ∨ (∃th_op. op = ThunkOp th_op ∧ thunk_op st th_op vs = SOME (st',v)) ∨
  (∃x1 x2 xs ys.
     op = ListAppend ∧ vs = [x1; x2] ∧ v_to_list x1 = SOME xs ∧ v_to_list x2 = SOME ys ∧ st = st' ∧
     Rval (list_to_v (xs ++ ys)) = v) ∨
  (∃j i'¹⁶'. op = ConfigGC ∧ vs = [Litv (IntLit i'¹⁶'); Litv (IntLit j)] ∧ st = st' ∧ v = Rval (Conv NONE [])) ∨
  (∃gen' id'. op = Env_id ∧ vs = [Conv NONE [gen'; id']] ∧ st = st' ∧ Rval (Conv NONE [gen'; id']) = v) ∨
  ∃env gen id. op = Env_id ∧ vs = [Env env (gen,id)] ∧ st = st' ∧ Rval (Conv NONE [nat_to_v gen; nat_to_v id]) = v -/
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem do_app_cases :
    ∀ st op vs st' v,
      itree_semantics.do_app st op vs = some (st',v) ↔
      (∃ a ty exn, op = Arith a ty ∧ EVERY (check_type ty) vs ∧ do_arith a ty vs = some (Sum.inl exn) ∧ st = st' ∧ itree_semantics.Rraise exn = v) ∨
      (∃ a ty res, op = Arith a ty ∧ EVERY (check_type ty) vs ∧ do_arith a ty vs = some (Sum.inr res) ∧ st = st' ∧ itree_semantics.Rval res = v) ∨
      (∃ a'' exn, op = UnsafeIndexArith a'' ∧ do_unsafe_index_arith st a'' vs = some (Sum.inl exn) ∧ st = st' ∧ itree_semantics.Rraise exn = v) ∨
      (∃ a'' res, op = UnsafeIndexArith a'' ∧ do_unsafe_index_arith st a'' vs = some (Sum.inr res) ∧ st = st' ∧ itree_semantics.Rval res = v) ∨
      (∃ test result,
         op = UnsafeIndexTest test ∧ do_unsafe_index_test st test vs = some result ∧ st = st' ∧ itree_semantics.Rval (Boolv result) = v) ∨
      (∃ ty1 ty2 v' exn,
         op = FromTo ty1 ty2 ∧ vs = [v'] ∧ check_type ty1 v' ∧ do_conversion v' ty1 ty2 = some (Sum.inl exn) ∧ st = st' ∧
         itree_semantics.Rraise exn = v) ∨
      (∃ ty1 ty2 v' res,
         op = FromTo ty1 ty2 ∧ vs = [v'] ∧ check_type ty1 v' ∧ do_conversion v' ty1 ty2 = some (Sum.inr res) ∧ st = st' ∧
         itree_semantics.Rval res = v) ∨
      (∃ v1 v2 b, op = Equality ∧ vs = [v1, v2] ∧ do_eq v1 v2 = Eq_val b ∧ st = st' ∧ itree_semantics.Rval (Boolv b) = v) ∨
      (∃ v1' v2' result,
         op = PolyCompare ∧ vs = [v1', v2'] ∧ do_compare v1' v2' = Cmp_val result ∧ st = st' ∧
         itree_semantics.Rval (Litv (IntLit result)) = v) ∨
      (∃ test' test_ty v1'' v2'' b,
         op = Test test' test_ty ∧ vs = [v1'', v2''] ∧ do_test test' test_ty v1'' v2'' = Eq_val b ∧ st = st' ∧
         itree_semantics.Rval (Boolv b) = v) ∨
      (∃ v126 lnum v',
         op = Opassign ∧ vs = [Loc v126 lnum, v'] ∧ store_assign lnum (Refv v') st = some st' ∧ v = itree_semantics.Rval (Conv none [])) ∨
      (∃ v'', op = Opref ∧ vs = [v''] ∧ (fun (s',n) => some (s',itree_semantics.Rval (Loc True n))) (store_alloc (Refv v'') st) = some (st',v)) ∨
      (∃ v174 n v', op = Opderef ∧ vs = [Loc v174 n] ∧ store_lookup n st = some (Refv v') ∧ st = st' ∧ itree_semantics.Rval v' = v) ∨
      (∃ w n', op = Aw8alloc ∧ vs = [Litv (IntLit n'), Litv (Word8 w)] ∧ n' < 0 ∧ st = st' ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ w n',
         op = Aw8alloc ∧ vs = [Litv (IntLit n'), Litv (Word8 w)] ∧ ¬(n' < 0) ∧
         (fun (s',lnum) => some (s',itree_semantics.Rval (Loc True lnum))) (store_alloc (W8array (REPLICATE (Num (ABS n')) w)) st) = some (st',v)) ∨
      (∃ v302 lnum' i ws,
         op = Aw8sub ∧ vs = [Loc v302 lnum', Litv (IntLit i)] ∧ store_lookup lnum' st = some (W8array ws) ∧ i < 0 ∧
         st = st' ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ v302 lnum' i ws,
         op = Aw8sub ∧ vs = [Loc v302 lnum', Litv (IntLit i)] ∧ store_lookup lnum' st = some (W8array ws) ∧ ¬(i < 0) ∧
         Num (ABS i) ≥ LENGTH ws ∧ st = st' ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ v302 lnum' i ws,
         op = Aw8sub ∧ vs = [Loc v302 lnum', Litv (IntLit i)] ∧ store_lookup lnum' st = some (W8array ws) ∧ ¬(i < 0) ∧
         ¬(Num (ABS i) ≥ LENGTH ws) ∧ st = st' ∧ itree_semantics.Rval (Litv (Word8 (EL (Num (ABS i)) ws))) = v) ∨
      (∃ v382 n'' ws,
         op = Aw8length ∧ vs = [Loc v382 n''] ∧ store_lookup n'' st = some (W8array ws) ∧ st = st' ∧
         itree_semantics.Rval (Litv (IntLit ((int_of_num (LENGTH ws))))) = v) ∨
      (∃ v430 lnum'3' w' stop start ws,
         op = Aw8ScanEq ∧ vs = [Litv (IntLit start), Litv (IntLit stop), Litv (Word8 w'), Loc v430 lnum'3'] ∧
         store_lookup lnum'3' st = some (W8array ws) ∧ 0 ≤ start ∧ start ≤ (int_of_num (LENGTH ws)) ∧ 0 ≤ stop ∧ stop ≤ (int_of_num (LENGTH ws)) ∧
         st = st' ∧
         itree_semantics.Rval
           (Litv
              (IntLit
                 (if Num stop ≤ Num start then Num stop
                  else Num start + LENGTH (Prod.fst (SPLITP (fun x => x = w') (DROP (Num start) (TAKE (Num stop) ws))))))) = v) ∨
      (∃ v430 lnum'3' w' stop start ws,
         op = Aw8ScanEq ∧ vs = [Litv (IntLit start), Litv (IntLit stop), Litv (Word8 w'), Loc v430 lnum'3'] ∧
         store_lookup lnum'3' st = some (W8array ws) ∧ ¬(0 ≤ start) ∧ st = st' ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ v430 lnum'3' w' stop start ws,
         op = Aw8ScanEq ∧ vs = [Litv (IntLit start), Litv (IntLit stop), Litv (Word8 w'), Loc v430 lnum'3'] ∧
         store_lookup lnum'3' st = some (W8array ws) ∧ ¬(start ≤ (int_of_num (LENGTH ws))) ∧ st = st' ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ v430 lnum'3' w' stop start ws,
         op = Aw8ScanEq ∧ vs = [Litv (IntLit start), Litv (IntLit stop), Litv (Word8 w'), Loc v430 lnum'3'] ∧
         store_lookup lnum'3' st = some (W8array ws) ∧ ¬(0 ≤ stop) ∧ st = st' ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ v430 lnum'3' w' stop start ws,
         op = Aw8ScanEq ∧ vs = [Litv (IntLit start), Litv (IntLit stop), Litv (Word8 w'), Loc v430 lnum'3'] ∧
         store_lookup lnum'3' st = some (W8array ws) ∧ ¬(stop ≤ (int_of_num (LENGTH ws))) ∧ st = st' ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ v598 lnum'4' w'' stop' start' ws,
         op = Aw8ScanNeq ∧ vs = [Litv (IntLit start'), Litv (IntLit stop'), Litv (Word8 w''), Loc v598 lnum'4'] ∧
         store_lookup lnum'4' st = some (W8array ws) ∧ 0 ≤ start' ∧ start' ≤ (int_of_num (LENGTH ws)) ∧ 0 ≤ stop' ∧ stop' ≤ (int_of_num (LENGTH ws)) ∧
         st = st' ∧
         itree_semantics.Rval
           (Litv
              (IntLit
                 (if Num stop' ≤ Num start' then Num stop'
                  else Num start' + LENGTH (Prod.fst (SPLITP (fun x => x ≠ w'') (DROP (Num start') (TAKE (Num stop') ws))))))) = v) ∨
      (∃ v598 lnum'4' w'' stop' start' ws,
         op = Aw8ScanNeq ∧ vs = [Litv (IntLit start'), Litv (IntLit stop'), Litv (Word8 w''), Loc v598 lnum'4'] ∧
         store_lookup lnum'4' st = some (W8array ws) ∧ ¬(0 ≤ start') ∧ st = st' ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ v598 lnum'4' w'' stop' start' ws,
         op = Aw8ScanNeq ∧ vs = [Litv (IntLit start'), Litv (IntLit stop'), Litv (Word8 w''), Loc v598 lnum'4'] ∧
         store_lookup lnum'4' st = some (W8array ws) ∧ ¬(start' ≤ (int_of_num (LENGTH ws))) ∧ st = st' ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ v598 lnum'4' w'' stop' start' ws,
         op = Aw8ScanNeq ∧ vs = [Litv (IntLit start'), Litv (IntLit stop'), Litv (Word8 w''), Loc v598 lnum'4'] ∧
         store_lookup lnum'4' st = some (W8array ws) ∧ ¬(0 ≤ stop') ∧ st = st' ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ v598 lnum'4' w'' stop' start' ws,
         op = Aw8ScanNeq ∧ vs = [Litv (IntLit start'), Litv (IntLit stop'), Litv (Word8 w''), Loc v598 lnum'4'] ∧
         store_lookup lnum'4' st = some (W8array ws) ∧ ¬(stop' ≤ (int_of_num (LENGTH ws))) ∧ st = st' ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ v754 lnum'5' w'3' i'' ws,
         op = Aw8update ∧ vs = [Loc v754 lnum'5', Litv (IntLit i''), Litv (Word8 w'3')] ∧
         store_lookup lnum'5' st = some (W8array ws) ∧ i'' < 0 ∧ st = st' ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ v754 lnum'5' w'3' i'' ws,
         op = Aw8update ∧ vs = [Loc v754 lnum'5', Litv (IntLit i''), Litv (Word8 w'3')] ∧
         store_lookup lnum'5' st = some (W8array ws) ∧ ¬(i'' < 0) ∧ Num (ABS i'') ≥ LENGTH ws ∧ st = st' ∧
         v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ v754 lnum'5' w'3' i'' ws,
         op = Aw8update ∧ vs = [Loc v754 lnum'5', Litv (IntLit i''), Litv (Word8 w'3')] ∧
         store_lookup lnum'5' st = some (W8array ws) ∧ ¬(i'' < 0) ∧ ¬(Num (ABS i'') ≥ LENGTH ws) ∧
         store_assign lnum'5' (W8array (LUPDATE (w'3') (Num (ABS i'')) ws)) st = some st' ∧ v = itree_semantics.Rval (Conv none [])) ∨
      (∃ v878 lnum'7' i'4' ws,
         op = Aw8subBit ∧ vs = [Loc v878 lnum'7', Litv (IntLit i'4')] ∧ store_lookup lnum'7' st = some (W8array ws) ∧
         0 ≤ i'4' ∧ i'4' < int_of_num (8 * LENGTH ws) ∧ st = st' ∧ itree_semantics.Rval (Boolv (fcp_index (α := Fin 8) (EL (Num i'4' / 8) ws) (Num i'4' % 8))) = v) ∨
      (∃ v878 lnum'7' i'4' ws,
         op = Aw8subBit ∧ vs = [Loc v878 lnum'7', Litv (IntLit i'4')] ∧ store_lookup lnum'7' st = some (W8array ws) ∧
         ¬(0 ≤ i'4') ∧ st = st' ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ v878 lnum'7' i'4' ws,
         op = Aw8subBit ∧ vs = [Loc v878 lnum'7', Litv (IntLit i'4')] ∧ store_lookup lnum'7' st = some (W8array ws) ∧
         ¬(i'4' < int_of_num (8 * LENGTH ws)) ∧ st = st' ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ v958 lnum'8' i'5' ws,
         op = Aw8updateBit ∧ vs = [Loc v958 lnum'8', Litv (IntLit i'5'), Boolv True] ∧
         store_lookup lnum'8' st = some (W8array ws) ∧ 0 ≤ i'5' ∧ i'5' < int_of_num (8 * LENGTH ws) ∧
         store_assign lnum'8' (W8array (LUPDATE (FCP_UPDATE (α := Fin 8) (Num i'5' % 8) True (EL (Num i'5' / 8) ws)) (Num i'5' / 8) ws)) st = some st' ∧
         v = itree_semantics.Rval (Conv none [])) ∨
      (∃ v958 lnum'8' i'5' ws,
         op = Aw8updateBit ∧ vs = [Loc v958 lnum'8', Litv (IntLit i'5'), Boolv True] ∧
         store_lookup lnum'8' st = some (W8array ws) ∧ ¬(0 ≤ i'5') ∧ st = st' ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ v958 lnum'8' i'5' ws,
         op = Aw8updateBit ∧ vs = [Loc v958 lnum'8', Litv (IntLit i'5'), Boolv True] ∧
         store_lookup lnum'8' st = some (W8array ws) ∧ ¬(i'5' < int_of_num (8 * LENGTH ws)) ∧ st = st' ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ v958 lnum'8' i'5' ws,
         op = Aw8updateBit ∧ vs = [Loc v958 lnum'8', Litv (IntLit i'5'), Boolv False] ∧
         store_lookup lnum'8' st = some (W8array ws) ∧ 0 ≤ i'5' ∧ i'5' < int_of_num (8 * LENGTH ws) ∧
         store_assign lnum'8' (W8array (LUPDATE (FCP_UPDATE (α := Fin 8) (Num i'5' % 8) False (EL (Num i'5' / 8) ws)) (Num i'5' / 8) ws)) st = some st' ∧
         v = itree_semantics.Rval (Conv none [])) ∨
      (∃ v958 lnum'8' i'5' ws,
         op = Aw8updateBit ∧ vs = [Loc v958 lnum'8', Litv (IntLit i'5'), Boolv False] ∧
         store_lookup lnum'8' st = some (W8array ws) ∧ ¬(0 ≤ i'5') ∧ st = st' ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ v958 lnum'8' i'5' ws,
         op = Aw8updateBit ∧ vs = [Loc v958 lnum'8', Litv (IntLit i'5'), Boolv False] ∧
         store_lookup lnum'8' st = some (W8array ws) ∧ ¬(i'5' < int_of_num (8 * LENGTH ws)) ∧ st = st' ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ len off str,
         op = CopyStrStr ∧ vs = [Litv (StrLit str), Litv (IntLit off), Litv (IntLit len)] ∧ st = st' ∧
         copy_array (explode str,off) len none = none ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ len off str cs,
         op = CopyStrStr ∧ vs = [Litv (StrLit str), Litv (IntLit off), Litv (IntLit len)] ∧ st = st' ∧
         copy_array (explode str,off) len none = some cs ∧ itree_semantics.Rval (Litv (StrLit (implode cs))) = v) ∨
      (∃ v1190 dst dstoff len' off' str' ws,
         op = CopyStrAw8 ∧
         vs = [Litv (StrLit str'), Litv (IntLit off'), Litv (IntLit len'), Loc v1190 dst, Litv (IntLit dstoff)] ∧
         store_lookup dst st = some (W8array ws) ∧
         copy_array (explode str',off') len' (some (ws_to_chars ws,dstoff)) = none ∧ st = st' ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ v1190 dst dstoff len' off' str' ws cs,
         op = CopyStrAw8 ∧
         vs = [Litv (StrLit str'), Litv (IntLit off'), Litv (IntLit len'), Loc v1190 dst, Litv (IntLit dstoff)] ∧
         store_lookup dst st = some (W8array ws) ∧
         copy_array (explode str',off') len' (some (ws_to_chars ws,dstoff)) = some cs ∧
         store_assign dst (W8array (chars_to_ws cs)) st = some st' ∧ v = itree_semantics.Rval (Conv none [])) ∨
      (∃ v1390 src len'' off'' ws,
         op = CopyAw8Str ∧ vs = [Loc v1390 src, Litv (IntLit off''), Litv (IntLit len'')] ∧
         store_lookup src st = some (W8array ws) ∧ st = st' ∧ copy_array (ws,off'') len'' none = none ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ v1390 src len'' off'' ws ws',
         op = CopyAw8Str ∧ vs = [Loc v1390 src, Litv (IntLit off''), Litv (IntLit len'')] ∧
         store_lookup src st = some (W8array ws) ∧ st = st' ∧ copy_array (ws,off'') len'' none = some ws' ∧
         itree_semantics.Rval (Litv (StrLit (implode (ws_to_chars ws')))) = v) ∨
      (∃ v1514 src' v1554 dst' dstoff' len'3' off'3' ws ds,
         op = CopyAw8Aw8 ∧
         vs = [Loc v1514 src', Litv (IntLit off'3'), Litv (IntLit len'3'), Loc v1554 dst', Litv (IntLit dstoff')] ∧
         store_lookup src' st = some (W8array ws) ∧ store_lookup dst' st = some (W8array ds) ∧
         copy_array (ws,off'3') len'3' (some (ds,dstoff')) = none ∧ st = st' ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ v1514 src' v1554 dst' dstoff' len'3' off'3' ws ds ws',
         op = CopyAw8Aw8 ∧
         vs = [Loc v1514 src', Litv (IntLit off'3'), Litv (IntLit len'3'), Loc v1554 dst', Litv (IntLit dstoff')] ∧
         store_lookup src' st = some (W8array ws) ∧ store_lookup dst' st = some (W8array ds) ∧
         copy_array (ws,off'3') len'3' (some (ds,dstoff')) = some ws' ∧ store_assign dst' (W8array ws') st = some st' ∧
         v = itree_semantics.Rval (Conv none [])) ∨
      (∃ len'4' off'4' vs',
         op = CopyVecVec ∧ vs = [Vectorv vs', Litv (IntLit off'4'), Litv (IntLit len'4')] ∧ st = st' ∧
         copy_array (vs',off'4') len'4' none = none ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ len'4' off'4' vs' cs,
         op = CopyVecVec ∧ vs = [Vectorv vs', Litv (IntLit off'4'), Litv (IntLit len'4')] ∧ st = st' ∧
         copy_array (vs',off'4') len'4' none = some cs ∧ itree_semantics.Rval (Vectorv cs) = v) ∨
      (∃ v1850 dst'' dstoff'' len'5' off'5' vs'' ws,
         op = CopyVecArr ∧
         vs = [Vectorv vs'', Litv (IntLit off'5'), Litv (IntLit len'5'), Loc v1850 dst'', Litv (IntLit dstoff'')] ∧
         store_lookup dst'' st = some (Varray ws) ∧ copy_array (vs'',off'5') len'5' (some (ws,dstoff'')) = none ∧ st = st' ∧
         v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ v1850 dst'' dstoff'' len'5' off'5' vs'' ws cs,
         op = CopyVecArr ∧
         vs = [Vectorv vs'', Litv (IntLit off'5'), Litv (IntLit len'5'), Loc v1850 dst'', Litv (IntLit dstoff'')] ∧
         store_lookup dst'' st = some (Varray ws) ∧ copy_array (vs'',off'5') len'5' (some (ws,dstoff'')) = some cs ∧
         store_assign dst'' (Varray cs) st = some st' ∧ v = itree_semantics.Rval (Conv none [])) ∨
      (∃ v2038 src'' len'6' off'6' ws,
         op = CopyArrVec ∧ vs = [Loc v2038 src'', Litv (IntLit off'6'), Litv (IntLit len'6')] ∧
         store_lookup src'' st = some (Varray ws) ∧ st = st' ∧ copy_array (ws,off'6') len'6' none = none ∧
         v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ v2038 src'' len'6' off'6' ws ws',
         op = CopyArrVec ∧ vs = [Loc v2038 src'', Litv (IntLit off'6'), Litv (IntLit len'6')] ∧
         store_lookup src'' st = some (Varray ws) ∧ st = st' ∧ copy_array (ws,off'6') len'6' none = some ws' ∧
         itree_semantics.Rval (Vectorv ws') = v) ∨
      (∃ v2162 src'3' v2202 dst'3' dstoff'3' len'7' off'7' ws ds,
         op = CopyArrArr ∧
         vs = [Loc v2162 src'3', Litv (IntLit off'7'), Litv (IntLit len'7'), Loc v2202 dst'3', Litv (IntLit dstoff'3')] ∧
         store_lookup src'3' st = some (Varray ws) ∧ store_lookup dst'3' st = some (Varray ds) ∧
         copy_array (ws,off'7') len'7' (some (ds,dstoff'3')) = none ∧ st = st' ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ v2162 src'3' v2202 dst'3' dstoff'3' len'7' off'7' ws ds ws',
         op = CopyArrArr ∧
         vs = [Loc v2162 src'3', Litv (IntLit off'7'), Litv (IntLit len'7'), Loc v2202 dst'3', Litv (IntLit dstoff'3')] ∧
         store_lookup src'3' st = some (Varray ws) ∧ store_lookup dst'3' st = some (Varray ds) ∧
         copy_array (ws,off'7') len'7' (some (ds,dstoff'3')) = some ws' ∧ store_assign dst'3' (Varray ws') st = some st' ∧
         v = itree_semantics.Rval (Conv none [])) ∨
      (∃ v2362 dst'4' str_arg bs new_bs,
         op = XorAw8Str_unsafe ∧ vs = [Loc v2362 dst'4', Litv (StrLit str_arg)] ∧
         store_lookup dst'4' st = some (W8array bs) ∧ xor_bytes (MAP (n2w ∘ ORD) (explode str_arg)) bs = some new_bs ∧
         store_assign dst'4' (W8array new_bs) st = some st' ∧ v = itree_semantics.Rval (Conv none [])) ∨
      (∃ v'5' ls,
         op = Implode ∧ vs = [v'5'] ∧ v_to_char_list v'5' = some ls ∧ st = st' ∧ itree_semantics.Rval (Litv (StrLit (implode ls))) = v) ∨
      (∃ str,
         op = Explode ∧ vs = [Litv (StrLit str)] ∧ st = st' ∧ itree_semantics.Rval (list_to_v (MAP (fun c => Litv (ast.Char c)) (explode str))) = v) ∨
      (∃ i'8' str'',
         op = Strsub ∧ vs = [Litv (StrLit str''), Litv (IntLit i'8')] ∧ i'8' < 0 ∧ st = st' ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ i'8' str'',
         op = Strsub ∧ vs = [Litv (StrLit str''), Litv (IntLit i'8')] ∧ ¬(i'8' < 0) ∧ Num (ABS i'8') ≥ strlen str'' ∧
         st = st' ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ i'8' str'',
         op = Strsub ∧ vs = [Litv (StrLit str''), Litv (IntLit i'8')] ∧ ¬(i'8' < 0) ∧ ¬(Num (ABS i'8') ≥ strlen str'') ∧
         st = st' ∧ itree_semantics.Rval (Litv (ast.Char (EL (Num (ABS i'8')) (explode str'')))) = v) ∨
      (∃ str'6', op = Strlen ∧ vs = [Litv (StrLit str'6')] ∧ st = st' ∧ itree_semantics.Rval (Litv (IntLit ((int_of_num (strlen str'6'))))) = v) ∨
      (∃ str'4' c stop'' start'',
         op = StrScanEq ∧ vs = [Litv (IntLit start''), Litv (IntLit stop''), Litv (ast.Char c), Litv (StrLit str'4')] ∧
         0 ≤ start'' ∧ start'' ≤ (int_of_num (strlen str'4')) ∧ 0 ≤ stop'' ∧ stop'' ≤ (int_of_num (strlen str'4')) ∧ st = st' ∧
         itree_semantics.Rval (Litv (IntLit (scan_eq (Num start'') (Num stop'') c str'4'))) = v) ∨
      (∃ str'4' c stop'' start'',
         op = StrScanEq ∧ vs = [Litv (IntLit start''), Litv (IntLit stop''), Litv (ast.Char c), Litv (StrLit str'4')] ∧
         ¬(0 ≤ start'') ∧ st = st' ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ str'4' c stop'' start'',
         op = StrScanEq ∧ vs = [Litv (IntLit start''), Litv (IntLit stop''), Litv (ast.Char c), Litv (StrLit str'4')] ∧
         ¬(start'' ≤ (int_of_num (strlen str'4'))) ∧ st = st' ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ str'4' c stop'' start'',
         op = StrScanEq ∧ vs = [Litv (IntLit start''), Litv (IntLit stop''), Litv (ast.Char c), Litv (StrLit str'4')] ∧
         ¬(0 ≤ stop'') ∧ st = st' ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ str'4' c stop'' start'',
         op = StrScanEq ∧ vs = [Litv (IntLit start''), Litv (IntLit stop''), Litv (ast.Char c), Litv (StrLit str'4')] ∧
         ¬(stop'' ≤ (int_of_num (strlen str'4'))) ∧ st = st' ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ str'5' c' stop'3' start'3',
         op = StrScanNeq ∧ vs = [Litv (IntLit start'3'), Litv (IntLit stop'3'), Litv (ast.Char c'), Litv (StrLit str'5')] ∧
         0 ≤ start'3' ∧ start'3' ≤ (int_of_num (strlen str'5')) ∧ 0 ≤ stop'3' ∧ stop'3' ≤ (int_of_num (strlen str'5')) ∧ st = st' ∧
         itree_semantics.Rval (Litv (IntLit (scan_neq (Num start'3') (Num stop'3') c' str'5'))) = v) ∨
      (∃ str'5' c' stop'3' start'3',
         op = StrScanNeq ∧ vs = [Litv (IntLit start'3'), Litv (IntLit stop'3'), Litv (ast.Char c'), Litv (StrLit str'5')] ∧
         ¬(0 ≤ start'3') ∧ st = st' ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ str'5' c' stop'3' start'3',
         op = StrScanNeq ∧ vs = [Litv (IntLit start'3'), Litv (IntLit stop'3'), Litv (ast.Char c'), Litv (StrLit str'5')] ∧
         ¬(start'3' ≤ (int_of_num (strlen str'5'))) ∧ st = st' ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ str'5' c' stop'3' start'3',
         op = StrScanNeq ∧ vs = [Litv (IntLit start'3'), Litv (IntLit stop'3'), Litv (ast.Char c'), Litv (StrLit str'5')] ∧
         ¬(0 ≤ stop'3') ∧ st = st' ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ str'5' c' stop'3' start'3',
         op = StrScanNeq ∧ vs = [Litv (IntLit start'3'), Litv (IntLit stop'3'), Litv (ast.Char c'), Litv (StrLit str'5')] ∧
         ¬(stop'3' ≤ (int_of_num (strlen str'5'))) ∧ st = st' ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ v'6' vs' str,
         op = Strcat ∧ vs = [v'6'] ∧ v_to_list v'6' = some vs' ∧ vs_to_string vs' = some str ∧ st = st' ∧
         itree_semantics.Rval (Litv (StrLit str)) = v) ∨
      (∃ v'7' vs', op = VfromList ∧ vs = [v'7'] ∧ v_to_list v'7' = some vs' ∧ st = st' ∧ itree_semantics.Rval (Vectorv vs') = v) ∨
      (∃ i'10' vs'3', op = Vsub ∧ vs = [Vectorv vs'3', Litv (IntLit i'10')] ∧ i'10' < 0 ∧ st = st' ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ i'10' vs'3',
         op = Vsub ∧ vs = [Vectorv vs'3', Litv (IntLit i'10')] ∧ ¬(i'10' < 0) ∧ Num (ABS i'10') ≥ LENGTH vs'3' ∧ st = st' ∧
         v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ i'10' vs'3',
         op = Vsub ∧ vs = [Vectorv vs'3', Litv (IntLit i'10')] ∧ ¬(i'10' < 0) ∧ ¬(Num (ABS i'10') ≥ LENGTH vs'3') ∧
         st = st' ∧ itree_semantics.Rval (EL (Num (ABS i'10')) vs'3') = v) ∨
      (∃ vs'5', op = Vlength ∧ vs = [Vectorv vs'5'] ∧ st = st' ∧ itree_semantics.Rval (Litv (IntLit ((int_of_num (LENGTH vs'5'))))) = v) ∨
      (∃ v'8' n'3', op = Aalloc ∧ vs = [Litv (IntLit n'3'), v'8'] ∧ n'3' < 0 ∧ st = st' ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ v'8' n'3',
         op = Aalloc ∧ vs = [Litv (IntLit n'3'), v'8'] ∧ ¬(n'3' < 0) ∧
         (fun (s',lnum) => some (s',itree_semantics.Rval (Loc True lnum))) (store_alloc (Varray (REPLICATE (Num (ABS n'3')) v'8')) st) =
         some (st',v)) ∨
      op = AallocEmpty ∧ vs = [Conv none []] ∧
      (fun (s',lnum) => some (s',itree_semantics.Rval (Loc True lnum))) (store_alloc (Varray []) st) = some (st',v) ∨
      op = AallocFixed ∧ (fun (s',lnum) => some (s',itree_semantics.Rval (Loc True lnum))) (store_alloc (Varray vs) st) = some (st',v) ∨
      (∃ v3184 lnum'11' i'12' vs',
         op = Asub ∧ vs = [Loc v3184 lnum'11', Litv (IntLit i'12')] ∧ store_lookup lnum'11' st = some (Varray vs') ∧
         i'12' < 0 ∧ st = st' ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ v3184 lnum'11' i'12' vs',
         op = Asub ∧ vs = [Loc v3184 lnum'11', Litv (IntLit i'12')] ∧ store_lookup lnum'11' st = some (Varray vs') ∧
         ¬(i'12' < 0) ∧ Num (ABS i'12') ≥ LENGTH vs' ∧ st = st' ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ v3184 lnum'11' i'12' vs',
         op = Asub ∧ vs = [Loc v3184 lnum'11', Litv (IntLit i'12')] ∧ store_lookup lnum'11' st = some (Varray vs') ∧
         ¬(i'12' < 0) ∧ ¬(Num (ABS i'12') ≥ LENGTH vs') ∧ st = st' ∧ itree_semantics.Rval (EL (Num (ABS i'12')) vs') = v) ∨
      (∃ v3264 n'4' ws,
         op = Alength ∧ vs = [Loc v3264 n'4'] ∧ store_lookup n'4' st = some (Varray ws) ∧ st = st' ∧
         itree_semantics.Rval (Litv (IntLit ((int_of_num (LENGTH ws))))) = v) ∨
      (∃ v3300 lnum'13' v'9' i'14' vs',
         op = Aupdate ∧ vs = [Loc v3300 lnum'13', Litv (IntLit i'14'), v'9'] ∧
         store_lookup lnum'13' st = some (Varray vs') ∧ i'14' < 0 ∧ st = st' ∧ v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ v3300 lnum'13' v'9' i'14' vs',
         op = Aupdate ∧ vs = [Loc v3300 lnum'13', Litv (IntLit i'14'), v'9'] ∧
         store_lookup lnum'13' st = some (Varray vs') ∧ ¬(i'14' < 0) ∧ Num (ABS i'14') ≥ LENGTH vs' ∧ st = st' ∧
         v = itree_semantics.Rraise sub_exn_v) ∨
      (∃ v3300 lnum'13' v'9' i'14' vs',
         op = Aupdate ∧ vs = [Loc v3300 lnum'13', Litv (IntLit i'14'), v'9'] ∧
         store_lookup lnum'13' st = some (Varray vs') ∧ ¬(i'14' < 0) ∧ ¬(Num (ABS i'14') ≥ LENGTH vs') ∧
         store_assign lnum'13' (Varray (LUPDATE (v'9') (Num (ABS i'14')) vs')) st = some st' ∧ v = itree_semantics.Rval (Conv none [])) ∨
      (∃ i'9' str'3',
         op = Strsub_unsafe ∧ vs = [Litv (StrLit str'3'), Litv (IntLit i'9')] ∧ 0 ≤ i'9' ∧ Num i'9' < strlen str'3' ∧
         st = st' ∧ itree_semantics.Rval (Litv (ast.Char (EL (Num i'9') (explode str'3')))) = v) ∨
      (∃ i'11' vs'4',
         op = Vsub_unsafe ∧ vs = [Vectorv vs'4', Litv (IntLit i'11')] ∧ 0 ≤ i'11' ∧ Num i'11' < LENGTH vs'4' ∧ st = st' ∧
         itree_semantics.Rval (EL (Num i'11') vs'4') = v) ∨
      (∃ v3556 lnum'12' i'13' vs',
         op = Asub_unsafe ∧ vs = [Loc v3556 lnum'12', Litv (IntLit i'13')] ∧ store_lookup lnum'12' st = some (Varray vs') ∧
         ¬(i'13' < 0) ∧ ¬(Num (ABS i'13') ≥ LENGTH vs') ∧ st = st' ∧ itree_semantics.Rval (EL (Num (ABS i'13')) vs') = v) ∨
      (∃ v3636 lnum'14' v'10' i'15' vs',
         op = Aupdate_unsafe ∧ vs = [Loc v3636 lnum'14', Litv (IntLit i'15'), v'10'] ∧
         store_lookup lnum'14' st = some (Varray vs') ∧ ¬(i'15' < 0) ∧ ¬(Num (ABS i'15') ≥ LENGTH vs') ∧
         store_assign lnum'14' (Varray (LUPDATE (v'10') (Num (ABS i'15')) vs')) st = some st' ∧ v = itree_semantics.Rval (Conv none [])) ∨
      (∃ v3720 lnum'' i' ws,
         op = Aw8sub_unsafe ∧ vs = [Loc v3720 lnum'', Litv (IntLit i')] ∧ store_lookup lnum'' st = some (W8array ws) ∧
         ¬(i' < 0) ∧ ¬(Num (ABS i') ≥ LENGTH ws) ∧ st = st' ∧ itree_semantics.Rval (Litv (Word8 (EL (Num (ABS i')) ws))) = v) ∨
      (∃ v3800 lnum'6' w'4' i'3' ws,
         op = Aw8update_unsafe ∧ vs = [Loc v3800 lnum'6', Litv (IntLit i'3'), Litv (Word8 w'4')] ∧
         store_lookup lnum'6' st = some (W8array ws) ∧ ¬(i'3' < 0) ∧ ¬(Num (ABS i'3') ≥ LENGTH ws) ∧
         store_assign lnum'6' (W8array (LUPDATE (w'4') (Num (ABS i'3')) ws)) st = some st' ∧ v = itree_semantics.Rval (Conv none [])) ∨
      (∃ v3924 lnum'9' i'6' ws,
         op = Aw8subBit_unsafe ∧ vs = [Loc v3924 lnum'9', Litv (IntLit i'6')] ∧
         store_lookup lnum'9' st = some (W8array ws) ∧ 0 ≤ i'6' ∧ i'6' < int_of_num (8 * LENGTH ws) ∧ st = st' ∧
         itree_semantics.Rval (Boolv (fcp_index (α := Fin 8) (EL (Num i'6' / 8) ws) (Num i'6' % 8))) = v) ∨
      (∃ v4004 lnum'10' i'7' ws,
         op = Aw8updateBit_unsafe ∧ vs = [Loc v4004 lnum'10', Litv (IntLit i'7'), Boolv True] ∧
         store_lookup lnum'10' st = some (W8array ws) ∧ 0 ≤ i'7' ∧ i'7' < int_of_num (8 * LENGTH ws) ∧
         store_assign lnum'10' (W8array (LUPDATE (FCP_UPDATE (α := Fin 8) (Num i'7' % 8) True (EL (Num i'7' / 8) ws)) (Num i'7' / 8) ws)) st = some st' ∧
         v = itree_semantics.Rval (Conv none [])) ∨
      (∃ v4004 lnum'10' i'7' ws,
         op = Aw8updateBit_unsafe ∧ vs = [Loc v4004 lnum'10', Litv (IntLit i'7'), Boolv False] ∧
         store_lookup lnum'10' st = some (W8array ws) ∧ 0 ≤ i'7' ∧ i'7' < int_of_num (8 * LENGTH ws) ∧
         store_assign lnum'10' (W8array (LUPDATE (FCP_UPDATE (α := Fin 8) (Num i'7' % 8) False (EL (Num i'7' / 8) ws)) (Num i'7' / 8) ws)) st = some st' ∧
         v = itree_semantics.Rval (Conv none [])) ∨ (∃ th_op, op = ThunkOp th_op ∧ itree_semantics.thunk_op st th_op vs = some (st',v)) ∨
      (∃ x1 x2 xs ys,
         op = ListAppend ∧ vs = [x1, x2] ∧ v_to_list x1 = some xs ∧ v_to_list x2 = some ys ∧ st = st' ∧
         itree_semantics.Rval (list_to_v (xs ++ ys)) = v) ∨
      (∃ j i'16', op = ConfigGC ∧ vs = [Litv (IntLit i'16'), Litv (IntLit j)] ∧ st = st' ∧ v = itree_semantics.Rval (Conv none [])) ∨
      (∃ gen' id', op = Env_id ∧ vs = [Conv none [gen', id']] ∧ st = st' ∧ itree_semantics.Rval (Conv none [gen', id']) = v) ∨
      ∃ env gen id, op = Env_id ∧ vs = [semanticPrimitives.Env env (gen,id)] ∧ st = st' ∧ itree_semantics.Rval (Conv none [nat_to_v gen, nat_to_v id]) = v := by
  intro st op vs st' v
  have flag (a : Prop) : (∃ x : Prop, a ↔ x) := ⟨a,Iff.rfl⟩
  have distinct : Boolv False ≠ Boolv True := by simp [Boolv]
  cases op
  all_goals
    simp only [reduceCtorEq, false_and, or_false, false_or, exists_false, true_and,
      ast.op.Arith.injEq, ast.op.UnsafeIndexArith.injEq, ast.op.UnsafeIndexTest.injEq,
      ast.op.Test.injEq, ast.op.FromTo.injEq, ast.op.ThunkOp.injEq]
  case' ListAppend | Equality | PolyCompare | Test =>
    rcases vs with _|⟨x0,vs⟩ <;> try (change none = some _ ↔ _; simp)
    rcases vs with _|⟨x1,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases vs <;> try (change none = some _ ↔ _; simp)
  case' FromTo | Opref | Implode | Explode | Strcat | VfromList =>
    rcases vs with _|⟨x0,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases vs <;> try (change none = some _ ↔ _; simp)
  case' Opassign =>
    rcases vs with _|⟨x0,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x0 <;> try (change none = some _ ↔ _; simp)
    rcases vs with _|⟨x1,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases vs <;> try (change none = some _ ↔ _; simp)
  case' Opderef | Aw8length | Alength =>
    rcases vs with _|⟨x0,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x0 <;> try (change none = some _ ↔ _; simp)
    cases vs <;> try (change none = some _ ↔ _; simp)
  case' Aw8alloc | Strsub | Strsub_unsafe | ConfigGC =>
    rcases vs with _|⟨x0,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x0 <;> try (change none = some _ ↔ _; simp)
    rename_i lit0
    cases lit0 <;> try (change none = some _ ↔ _; simp)
    rcases vs with _|⟨x1,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x1 <;> try (change none = some _ ↔ _; simp)
    rename_i lit1
    cases lit1 <;> try (change none = some _ ↔ _; simp)
    cases vs <;> try (change none = some _ ↔ _; simp)
  case' Aw8sub | Aw8sub_unsafe | Aw8subBit | Aw8subBit_unsafe | XorAw8Str_unsafe | Asub | Asub_unsafe =>
    rcases vs with _|⟨x0,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x0 <;> try (change none = some _ ↔ _; simp)
    rcases vs with _|⟨x1,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x1 <;> try (change none = some _ ↔ _; simp)
    rename_i lit1
    cases lit1 <;> try (change none = some _ ↔ _; simp)
    cases vs <;> try (change none = some _ ↔ _; simp)
  case' Aw8ScanEq | Aw8ScanNeq =>
    rcases vs with _|⟨x0,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x0 <;> try (change none = some _ ↔ _; simp)
    rename_i lit0
    cases lit0 <;> try (change none = some _ ↔ _; simp)
    rcases vs with _|⟨x1,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x1 <;> try (change none = some _ ↔ _; simp)
    rename_i lit1
    cases lit1 <;> try (change none = some _ ↔ _; simp)
    rcases vs with _|⟨x2,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x2 <;> try (change none = some _ ↔ _; simp)
    rename_i lit2
    cases lit2 <;> try (change none = some _ ↔ _; simp)
    rcases vs with _|⟨x3,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x3 <;> try (change none = some _ ↔ _; simp)
    cases vs <;> try (change none = some _ ↔ _; simp)
  case' Aw8update | Aw8update_unsafe | CopyAw8Str | CopyArrVec =>
    rcases vs with _|⟨x0,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x0 <;> try (change none = some _ ↔ _; simp)
    rcases vs with _|⟨x1,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x1 <;> try (change none = some _ ↔ _; simp)
    rename_i lit1
    cases lit1 <;> try (change none = some _ ↔ _; simp)
    rcases vs with _|⟨x2,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x2 <;> try (change none = some _ ↔ _; simp)
    rename_i lit2
    cases lit2 <;> try (change none = some _ ↔ _; simp)
    cases vs <;> try (change none = some _ ↔ _; simp)
  case' Aw8updateBit | Aw8updateBit_unsafe | Aupdate | Aupdate_unsafe =>
    rcases vs with _|⟨x0,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x0 <;> try (change none = some _ ↔ _; simp)
    rcases vs with _|⟨x1,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x1 <;> try (change none = some _ ↔ _; simp)
    rename_i lit1
    cases lit1 <;> try (change none = some _ ↔ _; simp)
    rcases vs with _|⟨x2,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases vs <;> try (change none = some _ ↔ _; simp)
  case' CopyStrStr =>
    rcases vs with _|⟨x0,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x0 <;> try (change none = some _ ↔ _; simp)
    rename_i lit0
    cases lit0 <;> try (change none = some _ ↔ _; simp)
    rcases vs with _|⟨x1,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x1 <;> try (change none = some _ ↔ _; simp)
    rename_i lit1
    cases lit1 <;> try (change none = some _ ↔ _; simp)
    rcases vs with _|⟨x2,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x2 <;> try (change none = some _ ↔ _; simp)
    rename_i lit2
    cases lit2 <;> try (change none = some _ ↔ _; simp)
    cases vs <;> try (change none = some _ ↔ _; simp)
  case' CopyStrAw8 =>
    rcases vs with _|⟨x0,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x0 <;> try (change none = some _ ↔ _; simp)
    rename_i lit0
    cases lit0 <;> try (change none = some _ ↔ _; simp)
    rcases vs with _|⟨x1,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x1 <;> try (change none = some _ ↔ _; simp)
    rename_i lit1
    cases lit1 <;> try (change none = some _ ↔ _; simp)
    rcases vs with _|⟨x2,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x2 <;> try (change none = some _ ↔ _; simp)
    rename_i lit2
    cases lit2 <;> try (change none = some _ ↔ _; simp)
    rcases vs with _|⟨x3,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x3 <;> try (change none = some _ ↔ _; simp)
    rcases vs with _|⟨x4,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x4 <;> try (change none = some _ ↔ _; simp)
    rename_i lit4
    cases lit4 <;> try (change none = some _ ↔ _; simp)
    cases vs <;> try (change none = some _ ↔ _; simp)
  case' CopyAw8Aw8 | CopyArrArr =>
    rcases vs with _|⟨x0,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x0 <;> try (change none = some _ ↔ _; simp)
    rcases vs with _|⟨x1,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x1 <;> try (change none = some _ ↔ _; simp)
    rename_i lit1
    cases lit1 <;> try (change none = some _ ↔ _; simp)
    rcases vs with _|⟨x2,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x2 <;> try (change none = some _ ↔ _; simp)
    rename_i lit2
    cases lit2 <;> try (change none = some _ ↔ _; simp)
    rcases vs with _|⟨x3,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x3 <;> try (change none = some _ ↔ _; simp)
    rcases vs with _|⟨x4,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x4 <;> try (change none = some _ ↔ _; simp)
    rename_i lit4
    cases lit4 <;> try (change none = some _ ↔ _; simp)
    cases vs <;> try (change none = some _ ↔ _; simp)
  case' CopyVecVec =>
    rcases vs with _|⟨x0,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x0 <;> try (change none = some _ ↔ _; simp)
    rcases vs with _|⟨x1,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x1 <;> try (change none = some _ ↔ _; simp)
    rename_i lit1
    cases lit1 <;> try (change none = some _ ↔ _; simp)
    rcases vs with _|⟨x2,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x2 <;> try (change none = some _ ↔ _; simp)
    rename_i lit2
    cases lit2 <;> try (change none = some _ ↔ _; simp)
    cases vs <;> try (change none = some _ ↔ _; simp)
  case' CopyVecArr =>
    rcases vs with _|⟨x0,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x0 <;> try (change none = some _ ↔ _; simp)
    rcases vs with _|⟨x1,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x1 <;> try (change none = some _ ↔ _; simp)
    rename_i lit1
    cases lit1 <;> try (change none = some _ ↔ _; simp)
    rcases vs with _|⟨x2,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x2 <;> try (change none = some _ ↔ _; simp)
    rename_i lit2
    cases lit2 <;> try (change none = some _ ↔ _; simp)
    rcases vs with _|⟨x3,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x3 <;> try (change none = some _ ↔ _; simp)
    rcases vs with _|⟨x4,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x4 <;> try (change none = some _ ↔ _; simp)
    rename_i lit4
    cases lit4 <;> try (change none = some _ ↔ _; simp)
    cases vs <;> try (change none = some _ ↔ _; simp)
  case' StrScanEq | StrScanNeq =>
    rcases vs with _|⟨x0,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x0 <;> try (change none = some _ ↔ _; simp)
    rename_i lit0
    cases lit0 <;> try (change none = some _ ↔ _; simp)
    rcases vs with _|⟨x1,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x1 <;> try (change none = some _ ↔ _; simp)
    rename_i lit1
    cases lit1 <;> try (change none = some _ ↔ _; simp)
    rcases vs with _|⟨x2,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x2 <;> try (change none = some _ ↔ _; simp)
    rename_i lit2
    cases lit2 <;> try (change none = some _ ↔ _; simp)
    rcases vs with _|⟨x3,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x3 <;> try (change none = some _ ↔ _; simp)
    rename_i lit3
    cases lit3 <;> try (change none = some _ ↔ _; simp)
    cases vs <;> try (change none = some _ ↔ _; simp)
  case' Strlen =>
    rcases vs with _|⟨x0,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x0 <;> try (change none = some _ ↔ _; simp)
    rename_i lit0
    cases lit0 <;> try (change none = some _ ↔ _; simp)
    cases vs <;> try (change none = some _ ↔ _; simp)
  case' Vsub | Vsub_unsafe =>
    rcases vs with _|⟨x0,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x0 <;> try (change none = some _ ↔ _; simp)
    rcases vs with _|⟨x1,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x1 <;> try (change none = some _ ↔ _; simp)
    rename_i lit1
    cases lit1 <;> try (change none = some _ ↔ _; simp)
    cases vs <;> try (change none = some _ ↔ _; simp)
  case' Vlength =>
    rcases vs with _|⟨x0,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x0 <;> try (change none = some _ ↔ _; simp)
    cases vs <;> try (change none = some _ ↔ _; simp)
  case' Aalloc =>
    rcases vs with _|⟨x0,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x0 <;> try (change none = some _ ↔ _; simp)
    rename_i lit0
    cases lit0 <;> try (change none = some _ ↔ _; simp)
    rcases vs with _|⟨x1,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases vs <;> try (change none = some _ ↔ _; simp)
  case' AallocEmpty =>
    rcases vs with _|⟨x,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x <;> try (change none = some _ ↔ _; simp)
    rename_i stamp xs
    cases stamp <;> cases xs <;> cases vs <;> try (change none = some _ ↔ _; simp)
  case' Env_id =>
    rcases vs with _|⟨x,vs⟩ <;> try (change none = some _ ↔ _; simp)
    cases x <;> try (change none = some _ ↔ _; simp)
    case' Conv stamp xs =>
      cases stamp <;> try (change none = some _ ↔ _; simp)
      rcases xs with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩ <;> cases vs <;> try (change none = some _ ↔ _; simp)
    case' Env env id =>
      cases id <;> cases vs <;> try (change none = some _ ↔ _; simp)
  all_goals
    as_aux_lemma =>
      delta itree_semantics.do_app
      try dsimp only
      simp [flag,HOL.I,store_alloc,int_of_num,and_assoc,exists_and_left,exists_and_right] <;>
        (repeat' (split <;> try simp only [*]))
      all_goals
        try simp [flag, *, and_assoc,exists_and_left,exists_and_right]
      all_goals grind


/- HOL4: (∀s. op ≠ FFI s) ⇒
  OPTREL (λ(a,b) (c,d). a = c ∧ result_rel b d)
    (do_app st op vs)
    (OPTION_MAP (λ(a,b). (FST a, b)) (do_app (st, ffi) op vs)) -/
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
theorem do_app_rel {φ : Type} :
    ∀ st op vs (ffi : ffi_state φ),
      (∀ s, op ≠ FFI s) →
      OPTREL (fun (a,b) (c,d) => a = c ∧ result_rel b d)
        (itree_semantics.do_app st op vs)
        (OPTION_MAP (fun (a,b) => (Prod.fst a, b)) (semanticPrimitives.do_app (st, ffi) op vs)) := by
  intro st op vs ff hn
  cases op
  case' FFI => exact (hn _ rfl).elim
  case' PtrEq | Opapp | Eval => exact True.intro
  case' ThunkOp th =>
    delta itree_semantics.do_app semanticPrimitives.do_app
    dsimp only [itree_semantics.thunk_op,semanticPrimitives.thunk_op]
    split <;> repeat' (split <;> try simp only [*])
    all_goals simp only [OPTREL,OPTION_MAP,Option.map] <;> grind [result_rel.val]
  case' ListAppend | Equality | PolyCompare | Test =>
    rcases vs with _|⟨x0,vs⟩ <;> try exact True.intro
    rcases vs with _|⟨x1,vs⟩ <;> try exact True.intro
    cases vs <;> try exact True.intro
  case' FromTo | Opref | Implode | Explode | Strcat | VfromList =>
    rcases vs with _|⟨x0,vs⟩ <;> try exact True.intro
    cases vs <;> try exact True.intro
  case' Opassign =>
    rcases vs with _|⟨x0,vs⟩ <;> try exact True.intro
    cases x0 <;> try exact True.intro
    rcases vs with _|⟨x1,vs⟩ <;> try exact True.intro
    cases vs <;> try exact True.intro
  case' Opderef | Aw8length | Alength =>
    rcases vs with _|⟨x0,vs⟩ <;> try exact True.intro
    cases x0 <;> try exact True.intro
    cases vs <;> try exact True.intro
  case' Aw8alloc | Strsub | Strsub_unsafe | ConfigGC =>
    rcases vs with _|⟨x0,vs⟩ <;> try exact True.intro
    cases x0 <;> try exact True.intro
    rename_i lit0
    cases lit0 <;> try exact True.intro
    rcases vs with _|⟨x1,vs⟩ <;> try exact True.intro
    cases x1 <;> try exact True.intro
    rename_i lit1
    cases lit1 <;> try exact True.intro
    cases vs <;> try exact True.intro
  case' Aw8sub | Aw8sub_unsafe | Aw8subBit | Aw8subBit_unsafe | XorAw8Str_unsafe | Asub | Asub_unsafe =>
    rcases vs with _|⟨x0,vs⟩ <;> try exact True.intro
    cases x0 <;> try exact True.intro
    rcases vs with _|⟨x1,vs⟩ <;> try exact True.intro
    cases x1 <;> try exact True.intro
    rename_i lit1
    cases lit1 <;> try exact True.intro
    cases vs <;> try exact True.intro
  case' Aw8ScanEq | Aw8ScanNeq =>
    rcases vs with _|⟨x0,vs⟩ <;> try exact True.intro
    cases x0 <;> try exact True.intro
    rename_i lit0
    cases lit0 <;> try exact True.intro
    rcases vs with _|⟨x1,vs⟩ <;> try exact True.intro
    cases x1 <;> try exact True.intro
    rename_i lit1
    cases lit1 <;> try exact True.intro
    rcases vs with _|⟨x2,vs⟩ <;> try exact True.intro
    cases x2 <;> try exact True.intro
    rename_i lit2
    cases lit2 <;> try exact True.intro
    rcases vs with _|⟨x3,vs⟩ <;> try exact True.intro
    cases x3 <;> try exact True.intro
    cases vs <;> try exact True.intro
  case' Aw8update | Aw8update_unsafe | CopyAw8Str | CopyArrVec =>
    rcases vs with _|⟨x0,vs⟩ <;> try exact True.intro
    cases x0 <;> try exact True.intro
    rcases vs with _|⟨x1,vs⟩ <;> try exact True.intro
    cases x1 <;> try exact True.intro
    rename_i lit1
    cases lit1 <;> try exact True.intro
    rcases vs with _|⟨x2,vs⟩ <;> try exact True.intro
    cases x2 <;> try exact True.intro
    rename_i lit2
    cases lit2 <;> try exact True.intro
    cases vs <;> try exact True.intro
  case' Aw8updateBit | Aw8updateBit_unsafe | Aupdate | Aupdate_unsafe =>
    rcases vs with _|⟨x0,vs⟩ <;> try exact True.intro
    cases x0 <;> try exact True.intro
    rcases vs with _|⟨x1,vs⟩ <;> try exact True.intro
    cases x1 <;> try exact True.intro
    rename_i lit1
    cases lit1 <;> try exact True.intro
    rcases vs with _|⟨x2,vs⟩ <;> try exact True.intro
    cases vs <;> try exact True.intro
  case' CopyStrStr =>
    rcases vs with _|⟨x0,vs⟩ <;> try exact True.intro
    cases x0 <;> try exact True.intro
    rename_i lit0
    cases lit0 <;> try exact True.intro
    rcases vs with _|⟨x1,vs⟩ <;> try exact True.intro
    cases x1 <;> try exact True.intro
    rename_i lit1
    cases lit1 <;> try exact True.intro
    rcases vs with _|⟨x2,vs⟩ <;> try exact True.intro
    cases x2 <;> try exact True.intro
    rename_i lit2
    cases lit2 <;> try exact True.intro
    cases vs <;> try exact True.intro
  case' CopyStrAw8 =>
    rcases vs with _|⟨x0,vs⟩ <;> try exact True.intro
    cases x0 <;> try exact True.intro
    rename_i lit0
    cases lit0 <;> try exact True.intro
    rcases vs with _|⟨x1,vs⟩ <;> try exact True.intro
    cases x1 <;> try exact True.intro
    rename_i lit1
    cases lit1 <;> try exact True.intro
    rcases vs with _|⟨x2,vs⟩ <;> try exact True.intro
    cases x2 <;> try exact True.intro
    rename_i lit2
    cases lit2 <;> try exact True.intro
    rcases vs with _|⟨x3,vs⟩ <;> try exact True.intro
    cases x3 <;> try exact True.intro
    rcases vs with _|⟨x4,vs⟩ <;> try exact True.intro
    cases x4 <;> try exact True.intro
    rename_i lit4
    cases lit4 <;> try exact True.intro
    cases vs <;> try exact True.intro
  case' CopyAw8Aw8 | CopyArrArr =>
    rcases vs with _|⟨x0,vs⟩ <;> try exact True.intro
    cases x0 <;> try exact True.intro
    rcases vs with _|⟨x1,vs⟩ <;> try exact True.intro
    cases x1 <;> try exact True.intro
    rename_i lit1
    cases lit1 <;> try exact True.intro
    rcases vs with _|⟨x2,vs⟩ <;> try exact True.intro
    cases x2 <;> try exact True.intro
    rename_i lit2
    cases lit2 <;> try exact True.intro
    rcases vs with _|⟨x3,vs⟩ <;> try exact True.intro
    cases x3 <;> try exact True.intro
    rcases vs with _|⟨x4,vs⟩ <;> try exact True.intro
    cases x4 <;> try exact True.intro
    rename_i lit4
    cases lit4 <;> try exact True.intro
    cases vs <;> try exact True.intro
  case' CopyVecVec =>
    rcases vs with _|⟨x0,vs⟩ <;> try exact True.intro
    cases x0 <;> try exact True.intro
    rcases vs with _|⟨x1,vs⟩ <;> try exact True.intro
    cases x1 <;> try exact True.intro
    rename_i lit1
    cases lit1 <;> try exact True.intro
    rcases vs with _|⟨x2,vs⟩ <;> try exact True.intro
    cases x2 <;> try exact True.intro
    rename_i lit2
    cases lit2 <;> try exact True.intro
    cases vs <;> try exact True.intro
  case' CopyVecArr =>
    rcases vs with _|⟨x0,vs⟩ <;> try exact True.intro
    cases x0 <;> try exact True.intro
    rcases vs with _|⟨x1,vs⟩ <;> try exact True.intro
    cases x1 <;> try exact True.intro
    rename_i lit1
    cases lit1 <;> try exact True.intro
    rcases vs with _|⟨x2,vs⟩ <;> try exact True.intro
    cases x2 <;> try exact True.intro
    rename_i lit2
    cases lit2 <;> try exact True.intro
    rcases vs with _|⟨x3,vs⟩ <;> try exact True.intro
    cases x3 <;> try exact True.intro
    rcases vs with _|⟨x4,vs⟩ <;> try exact True.intro
    cases x4 <;> try exact True.intro
    rename_i lit4
    cases lit4 <;> try exact True.intro
    cases vs <;> try exact True.intro
  case' StrScanEq | StrScanNeq =>
    rcases vs with _|⟨x0,vs⟩ <;> try exact True.intro
    cases x0 <;> try exact True.intro
    rename_i lit0
    cases lit0 <;> try exact True.intro
    rcases vs with _|⟨x1,vs⟩ <;> try exact True.intro
    cases x1 <;> try exact True.intro
    rename_i lit1
    cases lit1 <;> try exact True.intro
    rcases vs with _|⟨x2,vs⟩ <;> try exact True.intro
    cases x2 <;> try exact True.intro
    rename_i lit2
    cases lit2 <;> try exact True.intro
    rcases vs with _|⟨x3,vs⟩ <;> try exact True.intro
    cases x3 <;> try exact True.intro
    rename_i lit3
    cases lit3 <;> try exact True.intro
    cases vs <;> try exact True.intro
  case' Strlen =>
    rcases vs with _|⟨x0,vs⟩ <;> try exact True.intro
    cases x0 <;> try exact True.intro
    rename_i lit0
    cases lit0 <;> try exact True.intro
    cases vs <;> try exact True.intro
  case' Vsub | Vsub_unsafe =>
    rcases vs with _|⟨x0,vs⟩ <;> try exact True.intro
    cases x0 <;> try exact True.intro
    rcases vs with _|⟨x1,vs⟩ <;> try exact True.intro
    cases x1 <;> try exact True.intro
    rename_i lit1
    cases lit1 <;> try exact True.intro
    cases vs <;> try exact True.intro
  case' Vlength =>
    rcases vs with _|⟨x0,vs⟩ <;> try exact True.intro
    cases x0 <;> try exact True.intro
    cases vs <;> try exact True.intro
  case' Aalloc =>
    rcases vs with _|⟨x0,vs⟩ <;> try exact True.intro
    cases x0 <;> try exact True.intro
    rename_i lit0
    cases lit0 <;> try exact True.intro
    rcases vs with _|⟨x1,vs⟩ <;> try exact True.intro
    cases vs <;> try exact True.intro
  case' AallocEmpty =>
    rcases vs with _|⟨x,vs⟩ <;> try exact True.intro
    cases x <;> try exact True.intro
    rename_i stamp xs
    cases stamp <;> cases xs <;> cases vs <;> try exact True.intro
  case' Env_id =>
    rcases vs with _|⟨x,vs⟩ <;> try exact True.intro
    cases x <;> try exact True.intro
    case' Conv stamp xs =>
      cases stamp <;> try exact True.intro
      rcases xs with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩ <;> cases vs <;> try exact True.intro
    case' Env env id =>
      cases id <;> cases vs <;> try exact True.intro
  all_goals
    as_aux_lemma =>
      delta itree_semantics.do_app semanticPrimitives.do_app
      dsimp only
      repeat' first
        | exact True.intro
        | exact ⟨rfl, result_rel.val⟩
        | exact ⟨rfl, result_rel.raise⟩
        | contradiction
        | (split <;> try simp only [*])
      all_goals simp only [OPTREL,OPTION_MAP] <;> grind [result_rel.val,result_rel.raise]


/- HOL4: (∀s. op ≠ FFI s) ∧
  ctxt_rel cs1 cs2 ⇒
  step_result_rel
    (application op env (st,po) vs cs1)
    (application op env (st,ffi,po) vs cs2) -/
theorem application_rel {φ : Type} :
    ∀ op env st po vs cs1 cs2 (ffi : ffi_state φ),
      (∀ s, op ≠ FFI s) ∧
      ctxt_rel cs1 cs2 →
      step_result_rel
        (application op env (st,po) vs cs1)
        (smallStep.application op env (st,ffi,po) vs cs2) := by
  rintro op env st po vs cs ds ff ⟨hn,hc⟩
  letI : Nonempty φ := ⟨ff.ffi_state⟩
  rw [itree_semanticsProps.application_thm, cml_application_thm]
  simp only [show ¬ ∃ n, op = FFI n from fun ⟨n,h⟩ => hn n h, if_false]
  split
  · split <;> first | exact .err | exact .step hc
  split
  · split
    · split
      · exact .step hc
      · apply step_result_rel.step
        exact ⟨⟨.r2,rfl⟩, ⟨.r3,rfl⟩,hc⟩
      · exact .err
    · exact .err
  split
  · split
    · split <;> rename_i he <;> rw [he] <;> first | exact .err | exact .step hc
    · exact .err
  have h := do_app_rel st op vs ff hn
  cases ha : itree_semantics.do_app st op vs <;>
    cases hb : semanticPrimitives.do_app (st,ff) op vs <;>
    simp only [ha,hb,OPTION_MAP,OPTREL] at h
  · exact .err
  · rename_i a b
    obtain ⟨sa,ra⟩ := a
    obtain ⟨⟨sb,fb⟩,rb⟩ := b
    simp only at h
    obtain ⟨rfl,hr⟩ := h
    cases hr <;> exact .step hc

/- HOL4: application (FFI s) env (st,po) vs cs1 = Etype_error ⇔
  application (FFI s) env (st,ffi,po) vs cs2 = Eabort Rtype_error -/
theorem application_rel_FFI_type_error {φ : Type} :
    ∀ s env st po vs cs1 cs2 (ffi : ffi_state φ),
      application (FFI s) env (st,po) vs cs1 = Etype_error ↔
      smallStep.application (FFI s) env (st,ffi,po) vs cs2 = Eabort Rtype_error := by
  intro n env refs po vs c d ff
  have eqn : semanticPrimitives.do_app (refs,ff) (FFI n) vs =
      match vs with
      | [Litv (StrLit a), Loc _ k] =>
        match store_lookup k refs with
        | some (W8array xs) =>
          match call_FFI ff (ExtCall n) (MAP (n2w ∘ ORD) (explode a)) xs with
          | FFI_return f ys =>
            match store_assign k (W8array ys) refs with
            | some r => some ((r,f), semanticPrimitives.Rval (Conv none []))
            | none => none
          | FFI_final ev => some ((refs,ff), Rerr (Rabort (Rffi_error ev)))
        | _ => none
      | _ => none := by
    cases vs with
    | nil => rfl
    | cons x xs =>
      cases x <;> try rfl
      rename_i a
      cases a <;> try rfl
      cases xs <;> try rfl
      rename_i y ys
      cases y <;> try rfl
      cases ys <;> rfl
  unfold application smallStep.application
  simp only [eqn]
  rcases vs with _ | ⟨x,xs⟩ <;> try (solve | simp)
  cases x <;> try (solve | simp)
  rename_i lit
  cases lit <;> try (solve | simp)
  rename_i conf
  rcases xs with _ | ⟨y,ys⟩ <;> try (solve | simp)
  cases y <;> try (solve | simp)
  rename_i b k
  cases ys <;> try (solve | simp)
  simp only
  cases h : store_lookup k refs with
  | none => simp
  | some w =>
    cases w <;> try simp
    rename_i xs
    have hk : k < LENGTH refs ∧ EL k refs = W8array xs := by
      simpa [store_lookup] using h
    cases hc : call_FFI ff (ExtCall n) (MAP (n2w ∘ ORD) (explode conf)) xs <;>
      simp [store_assign,hk.1,hk.2,store_v_same_type,smallStep.«return»] <;> split <;> simp

/- HOL4: application (FFI s) env (st,po) vs cs1 = Estep (env, (st,po), Val v, cs1) ⇔
  application (FFI s) env (st,ffi,po) vs cs2 = Estep (env, (st,ffi,po), Val v, cs2) -/
theorem application_rel_FFI_step {φ : Type} :
    ∀ s env st po vs cs1 cs2 (ffi : ffi_state φ) v,
      application (FFI s) env (st,po) vs cs1 = Estep (env, (st,po), smallStep.Val v, cs1) ↔
      smallStep.application (FFI s) env (st,ffi,po) vs cs2 = smallStep.Estep (env, (st,ffi,po), smallStep.Val v, cs2) := by
  intro n env refs po vs c d ff v
  have eqn : semanticPrimitives.do_app (refs,ff) (FFI n) vs =
      match vs with
      | [Litv (StrLit a), Loc _ k] =>
        match store_lookup k refs with
        | some (W8array xs) =>
          match call_FFI ff (ExtCall n) (MAP (n2w ∘ ORD) (explode a)) xs with
          | FFI_return f ys =>
            match store_assign k (W8array ys) refs with
            | some r => some ((r,f), semanticPrimitives.Rval (Conv none []))
            | none => none
          | FFI_final ev => some ((refs,ff), Rerr (Rabort (Rffi_error ev)))
        | _ => none
      | _ => none := by
    cases vs with
    | nil => rfl
    | cons x xs =>
      cases x <;> try rfl
      rename_i a
      cases a <;> try rfl
      cases xs <;> try rfl
      rename_i y ys
      cases y <;> try rfl
      cases ys <;> rfl
  unfold application smallStep.application
  simp only [eqn]
  rcases vs with _ | ⟨x,xs⟩ <;> try (solve | simp)
  cases x <;> try (solve | simp)
  rename_i lit
  cases lit <;> try (solve | simp)
  rename_i conf
  rcases xs with _ | ⟨y,ys⟩ <;> try (solve | simp)
  cases y <;> try (solve | simp)
  rename_i b k
  cases ys <;> try (solve | simp)
  simp only
  cases h : store_lookup k refs with
  | none => simp
  | some w =>
    cases w <;> try simp
    rename_i xs
    have hk : k < LENGTH refs ∧ EL k refs = W8array xs := by
      simpa [store_lookup] using h
    have update (l : List (store_v semanticPrimitives.v)) (i : Nat) (hi : i < LENGTH l) :
        LUPDATE (EL i l) i l = l := by
      induction l generalizing i with
      | nil => contradiction
      | cons x l ih =>
        cases i with
        | zero => rfl
        | succ i => exact congrArg (List.cons x) (ih i (Nat.lt_of_succ_lt_succ hi))
    have same := update refs k hk.1
    rw [hk.2] at same
    have empty : implode [] = mlit "" := by rfl
    by_cases hn : n = mlit ""
    · simp [hn,call_FFI,empty,store_assign,hk.1,hk.2,store_v_same_type,same,smallStep.«return»]
    simp [call_FFI,empty,hn,store_assign,hk.1,hk.2,store_v_same_type,smallStep.«return»]
    cases ff.oracle (ExtCall n) ff.ffi_state (MAP (n2w ∘ ORD) (explode conf)) xs with
    | Oracle_final out => simp
    | Oracle_return state bytes =>
      by_cases hlen : LENGTH bytes = LENGTH xs
      · simp [hlen,store_assign,hk.1,hk.2,store_v_same_type,smallStep.«return»]
        intro _ he
        have e := congrArg ffi_state.io_events he
        have len := congrArg List.length e
        simp at len
      · simp [hlen]

/- HOL4: dstep env st (ExpVal env' (Exp e) cs locs p) dcs =
  case estep (env',(st.refs,st.ptr_eq_oracle),Exp e,cs) of
  | Estep (env',(refs',po'),ev',ec') =>
      dreturn (st with <| refs := refs'; ptr_eq_oracle := po'; |>) dcs (ExpVal env' ev' ec' locs p)
  | Effi s ws1 ws2 n env'' (refs'',po'') ec'' =>
    Dffi (st with <| refs := refs''; ptr_eq_oracle := po'' |>) (s,ws1,ws2,n,env'',ec'') locs p dcs
  | Edone => Ddone
  | Etype_error => Dtype_error -/
theorem dstep_ExpVal_Exp :
    ∀ env st env' e cs locs p dcs,
      dstep env st (ExpVal env' (Exp e) cs locs p) dcs =
      match estep (env',(st.refs,st.ptr_eq_oracle),Exp e,cs) with
      | Estep (env',(refs',po'),ev',ec') =>
          dreturn ({ st with  refs := refs', ptr_eq_oracle := po' }) dcs (ExpVal env' ev' ec' locs p)
      | Effi s ws1 ws2 n env'' (refs'',po'') ec'' =>
        Dffi ({ st with  refs := refs'', ptr_eq_oracle := po'' }) (s,ws1,ws2,n,env'',ec'') locs p dcs
      | Edone => Ddone
      | Etype_error => Dtype_error := by
  intros
  rw [dstep]
  split <;> rename_i h <;> rw [h]
  all_goals simp

/- HOL4: decl_step env (st,ExpVal env' (Exp e) ec locs p,c) =
  case e_step (env',(st.refs,st.ffi,st.ptr_eq_oracle),Exp e,ec) of
    Estep (env',(refs',ffi',po'),ev',ec') =>
      Dstep
        (st with <|refs := refs'; ffi := ffi'; ptr_eq_oracle := po'; |>,
         ExpVal env' ev' ec' locs p,c)
  | Eabort a => Dabort a
  | Estuck => Ddone -/
theorem decl_step_ExpVal_Exp {φ : Type} :
    ∀ env (st : state φ) env' e ec locs p c,
      decl_step env (st,smallStep.ExpVal env' (Exp e) ec locs p,c) =
      match e_step (env',(st.refs,st.ffi,st.ptr_eq_oracle),Exp e,ec) with
      | smallStep.Estep (env',(refs',ffi',po'),ev',ec') =>
          smallStep.Dstep
            ({ st with refs := refs', ffi := ffi', ptr_eq_oracle := po' },
             smallStep.ExpVal env' ev' ec' locs p,c)
      | Eabort a => Dabort a
      | Estuck => smallStep.Ddone := by
  intros
  rw [decl_step]
  split <;> rename_i h <;> rw [h]
  all_goals simp

/- HOL4: FST = λ(x,y,z). x -/
theorem FST_THM {α β γ : Type} :
    (Prod.fst : α × β × γ → α) = fun (x, y, z) => x := by
  rfl

/- HOL4: ∀ea eb.
    step_result_rel (Estep ea) (Estep eb) ∧
    ¬ is_Effi (estep ea)
  ⇒ step_result_rel (estep ea) (e_step eb) ∧
    ∀ffi. get_ffi (e_step eb) = SOME ffi ⇒ get_ffi (Estep eb) = SOME ffi -/
set_option maxHeartbeats 1400000 in
theorem step_result_rel_single {φ : Type} :
    ∀ ea (eb : smallStep.small_state φ),
        step_result_rel (Estep ea) (smallStep.Estep eb) ∧
        ¬ is_Effi (estep ea)
      → step_result_rel (estep ea) (e_step eb) ∧
        ∀ ffi, get_ffi (e_step eb) = some ffi → get_ffi (smallStep.Estep eb) = some ffi := by
  rintro ea eb ⟨hr,hn⟩
  cases hr with
  | step hc =>
    rename_i cs ds env st po ev ff
    have app (op en vs c d) (h : ctxt_rel c d)
        (ne : ¬ is_Effi (application op en (st,po) vs c)) :
        step_result_rel (application op en (st,po) vs c) (smallStep.application op en (st,ff,po) vs d) := by
      by_cases he : ∃ s, op = FFI s
      · obtain ⟨s,rfl⟩ := he
        rcases application_FFI_results s en (st,po) vs c with hx | hx | ⟨_,_,_,hx⟩
        · rw [(application_rel_FFI_type_error _ _ _ _ _ _ _ _).mp hx, hx]
          exact .err
        · rw [(application_rel_FFI_step _ _ _ _ _ _ _ _ _).mp hx, hx]
          exact .step h
        · rw [hx] at ne
          exact (ne trivial).elim
      exact application_rel _ _ _ _ _ _ _ _ ⟨fun s heq => he ⟨s,heq⟩,h⟩
    constructor
    · cases ev with
      | Exp x =>
        cases x <;> simp only [estep,e_step,push,smallStep.push,«return»,smallStep.«return»] at hn ⊢
        all_goals repeat' (split <;> try simp only [*] at hn ⊢)
        all_goals
          first
          | exact .err
          | exact .step hc
          | (apply step_result_rel.step; exact ⟨⟨by constructor,rfl⟩,hc⟩)
          | (apply app _ _ _ _ _ hc; assumption)
      | _ =>
        rcases cs with _ | ⟨⟨f,e⟩,c⟩ <;> rcases ds with _ | ⟨⟨g,en⟩,d⟩ <;>
          first | contradiction | exact .done | skip
        obtain ⟨⟨hf,he⟩,ht⟩ := hc
        dsimp only at hf he
        subst en
        cases hf
        case' r2 es => cases es
        case' r7 pes err => cases pes
        case' r9 es => cases es
        all_goals simp only [estep,e_step,exn_continue,«continue»,smallStep.«continue»,
          push,smallStep.push,«return»,smallStep.«return»] at hn ⊢
        all_goals repeat' (split <;> try simp only [*] at hn ⊢)
        all_goals
          first
          | exact .err
          | exact .step ht
          | (apply step_result_rel.step; exact ⟨⟨by constructor,rfl⟩,ht⟩)
          | (apply app _ _ _ _ _ ht; assumption)
    · intro f hf
      cases he : e_step (env,(st,ff,po),ev,ds) with
      | Estep b =>
        rw [he] at hf
        obtain ⟨e,⟨r,g,q⟩,v,d⟩ := b
        cases Option.some.inj hf
        apply Classical.byContradiction
        intro bad
        obtain ⟨s,a,n,cs',ws,_,_,bl,rfl,rfl,hl,ne,_⟩ :=
          e_step_ffi_changed _ _ _ _ _ _ _ _ _ _ _ _ ⟨he,fun h => bad (by rw [get_ffi,h])⟩
        rcases cs with _ | ⟨⟨fr,en⟩,c⟩
        · contradiction
        obtain ⟨⟨hfr,hen⟩,_⟩ := hc
        dsimp only at hfr hen
        cases hfr
        exact hn (by simp [estep,«continue»,application,hl,ne,is_Effi])
      | _ => rw [he] at hf; cases hf

/- HOL4: is_Dffi (dstep env dsta (ExpVal env' ev cs l p) dcs) ⇔
  is_Effi (estep (env',(dsta.refs,dsta.ptr_eq_oracle),ev,cs)) -/
theorem is_Dffi_eq_is_Effi_single :
    ∀ env dsta env' ev cs l p dcs,
      is_Dffi (dstep env dsta (ExpVal env' ev cs l p) dcs) ↔
      is_Effi (estep (env',(dsta.refs,dsta.ptr_eq_oracle),ev,cs)) := by
  intro env st e ev cs l p ds
  cases ev <;> cases cs <;> rw [dstep]
  all_goals
    first
    | rfl
    | (split <;> rename_i h <;> rw [h] <;> first | rfl | (rename_i s _ _ _ _ _ _ _; cases s <;> rfl))
    | (split <;> first | rfl | (split <;> rfl))
    | simp

/- HOL4: ∀dsta deva dcsa db env.
    dstep_result_rel (Dstep dsta deva dcsa) (Dstep db) ∧
    ¬is_Dffi (dstep env dsta deva dcsa)
  ⇒ dstep_result_rel (dstep env dsta deva dcsa) (decl_step env db) ∧
    ∀ffi. dget_ffi (decl_step env db) = SOME ffi ⇒ dget_ffi (Dstep db) = SOME ffi -/
set_option maxHeartbeats 1200000 in
theorem dstep_result_rel_single {φ : Type} :
    ∀ dsta deva dcsa (db : smallStep.small_decl_state φ) env,
        dstep_result_rel (Dstep dsta deva dcsa) (smallStep.Dstep db) ∧
        ¬is_Dffi (dstep env dsta deva dcsa)
      → dstep_result_rel (dstep env dsta deva dcsa) (decl_step env db) ∧
        ∀ ffi, dget_ffi (decl_step env db) = some ffi → dget_ffi (smallStep.Dstep db) = some ffi := by
  rintro d x ds db env ⟨hr,hn⟩
  cases hr with
  | step h =>
    rename_i st y
    obtain ⟨hs,hv⟩ := h
    have hd : d = dstate_of st := by
      cases d
      simp_all only [dstate_rel, dstate_of, dstate.mk.injEq]
    subst d
    cases hv with
    | decl =>
      rename_i a
      cases a <;> simp only [dstep,decl_step,dreturn,dpush,dstate_of]
      all_goals repeat' (split <;> try simp only [*])
      all_goals
        refine ⟨?_,fun _ h => ?_⟩
        · first
          | exact .err
          | exact .step ⟨by simp [dstate_rel],.env⟩
          | exact .step ⟨by simp [dstate_rel],.ev trivial⟩
        · first | exact h | cases h
    | env =>
      rcases ds with _ | ⟨f,cs⟩
      · exact ⟨.done,fun _ h => by cases h⟩
      cases f with
      | Cdmod _ _ ls | CdlocalL _ ls _ | CdlocalG _ _ ls =>
        cases ls <;> simp only [dstep,dcontinue,decl_step,smallStep.decl_continue,dpush,dreturn]
        all_goals exact ⟨.step ⟨hs,by constructor⟩,fun _ => id⟩
    | ev hc =>
      rename_i c b e v l p
      have ne := mt (is_Dffi_eq_is_Effi_single _ _ _ _ _ _ _ _).mpr hn
      have h := step_result_rel_single (e,(st.refs,st.ptr_eq_oracle),v,c)
        (e,(st.refs,st.ffi,st.ptr_eq_oracle),v,b) ⟨.step hc,ne⟩
      clear hn ne
      rcases c with _ | ⟨f,c⟩ <;> rcases b with _ | ⟨g,b⟩ <;> try contradiction
      all_goals
        cases v <;> simp only [dstep,decl_step,dstate_of,dreturn]
      all_goals
        first
        | (generalize estep _ = i at h ⊢
           generalize e_step _ = j at h ⊢
           obtain ⟨hi,hj⟩ := h
           cases hi with
           | step ht => exact ⟨.step ⟨by simp [dstate_rel],.ev ht⟩,hj⟩
           | err => exact ⟨.err,fun _ he => by cases he⟩
           | done => exact ⟨.done,fun _ he => by cases he⟩)
        | (repeat' (split <;> try simp only [*])
           all_goals
             first
             | exact ⟨.step ⟨hs,.env⟩,fun _ => id⟩
             | exact ⟨.raise,fun _ he => by cases he⟩
             | exact ⟨.err,fun _ he => by cases he⟩)

/- HOL4: ∀n dsta deva dcsa db env.
    dstep_result_rel (Dstep dsta deva dcsa) (Dstep db) ∧
    ¬ is_Dffi (step_n env n (Dstep dsta deva dcsa))
  ⇒ dstep_result_rel
      (step_n env n (Dstep dsta deva dcsa)) (step_n_cml env n (Dstep db))∧
    ∀ffi. dget_ffi (step_n_cml env n (Dstep db)) = SOME ffi
      ⇒ dget_ffi (Dstep db) = SOME ffi -/
theorem dstep_result_rel_n {φ : Type} :
    ∀ n dsta deva dcsa (db : smallStep.small_decl_state φ) env,
        dstep_result_rel (Dstep dsta deva dcsa) (smallStep.Dstep db) ∧
        ¬ is_Dffi (step_n env n (Dstep dsta deva dcsa))
      → dstep_result_rel
          (step_n env n (Dstep dsta deva dcsa)) (step_n_cml env n (smallStep.Dstep db))∧
        ∀ ffi, dget_ffi (step_n_cml env n (smallStep.Dstep db)) = some ffi
          → dget_ffi (smallStep.Dstep db) = some ffi := by
  intro n
  induction n with
  | zero => exact fun _ _ _ _ _ h => ⟨h.1, fun _ => id⟩
  | succ n ih =>
    intro st ev ds db env h
    rw [step_n, step_n_cml]
    rw [step_n] at h
    have hn : ¬ is_Dffi (dstep env st ev ds) := by
      intro he
      apply h.2
      generalize dstep env st ev ds = r at he ⊢
      cases r <;> first | contradiction | (cases n <;> exact he)
    obtain ⟨hr, hf⟩ := dstep_result_rel_single st ev ds db env ⟨h.1, hn⟩
    have hx := h.2
    generalize dstep env st ev ds = x at hr hx ⊢
    generalize decl_step env db = y at hr hf ⊢
    cases hr with
    | step h' =>
      obtain ⟨ha,hb⟩ := ih _ _ _ _ env ⟨.step h', hx⟩
      exact ⟨ha, fun f h => hf f (hb f h)⟩
    | done => cases n <;> exact ⟨.done, hf⟩
    | raise => cases n <;> exact ⟨.raise, hf⟩
    | err => cases n <;> exact ⟨.err, hf⟩

/- HOL4: estep ea = Effi (ExtCall s) conf ws lnum env st cs ⇔
  ∃env' conf' b.
    conf = MAP (λc. n2w (ORD c)) (explode conf') ∧
    ea = (env',st,Val (Litv (StrLit conf')),
            (Capp (FFI s) [Loc b lnum] [],env)::cs) ∧
    store_lookup lnum (FST st) = SOME (W8array ws) ∧ s ≠ «» -/
end itree_semanticsEquiv
namespace Aux.M8PartB
open HOL semanticPrimitives itree_semantics ast ffi mlstring

set_option maxHeartbeats 1000000 in
theorem effi_inv :
    ∀ ea name conf ws n env st cs,
      estep ea = Effi name conf ws n env st cs →
      ∃ s e a b, name = ExtCall s ∧ conf = MAP (fun c => n2w (ORD c)) (explode a) ∧
        ea = (e,st,smallStep.Val (Litv (StrLit a)), (Capp (FFI s) [Loc b n] [],env)::cs) ∧
        store_lookup n st.1 = some (W8array ws) ∧ s ≠ mlit "" := by
  rintro ⟨e,st,ev,c⟩ name conf ws n env st' cs h
  have app (op en sto vs ctx) (he : application op en sto vs ctx = Effi name conf ws n env st' cs) :
      ∃ s a b, name = ExtCall s ∧ op = FFI s ∧ en = env ∧ sto = st' ∧ ctx = cs ∧
        vs = [Litv (StrLit a), Loc b n] ∧ conf = MAP (fun c => n2w (ORD c)) (explode a) ∧
        store_lookup n sto.1 = some (W8array ws) ∧ s ≠ mlit "" := by
    unfold application at he
    split at he <;> repeat' first | contradiction | split at he
    all_goals
      first
      | cases he
      | skip
    all_goals exact ⟨_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by assumption,by assumption⟩
  cases ev with
  | Exp x =>
    cases x <;> simp only [estep] at h <;> repeat' first | contradiction | split at h
    all_goals
      first
      | (obtain ⟨_,_,_,_,_,_,_,_,bad,_⟩ := app _ _ _ _ _ h; cases bad)
      | cases h
  | Exn x =>
    rw [estep] at h
    unfold exn_continue at h
    split at h <;> cases h
  | Val x =>
    rw [estep] at h
    unfold «continue» at h
    split at h <;> repeat' first | contradiction | split at h
    all_goals
      first
      | (obtain ⟨s,a,b,rfl,rfl,rfl,rfl,rfl,he,rfl,hs,hn⟩ := app _ _ _ _ _ h
         cases he
         exact ⟨s,e,a,b,rfl,rfl,rfl,hs,hn⟩)
      | cases h

set_option maxHeartbeats 800000 in
theorem dffi_inv :
    ∀ env st dev ds st' name w z n e c l p ds',
      dstep env st dev ds = Dffi st' (name,w,z,n,e,c) l p ds' →
      ∃ s a conf b, name = ExtCall s ∧ st = st' ∧ ds = ds' ∧
        dev = ExpVal a (smallStep.Val (Litv (StrLit conf))) ((Capp (FFI s) [Loc b n] [],e)::c) l p ∧
        w = MAP (fun x => n2w (ORD x)) (explode conf) ∧
        store_lookup n st.refs = some (W8array z) ∧ s ≠ mlit "" := by
  intro env st dev ds st' name w z n e c l p ds' h
  cases dev with
  | Env a =>
    rw [dstep] at h
    unfold dcontinue at h
    split at h <;> cases h
  | Decl d =>
    cases d <;> simp only [dstep] at h <;> repeat' first | contradiction | split at h
    all_goals cases h
  | ExpVal a ev ec loc pat =>
    cases ev <;> cases ec <;> simp only [dstep] at h <;> repeat' first | contradiction | split at h
    all_goals cases h
    all_goals
      rename_i he
      obtain ⟨s,e',conf,b,rfl,hw,ha,hs,hn⟩ := effi_inv _ _ _ _ _ _ _ _ he
      simp only [Prod.mk.injEq, reduceCtorEq, List.cons.injEq, smallStep.exp_val_exn.Val.injEq,
        false_and, and_false] at ha
    all_goals
      rcases ha with ⟨rfl,⟨hr,hp⟩,hx,hy,rfl⟩
      subst_vars
      exact ⟨s,_,conf,b,rfl,rfl,rfl,rfl,rfl,hs,hn⟩

open itree_semanticsProps hiding interp
open smallStep (decl_step Dabort)

theorem ffi_decl_compute {φ : Type} (dstb : state φ) (env en eenv : sem_env v) (a s : mlstring.mlstring)
    (lnum : Nat) (b : Prop) (cs2 : List smallStep.ctxt) (locs : ast.locs) (pat : ast.pat)
    (dcsb : smallStep.decl_ctxt) (ws : List word8)
    (hs : store_lookup lnum dstb.refs = some (W8array ws)) (hn : s ≠ mlit "") :
    decl_step env (dstb, smallStep.ExpVal en (smallStep.Val (Litv (StrLit a)))
      ((smallStep.Capp (FFI s) [Loc b lnum] () [], eenv)::cs2) locs pat, dcsb) =
      match dstb.ffi.oracle (ExtCall s) dstb.ffi.ffi_state (MAP (n2w ∘ ORD) (explode a)) ws with
            | Oracle_return ffi' ws' =>
                if LENGTH ws' ≠ LENGTH ws then
                  Dabort (Rffi_error (Final_event (ExtCall s) (MAP (n2w ∘ ORD) (explode a)) ws FFI_failed))
                else
                  smallStep.Dstep (
                    { dstb with
                      refs := LUPDATE (W8array ws') lnum dstb.refs,
                      ffi := { dstb.ffi with
                        ffi_state := ffi',
                        io_events := dstb.ffi.io_events ++
                                     [IO_event (ExtCall s) (MAP (n2w ∘ ORD) (explode a)) (ZIP (ws,ws'))]
                        }
                      },
                    smallStep.ExpVal eenv (smallStep.Val (Conv none [])) cs2 locs pat, dcsb)
            | Oracle_final outcome =>
                Dabort (Rffi_error (Final_event (ExtCall s) (MAP (n2w ∘ ORD) (explode a)) ws outcome)) := by
  have hk : lnum < LENGTH dstb.refs ∧ EL lnum dstb.refs = W8array ws := by
    simpa [store_lookup] using hs
  have empty : implode [] = mlit "" := by rfl
  have eqn : semanticPrimitives.do_app (dstb.refs,dstb.ffi) (FFI s) [Litv (StrLit a),Loc b lnum] =
      match store_lookup lnum dstb.refs with
      | some (W8array xs) =>
        match call_FFI dstb.ffi (ExtCall s) (MAP (n2w ∘ ORD) (explode a)) xs with
        | FFI_return f ys =>
          match store_assign lnum (W8array ys) dstb.refs with
          | some r => some ((r,f), semanticPrimitives.Rval (Conv none []))
          | none => none
        | FFI_final ev => some ((dstb.refs,dstb.ffi), Rerr (Rabort (Rffi_error ev)))
      | _ => none := by rfl
  simp only [decl_step, smallStep.e_step, smallStep.«continue», smallStep.application,
    eqn, hs, call_FFI, empty, if_pos (show ExtCall s ≠ ExtCall (mlit "") by simpa using hn)]
  cases dstb.ffi.oracle (ExtCall s) dstb.ffi.ffi_state (MAP (n2w ∘ ORD) (explode a)) ws with
  | Oracle_final out => rfl
  | Oracle_return f ys =>
    by_cases h : LENGTH ys = LENGTH ws <;>
      simp [h, store_assign, hk.1, hk.2, store_v_same_type, smallStep.«return»]

end Aux.M8PartB
namespace itree_semanticsEquiv
open HOL semanticPrimitives itree_semantics ast ffi mlstring smallStepProps
open itree_semanticsProps hiding interp
open smallStep (decl_step decl_step_reln e_step Eabort Estuck Dabort)
open smallStep (Exp Val small_eval_dec empty_dec_env)
open primTypes (prim_sem_env)

theorem estep_to_Effi :
    ∀ ea s conf ws lnum env st cs,
      estep ea = Effi (ExtCall s) conf ws lnum env st cs ↔
      ∃ env' conf' b,
        conf = MAP (fun c => n2w (ORD c)) (explode conf') ∧
        ea = (env',st,smallStep.Val (Litv (StrLit conf')),
                (Capp (FFI s) [Loc b lnum] [],env)::cs) ∧
        store_lookup lnum (Prod.fst st) = some (W8array ws) ∧ s ≠ (mlit "") := by
  intros
  constructor
  · intro h
    obtain ⟨s,e,a,b,he,hs⟩ := Aux.M8PartB.effi_inv _ _ _ _ _ _ _ _ h
    cases he
    exact ⟨e,a,b,hs⟩
  · rintro ⟨e,a,b,rfl,rfl,h,hn⟩
    simp [estep, «continue», application, h, hn, Function.comp_def]

/- HOL4: dstep env dst dev dcs =
  Dffi dst' (ExtCall s,ws1,ws2,lnum,env',cs) locs pat dcs' ⇔
  ∃env'' conf b.
    dst = dst' ∧ dcs = dcs' ∧
    dev = ExpVal env'' (Val (Litv (StrLit conf)))
            ((Capp (FFI s) [Loc b lnum] [],env')::cs) locs pat ∧
    ws1 = MAP (λc. n2w (ORD c)) (explode conf) ∧
    store_lookup lnum dst.refs = SOME (W8array ws2) ∧ s ≠ «» -/
theorem dstep_to_Dffi :
    ∀ env dst dev dcs dst' s ws1 ws2 lnum env' cs locs pat dcs',
      dstep env dst dev dcs =
      Dffi dst' (ExtCall s,ws1,ws2,lnum,env',cs) locs pat dcs' ↔
      ∃ env'' conf b,
        dst = dst' ∧ dcs = dcs' ∧
        dev = ExpVal env'' (smallStep.Val (Litv (StrLit conf)))
                ((Capp (FFI s) [Loc b lnum] [],env')::cs) locs pat ∧
        ws1 = MAP (fun c => n2w (ORD c)) (explode conf) ∧
        store_lookup lnum dst.refs = some (W8array ws2) ∧ s ≠ (mlit "") := by
  intros
  constructor
  · intro h
    obtain ⟨s,e,a,b,he,hs⟩ := Aux.M8PartB.dffi_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
    cases he
    exact ⟨e,a,b,hs⟩
  · rintro ⟨e,a,b,rfl,rfl,rfl,rfl,h,hn⟩
    simp [dstep,estep, «continue», application, h, hn, Function.comp_def]

/- HOL4: decl_step env (dst2, dev2, dcs) = Dstep (dst2', dev2', dcs') ∧
  dst2.ffi ≠ dst2'.ffi ∧
  dstate_rel dst1 dst2 ∧ deval_rel dev1 dev2 ⇒
  ∃env' env'' conf s lnum ccs locs pat ws b.
    dev1 = ExpVal env' (Val $ Litv $ StrLit conf)
            ((Capp (FFI s) [Loc b lnum] [], env'') :: ccs) locs pat ∧
    store_lookup lnum dst1.refs = SOME (W8array ws) ∧
    dstep env dst1 dev1 dcs = Dffi dst1
      (ExtCall s,MAP (λc. n2w $ ORD c) (explode conf),ws,lnum,env'',ccs)
      locs pat dcs' -/
theorem decl_step_ffi_changed_dstep_to_Dffi {φ : Type} :
    ∀ env (dst2 : state φ) dev2 dcs dst2' dev2' dcs' dst1 dev1,
      decl_step env (dst2, dev2, dcs) = smallStep.Dstep (dst2', dev2', dcs') ∧
      dst2.ffi ≠ dst2'.ffi ∧
      dstate_rel dst1 dst2 ∧ deval_rel dev1 dev2 →
      ∃ env' env'' conf s lnum ccs locs pat ws b,
        dev1 = ExpVal env' (smallStep.Val (Litv (StrLit conf)))
                ((Capp (FFI s) [Loc b lnum] [], env'') :: ccs) locs pat ∧
        store_lookup lnum dst1.refs = some (W8array ws) ∧
        dstep env dst1 dev1 dcs = Dffi dst1
          (ExtCall s,MAP (fun c => n2w (ORD c)) (explode conf),ws,lnum,env'',ccs)
          locs pat dcs' := by
  rintro env st dev ds t y cs d x ⟨he,hn,hs,hx⟩
  obtain ⟨a,conf,s,n,b,ec,l,p,ws,_,_,bl,rfl,hl,ne,_,_,_,_,rfl⟩ :=
    decl_step_ffi_changed _ _ _ _ _ _ _ ⟨he,hn⟩
  cases hx with
  | ev hc =>
    rename_i c
    rcases c with _ | ⟨⟨fr,en⟩,c⟩
    · contradiction
    obtain ⟨⟨hf,hen⟩,ht⟩ := hc
    dsimp only at hf hen
    cases hf
    subst en
    rw [← hs.1] at hl
    refine ⟨a,b,conf,s,n,c,l,p,ws,bl,rfl,hl,?_⟩
    exact (dstep_to_Dffi _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨a,conf,bl,rfl,rfl,rfl,rfl,hl,ne⟩

/- HOL4: ∀dsta deva dcsa db env dsta' s ws1 ws2 n env' cs ffi_call locs pat dcsa'.
    dstep_result_rel (Dstep dsta deva dcsa) (Dstep db) ∧
    dstep env dsta deva dcsa =
    Dffi dsta' (ExtCall s,ws1,ws2,n,env',cs) locs pat dcsa'
  ⇒ ∃ffi.
      dget_ffi (Dstep db) = SOME ffi ∧
      ((∃ffi'. dget_ffi (decl_step env db) = SOME ffi' ∧ ffi' ≠ ffi) ∨
       (∃outcome.
          decl_step env db =
          Dabort (Rffi_error $ Final_event (ExtCall s) ws1 ws2 outcome))) -/
theorem dstep_result_rel_single_FFI {φ β : Type} :
    ∀ dsta deva dcsa (db : smallStep.small_decl_state φ) env dsta' s ws1 ws2 n env' cs (ffi_call : β) locs pat dcsa',
        dstep_result_rel (Dstep dsta deva dcsa) (smallStep.Dstep db) ∧
        dstep env dsta deva dcsa =
        Dffi dsta' (ExtCall s,ws1,ws2,n,env',cs) locs pat dcsa'
      → ∃ ffi,
          dget_ffi (smallStep.Dstep db) = some ffi ∧
          ((∃ ffi', dget_ffi (decl_step env db) = some ffi' ∧ ffi' ≠ ffi) ∨
           (∃ outcome,
              decl_step env db =
              Dabort (Rffi_error (Final_event (ExtCall s) ws1 ws2 outcome)))) := by
  rintro d v ds ⟨t,y,dt⟩ env d' s w z n e c _ l p ds' ⟨hr,he⟩
  obtain ⟨a,x,b,rfl,rfl,rfl,rfl,hs,hn⟩ := (dstep_to_Dffi _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp he
  cases hr with
  | step h =>
    obtain ⟨hst,hdev⟩ := h
    cases hdev with
    | ev hc =>
      rename_i cs2
      rcases cs2 with _ | ⟨⟨fr,en⟩,cs2⟩
      · contradiction
      obtain ⟨⟨hf,hen⟩,ht⟩ := hc
      dsimp only at hf hen
      cases hf
      subst en
      have hl := hs
      rw [hst.1] at hl
      refine ⟨t.ffi,rfl,?_⟩
      rw [Aux.M8PartB.ffi_decl_compute t env a e x s n b cs2 l p ds z hl hn]
      split
      · split
        · exact .inr ⟨_,rfl⟩
        · refine .inl ⟨_,rfl,?_⟩
          intro bad
          have len := congrArg (fun f : ffi_state φ => f.io_events.length) bad
          simp at len
      · exact .inr ⟨_,rfl⟩

/- HOL4: ∀ea eb.
    step_result_rel (Estep ea) (Estep eb) ∧
    e_step eb = Eabort (Rffi_error (Final_event s conf ws outcome))
  ⇒ ∃lnum env. estep ea =
    Effi s conf ws lnum env (FST $ SND ea) (TL $ SND $ SND $ SND $ ea) -/
theorem step_result_rel_single_FFI_error {φ : Type} :
    ∀ s conf ws outcome,
      ∀ ea (eb : smallStep.small_state φ),
        step_result_rel (Estep ea) (smallStep.Estep eb) ∧
        e_step eb = Eabort (Rffi_error (Final_event s conf ws outcome))
      → ∃ lnum env, estep ea =
        Effi s conf ws lnum env ea.2.1 (TL ea.2.2.2) := by
  rintro s conf ws out ea eb ⟨hr,he⟩
  have hy : is_Effi (estep ea) := by
    apply Classical.byContradiction
    intro hn
    have hh := (step_result_rel_single ea eb ⟨hr,hn⟩).1
    rw [he] at hh
    generalize estep ea = r at hh
    cases hh
  obtain ⟨name,w,z,n,e,st',c,h⟩ := (is_Effi_def _).mp hy
  obtain ⟨a0,a,b,rfl,rfl,hl,hn⟩ := (estep_to_Effi _ _ _ _ _ _ _ _).mp h
  obtain ⟨st,po⟩ := st'
  cases hr with
  | step hc =>
    rename_i ds ff
    rcases ds with _ | ⟨⟨fr,en⟩,ds⟩
    · contradiction
    obtain ⟨⟨hf,hen⟩,ht⟩ := hc
    dsimp only at hf hen hl
    cases hf
    subst en
    have eqn : semanticPrimitives.do_app (st,ff) (FFI name) [Litv (StrLit a),Loc b n] =
        match store_lookup n st with
        | some (W8array xs) =>
          match call_FFI ff (ExtCall name) (MAP (n2w ∘ ORD) (explode a)) xs with
          | FFI_return f ys =>
            match store_assign n (W8array ys) st with
            | some r => some ((r,f), semanticPrimitives.Rval (Conv none []))
            | none => none
          | FFI_final ev => some ((st,ff), Rerr (Rabort (Rffi_error ev)))
        | _ => none := by rfl
    have empty : implode [] = mlit "" := by rfl
    simp only [e_step,smallStep.«continue»,smallStep.application,eqn,hl,call_FFI,empty,
      if_pos (show ExtCall name ≠ ExtCall (mlit "") by simpa using hn)] at he
    cases ho : ff.oracle (ExtCall name) ff.ffi_state (MAP (n2w ∘ ORD) (explode a)) z with
    | Oracle_final o =>
      rw [ho] at he
      cases he
      exact ⟨n,e,h⟩
    | Oracle_return f ys =>
      rw [ho] at he
      by_cases hlen : LENGTH ys = LENGTH z
      · cases hb : store_assign n (W8array ys) st <;> simp [hlen,hb,smallStep.«return»] at he
      · simp [hlen] at he
        rcases he with ⟨rfl,rfl,rfl,rfl⟩
        exact ⟨n,e,h⟩

/- HOL4: ∀dsta deva dcsa dstb devb dcsb env dsta' s conf ws lnum eenv cs1 locs pat
   dcsa'.
    dstep_result_rel (Dstep dsta deva dcsa) (Dstep (dstb, devb, dcsb)) ∧
    dstep env dsta deva dcsa =
    Dffi dsta' (ExtCall s,conf,ws,lnum,eenv,cs1) locs pat dcsa'
  ⇒ ∃env' ffi conf' cs2 b.
      conf = MAP (λc. n2w (ORD c)) (explode conf') ∧
      deva = ExpVal env' (Val (Litv $ StrLit conf'))
              ((Capp (FFI s) [Loc b lnum] [], eenv)::cs1) locs pat ∧
      devb = ExpVal env' (Val (Litv $ StrLit conf'))
              ((Capp (FFI s) [Loc b lnum] () [], eenv)::cs2) locs pat ∧
      store_lookup lnum dsta.refs = SOME (W8array ws) ∧ s ≠ «» ∧
      dget_ffi (Dstep (dstb, devb, dcsb)) = SOME ffi ∧
      decl_step env (dstb, devb, dcsb) =
        case ffi.oracle (ExtCall s) ffi.ffi_state conf ws of
        | Oracle_return ffi' ws' =>
            if LENGTH ws' ≠ LENGTH ws then
              Dabort (Rffi_error $ Final_event (ExtCall s) conf ws FFI_failed)
            else
              Dstep (
                dstb with <|
                  refs := LUPDATE (W8array ws') lnum dstb.refs;
                  ffi := dstb.ffi with <|
                    ffi_state := ffi';
                    io_events := dstb.ffi.io_events ++
                                 [IO_event (ExtCall s) conf (ZIP (ws,ws'))]
                    |>
                  |>,
                ExpVal eenv (Val $ Conv NONE []) cs2 locs pat, dcsb)
        | Oracle_final outcome =>
            Dabort (Rffi_error $ Final_event (ExtCall s) conf ws outcome) -/
theorem dstep_result_rel_single_FFI_strong {φ : Type} :
    ∀ dsta deva dcsa (dstb : state φ) devb dcsb env dsta' s conf ws lnum eenv cs1 locs pat dcsa',
        dstep_result_rel (Dstep dsta deva dcsa) (smallStep.Dstep (dstb, devb, dcsb)) ∧
        dstep env dsta deva dcsa =
        Dffi dsta' (ExtCall s,conf,ws,lnum,eenv,cs1) locs pat dcsa'
      → ∃ env' ffi conf' cs2 b,
          conf = MAP (fun c => n2w (ORD c)) (explode conf') ∧
          deva = ExpVal env' (smallStep.Val (Litv (StrLit conf')))
                  ((Capp (FFI s) [Loc b lnum] [], eenv)::cs1) locs pat ∧
          devb = smallStep.ExpVal env' (smallStep.Val (Litv (StrLit conf')))
                  ((smallStep.Capp (FFI s) [Loc b lnum] () [], eenv)::cs2) locs pat ∧
          store_lookup lnum dsta.refs = some (W8array ws) ∧ s ≠ (mlit "") ∧
          dget_ffi (smallStep.Dstep (dstb, devb, dcsb)) = some ffi ∧
          decl_step env (dstb, devb, dcsb) =
            match ffi.oracle (ExtCall s) ffi.ffi_state conf ws with
            | Oracle_return ffi' ws' =>
                if LENGTH ws' ≠ LENGTH ws then
                  Dabort (Rffi_error (Final_event (ExtCall s) conf ws FFI_failed))
                else
                  smallStep.Dstep (
                    { dstb with
                      refs := LUPDATE (W8array ws') lnum dstb.refs,
                      ffi := { dstb.ffi with
                        ffi_state := ffi',
                        io_events := dstb.ffi.io_events ++
                                     [IO_event (ExtCall s) conf (ZIP (ws,ws'))]
                        }
                      },
                    smallStep.ExpVal eenv (smallStep.Val (Conv none [])) cs2 locs pat, dcsb)
            | Oracle_final outcome =>
                Dabort (Rffi_error (Final_event (ExtCall s) conf ws outcome)) := by
  rintro d v ds t y dt env d' s w z n e c l p ds' ⟨hr,he⟩
  obtain ⟨a,x,b,rfl,rfl,rfl,rfl,hs,hn⟩ := (dstep_to_Dffi _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp he
  cases hr with
  | step h =>
    obtain ⟨hst,hdev⟩ := h
    cases hdev with
    | ev hc =>
      rename_i cs2
      rcases cs2 with _ | ⟨⟨fr,en⟩,cs2⟩
      · contradiction
      obtain ⟨⟨hf,hen⟩,ht⟩ := hc
      dsimp only at hf hen
      cases hf
      subst en
      have hl := hs
      rw [hst.1] at hl
      exact ⟨a,t.ffi,x,cs2,b,rfl,rfl,rfl,hs,hn,rfl,
        Aux.M8PartB.ffi_decl_compute t env a e x s n b cs2 l p ds z hl hn⟩

/- HOL4: ∀dsta deva dcsa dstb devb dcsb.
    dstep_result_rel (Dstep dsta deva dcsa) (Dstep (dstb,devb,dcsb)) ∧
    decl_step env (dstb,devb,dcsb) =
    Dabort (Rffi_error (Final_event (ExtCall s) conf ws outcome))
  ⇒ ∃lnum env' cs locs pat.
      dstep env dsta deva dcsa =
      Dffi dsta (ExtCall s,conf,ws,lnum,env',cs) locs pat dcsa -/
theorem dstep_result_rel_single_FFI_error {φ : Type} :
    ∀ env s conf ws outcome,
      ∀ dsta deva dcsa (dstb : state φ) devb dcsb,
        dstep_result_rel (Dstep dsta deva dcsa) (smallStep.Dstep (dstb,devb,dcsb)) ∧
        decl_step env (dstb,devb,dcsb) =
        Dabort (Rffi_error (Final_event (ExtCall s) conf ws outcome))
      → ∃ lnum env' cs locs pat,
          dstep env dsta deva dcsa =
          Dffi dsta (ExtCall s,conf,ws,lnum,env',cs) locs pat dcsa := by
  rintro env s conf ws out d x ds t y cs ⟨hr,he⟩
  have hy : is_Dffi (dstep env d x ds) := by
    apply Classical.byContradiction
    intro hn
    have hh := (dstep_result_rel_single _ _ _ _ env ⟨hr,hn⟩).1
    rw [he] at hh
    generalize dstep env d x ds = r at hh
    cases hh
  obtain ⟨st,name,⟨w,z,n,e,c⟩,l,p,ds',h⟩ := (is_Dffi_def _).mp hy
  obtain ⟨a,f,conf',cs',b,hw,hx,hy',hl,hn,hf,hs⟩ :=
    dstep_result_rel_single_FFI_strong _ _ _ _ _ _ env _ _ _ _ _ _ _ _ _ _ ⟨hr,h⟩
  obtain ⟨_,_,_,rfl,rfl,_⟩ := (dstep_to_Dffi _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp h
  rw [hs] at he
  repeat' split at he
  all_goals cases he
  all_goals exact ⟨n,e,c,l,p,h⟩

/- HOL4: ∀dsta deva dcsa d2 env.
    (∀ffi. dget_ffi (decl_step env d2) = SOME ffi ⇒ dget_ffi (Dstep d2) = SOME ffi) ∧
    (∀a. decl_step env d2 ≠ Dabort (Rffi_error a)) ∧
    dstep_result_rel (Dstep dsta deva dcsa) (Dstep d2)
    ⇒ dstep_result_rel (dstep env dsta deva dcsa) (decl_step env d2) -/
theorem dstep_result_rel_single' {φ : Type} :
    ∀ dsta deva dcsa (d2 : smallStep.small_decl_state φ) env,
        (∀ ffi, dget_ffi (decl_step env d2) = some ffi → dget_ffi (smallStep.Dstep d2) = some ffi) ∧
        (∀ a, decl_step env d2 ≠ Dabort (Rffi_error a)) ∧
        dstep_result_rel (Dstep dsta deva dcsa) (smallStep.Dstep d2)
        → dstep_result_rel (dstep env dsta deva dcsa) (decl_step env d2) := by
  rintro st ev ds db env ⟨hf, ha, hr⟩
  apply (dstep_result_rel_single st ev ds db env ⟨hr, ?_⟩).1
  intro he
  obtain ⟨st', s, ⟨w,z,n,e,c⟩, l,p,cs,h⟩ := (is_Dffi_def _).mp he
  obtain ⟨f, h₀, ⟨g,h₁,ne⟩ | ⟨out, h₁⟩⟩ :=
    dstep_result_rel_single_FFI st ev ds db env st' s w z n e c () l p cs ⟨hr,h⟩
  · exact ne (Option.some.inj ((hf g h₁).symm.trans h₀))
  · exact ha _ h₁

/- HOL4: ∀n dsta deva dcsa db env.
    dget_ffi (step_n_cml env n (Dstep db)) = dget_ffi (Dstep db) ∧
    dstep_result_rel (Dstep dsta deva dcsa) (Dstep db)
  ⇒ dstep_result_rel
      (step_n env n (Dstep dsta deva dcsa)) (step_n_cml env n (Dstep db)) -/
theorem dstep_result_rel_n' {φ : Type} :
    ∀ n dsta deva dcsa (db : smallStep.small_decl_state φ) env,
        dget_ffi (step_n_cml env n (smallStep.Dstep db)) = dget_ffi (smallStep.Dstep db) ∧
        dstep_result_rel (Dstep dsta deva dcsa) (smallStep.Dstep db)
      → dstep_result_rel
          (step_n env n (Dstep dsta deva dcsa)) (step_n_cml env n (smallStep.Dstep db)) := by
  intro n st ev ds db env
  letI : Nonempty φ := ⟨db.1.ffi.ffi_state⟩
  induction n with
  | zero => exact fun h => h.2
  | succ n ih =>
    rintro ⟨h,hr⟩
    obtain ⟨last, hl⟩ : ∃ last, step_n_cml env (n+1) (smallStep.Dstep db) = smallStep.Dstep last := by
      cases hh : step_n_cml env (n+1) (smallStep.Dstep db) <;> rw [hh] at h <;>
        first | exact ⟨_,rfl⟩ | cases h
    rw [hl] at h
    have hp := step_n_cml_preserved_FFI _ _ _ _ ⟨hl,h⟩ n (Nat.lt_succ_self n)
    have hi := ih ⟨hp.trans h,hr⟩
    rw [(step_n_alt_def _ _ _).2, hl]
    rw [(step_n_cml_alt_def _ _ _).2] at hl
    generalize step_n env n (Dstep st ev ds) = x at hi ⊢
    generalize step_n_cml env n (smallStep.Dstep db) = y at hi hp hl
    cases hi with
    | step h' =>
      dsimp only at hl ⊢
      rw [← hl]
      apply dstep_result_rel_single' _ _ _ _ env
      refine ⟨?_, ?_, .step h'⟩
      · rw [hl, hp]
        exact fun _ => id
      · rw [hl]
        intro a hbad
        cases hbad
    | _ => cases hl

/- HOL4: dstate_rel dst st ∧ deval_rel deva devb ⇒
  (
    interp env (Dstep dst deva dcs) = Ret Termination ⇔
    (∃v st'. small_eval_dec env (st,devb,dcs) (st', Rval v) ∧ st.ffi = st'.ffi) ∨
    (∃v st'. small_eval_dec env (st,devb,dcs) (st', Rerr (Rraise v)) ∧
             st.ffi = st'.ffi)
  ) -/
end itree_semanticsEquiv
namespace Aux.M8PartB
open HOL semanticPrimitives itree_semantics ast ffi mlstring smallStepProps itree_semanticsEquiv
open itree_semanticsProps hiding interp
open smallStep (decl_step decl_step_reln e_step Eabort Estuck Dabort)
open smallStep (Exp Val small_eval_dec empty_dec_env)

theorem halt_choice (env e) :
    (step_until_halt env e = .Div ∧ ∀ n, ¬ is_halt (step_n env n e)) ∨
    ∃ n, is_halt (step_n env n e) ∧
      step_until_halt env e = match step_n env n e with
        | .Dtype_error => .Err
        | .Dffi st ev l p c => .Act st ev l p c
        | _ => .Ret := by
  unfold step_until_halt option_some
  by_cases h : ∃ n, is_halt (step_n env n e)
  · rw [dif_pos h]
    exact .inr ⟨_,Classical.epsilon_spec h,rfl⟩
  · rw [dif_neg h]
    exact .inl ⟨rfl,fun n hn => h ⟨n,hn⟩⟩

theorem interp_classify (env e) :
    (interp env e = itree.Ret Termination ↔
      ∃ n, step_n env n e = Ddone ∨ ∃ x, step_n env n e = Draise x) ∧
    (interp env e = itree.Ret Error ↔ ∃ n, step_n env n e = Dtype_error) ∧
    (interp env e = itree.Div ↔ ∀ n, ¬ is_halt (step_n env n e)) := by
  rw [itree_semanticsProps.interp]
  rcases halt_choice env e with ⟨hd,hn⟩ | ⟨n,hn,he⟩
  · rw [hd]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨fun _ => hn,fun _ => rfl⟩⟩
    · intro h; cases congrArg (fun t => t.obs []) h
    · rintro ⟨i,hi|⟨x,hi⟩⟩ <;> exact (hn i (by rw [hi]; trivial)).elim
    · intro h; cases congrArg (fun t => t.obs []) h
    · rintro ⟨i,hi⟩; exact (hn i (by rw [hi]; trivial)).elim
  · have term : (∃ i, step_n env i e = Ddone ∨ ∃ x, step_n env i e = Draise x) ↔
        (step_n env n e = Ddone ∨ ∃ x, step_n env n e = Draise x) := by
      constructor
      · rintro ⟨i,hi|⟨x,hi⟩⟩
        · exact .inl ((is_halt_step_n_eq n i env e ⟨hn,by rw [hi]; trivial⟩).trans hi)
        · exact .inr ⟨x,(is_halt_step_n_eq n i env e ⟨hn,by rw [hi]; trivial⟩).trans hi⟩
      exact fun h => ⟨n,h⟩
    have err : (∃ i, step_n env i e = Dtype_error) ↔ step_n env n e = Dtype_error := by
      constructor
      · rintro ⟨i,hi⟩
        exact (is_halt_step_n_eq n i env e ⟨hn,by rw [hi]; trivial⟩).trans hi
      exact fun h => ⟨n,h⟩
    rw [he,term,err,iff_false_intro (show ¬∀ i, ¬is_halt (step_n env i e) from fun h => h n hn)]
    generalize step_n env n e = r at hn ⊢
    cases r <;> try contradiction
    all_goals
      simp only [itree.Ret,itree.Div,itree.Vis,itree.itree.mk.injEq,reduceCtorEq,
        exists_false,or_false,false_or,true_or,iff_false,iff_true, true_iff, and_true,true_and,exists_eq',
        dstep_result.Draise.injEq]
      repeat' constructor
      all_goals first | rfl | trivial | (intro h; cases congrFun h [])

theorem stop_transfer {φ : Type} (env d x ds) (st : state φ) (y)
    (h : dstate_rel d st ∧ deval_rel x y)
    (P : dstep_result → Prop) (Q : smallStep.decl_step_result φ → Prop)
    (hp : ∀ r, P r → is_halt r ∧ ¬is_Dffi r)
    (hq : ∀ a b, dstep_result_rel a b → (P a ↔ Q b))
    (hsq : ∀ db, ¬Q (.Dstep db))
    (ha : ∀ ev, ¬Q (Dabort (Rffi_error ev))) :
    (∃ n, P (step_n env n (Dstep d x ds))) ↔
      ∃ n t v c, step_n_cml env n (smallStep.Dstep (st,y,ds)) = smallStep.Dstep (t,v,c) ∧
        st.ffi = t.ffi ∧ Q (decl_step env (t,v,c)) := by
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨m,_,hm,hmin⟩ := is_halt_step_n_min _ _ _ (hp _ hn).1
    rw [← hm] at hn
    cases m with
    | zero => exact False.elim (hp _ hn).1
    | succ m =>
      have hn' := hmin m (Nat.lt_succ_self m)
      rw [(step_n_alt_def _ _ _).2] at hn
      have ne : ¬is_Dffi (step_n env m (Dstep d x ds)) := by
        generalize step_n env m (Dstep d x ds) = r at hn' ⊢
        cases r <;> first | exact (hn' trivial).elim | exact id
      obtain ⟨hr,hf⟩ := dstep_result_rel_n m _ _ _ (st,y,ds) env ⟨.step h,ne⟩
      generalize step_n env m (Dstep d x ds) = a at hn' hn hr
      generalize he : step_n_cml env m (smallStep.Dstep (st,y,ds)) = b at hr hf
      cases hr with
      | step hh =>
        exact ⟨m,_,_,_,he,Option.some.inj (hf _ rfl),
          (hq _ _ (dstep_result_rel_single _ _ _ _ env ⟨.step hh,(hp _ hn).2⟩).1).mp hn⟩
      | _ => exact (hn' trivial).elim
  · rintro ⟨n,t,v,c,he,hf,hs⟩
    have hr := dstep_result_rel_n' n d x ds (st,y,ds) env ⟨by rw [he]; exact congrArg some hf.symm,.step h⟩
    rw [he] at hr
    refine ⟨n+1,?_⟩
    rw [(step_n_alt_def _ _ _).2]
    generalize step_n env n (Dstep d x ds) = a at hr ⊢
    cases hr with
    | step hh =>
      rename_i dst dev
      by_cases hn : is_Dffi (dstep env dst dev c)
      · obtain ⟨d',s,⟨w,z,k,e,cs⟩,l,p,ds',hx⟩ := (is_Dffi_def _).mp hn
        obtain ⟨ff,hff,⟨g,hg,ne⟩|⟨o,ho⟩⟩ :=
          dstep_result_rel_single_FFI _ _ _ _ env _ _ _ _ _ _ _ () _ _ _ ⟨.step hh,hx⟩
        · generalize decl_step env (t,v,c) = b at hs hg
          cases b <;> first | exact (hsq _ hs).elim | cases hg
        · rw [ho] at hs
          exact (ha _ hs).elim
      · exact (hq _ _ (dstep_result_rel_single _ _ _ _ env ⟨.step hh,hn⟩).1).mpr hs

end Aux.M8PartB
namespace itree_semanticsEquiv
open HOL semanticPrimitives itree_semantics ast ffi mlstring smallStepProps
open itree_semanticsProps hiding interp
open smallStep (decl_step decl_step_reln e_step Eabort Estuck Dabort)
open smallStep (Exp Val small_eval_dec empty_dec_env)
open primTypes (prim_sem_env)

theorem interp_Ret_Termination {φ : Type} :
    ∀ dst (st : state φ) deva devb env dcs,
      dstate_rel dst st ∧ deval_rel deva devb →
      (
        interp env (Dstep dst deva dcs) = itree.Ret Termination ↔
        (∃ v st', small_eval_dec env (st,devb,dcs) (st', semanticPrimitives.Rval v) ∧ st.ffi = st'.ffi) ∨
        (∃ v st', small_eval_dec env (st,devb,dcs) (st', Rerr (semanticPrimitives.Rraise v)) ∧
                 st.ffi = st'.ffi)
      ) := by
  intro d st x y env ds h
  letI : Nonempty φ := ⟨st.ffi.ffi_state⟩
  have hr := small_eval_dec_eq_step_n_cml env (st,y,ds)
  rw [(Aux.M8PartB.interp_classify _ _).1]
  refine (Aux.M8PartB.stop_transfer env d x ds st y h
    (fun a => a = Ddone ∨ ∃ v, a = Draise v)
    (fun b => b = smallStep.Ddone ∨ ∃ v, b = smallStep.Draise v)
    ?_ ?_ ?_ ?_).trans ?_
  · rintro r (rfl|⟨_,rfl⟩) <;> exact ⟨trivial,id⟩
  · intro a b hab; cases hab <;> simp
  · intro db; simp
  · intro ev; simp
  constructor
  · rintro ⟨n,t,v,c,he,hf,hs|⟨z,hs⟩⟩
    · obtain ⟨e,rfl,rfl⟩ := (decl_step_to_Ddone _ _ _ _).mp hs
      exact .inl ⟨e,t,(hr t e bind_exn_v Rtype_error).1.mpr ⟨n,he⟩,hf⟩
    · exact .inr ⟨z,t,(hr t empty_dec_env z Rtype_error).2.1.mpr ⟨n,v,c,he,hs⟩,hf⟩
  · rintro (⟨e,t,he,hf⟩|⟨z,t,he,hf⟩)
    · obtain ⟨n,hn⟩ := (hr t e bind_exn_v Rtype_error).1.mp he
      exact ⟨n,t,_,_,hn,hf,.inl rfl⟩
    · obtain ⟨n,v,c,hn,hs⟩ := (hr t empty_dec_env z Rtype_error).2.1.mp he
      exact ⟨n,t,v,c,hn,hf,.inr ⟨z,hs⟩⟩

/- HOL4: dstate_rel dst st ∧ deval_rel deva devb ⇒
  (
    interp env (Dstep dst deva dcs) = Ret Error ⇔
    ∃st'. small_eval_dec env (st,devb,dcs) (st',Rerr $ Rabort Rtype_error) ∧
          st.ffi = st'.ffi
  ) -/
theorem interp_Ret_Error {φ : Type} :
    ∀ dst (st : state φ) deva devb env dcs,
      dstate_rel dst st ∧ deval_rel deva devb →
      (
        interp env (Dstep dst deva dcs) = itree.Ret Error ↔
        ∃ st', small_eval_dec env (st,devb,dcs) (st',Rerr (Rabort Rtype_error)) ∧
              st.ffi = st'.ffi
      ) := by
  intro d st x y env ds h
  letI : Nonempty φ := ⟨st.ffi.ffi_state⟩
  have hr := small_eval_dec_eq_step_n_cml env (st,y,ds)
  rw [(Aux.M8PartB.interp_classify _ _).2.1]
  refine (Aux.M8PartB.stop_transfer env d x ds st y h
    (fun a => a = Dtype_error) (fun b => b = Dabort Rtype_error)
    ?_ ?_ ?_ ?_).trans ?_
  · rintro r rfl; exact ⟨trivial,id⟩
  · intro a b hab; cases hab <;> simp
  · intro db; simp
  · intro ev; simp
  constructor
  · rintro ⟨n,t,v,c,he,hf,hs⟩
    exact ⟨t,(hr t empty_dec_env bind_exn_v Rtype_error).2.2.mpr ⟨n,v,c,he,hs⟩,hf⟩
  · rintro ⟨t,he,hf⟩
    obtain ⟨n,v,c,hn,hs⟩ := (hr t empty_dec_env bind_exn_v Rtype_error).2.2.mp he
    exact ⟨n,t,v,c,hn,hf,hs⟩

/- HOL4: dstate_rel dst st ∧ deval_rel deva devb ⇒
  (
    interp env (Dstep dst deva dcs) = Div ⇔
    ∀n. ∃st2.
      step_n_cml env n (Dstep (st,devb,dcs)) = Dstep st2 ∧
      ¬is_halt_cml (Dstep st2) ∧
      dget_ffi (Dstep st2) = SOME st.ffi
  ) -/
theorem interp_Div {φ : Type} :
    ∀ dst (st : state φ) deva devb env dcs,
      dstate_rel dst st ∧ deval_rel deva devb →
      (
        interp env (Dstep dst deva dcs) = itree.Div ↔
        ∀ n, ∃ st2,
          step_n_cml env n (smallStep.Dstep (st,devb,dcs)) = smallStep.Dstep st2 ∧
          ¬is_halt_cml (smallStep.Dstep st2) ∧
          dget_ffi (smallStep.Dstep st2) = some st.ffi
      ) := by
  intro d st x y env ds h
  rw [(Aux.M8PartB.interp_classify _ _).2.2]
  constructor
  · intro hn n
    specialize hn n
    have ne : ¬is_Dffi (step_n env n (Dstep d x ds)) := by
      generalize step_n env n (Dstep d x ds) = a at hn ⊢
      cases a <;> first | exact (hn trivial).elim | exact id
    obtain ⟨hr,hf⟩ := dstep_result_rel_n n _ _ _ (st,y,ds) env ⟨.step h,ne⟩
    generalize step_n env n (Dstep d x ds) = a at hn hr
    generalize step_n_cml env n (smallStep.Dstep (st,y,ds)) = b at hr hf ⊢
    cases hr with
    | step => exact ⟨_,rfl,id,congrArg some (Option.some.inj (hf _ rfl)).symm⟩
    | _ => exact (hn trivial).elim
  · intro hn n
    obtain ⟨t,ht,_,hf⟩ := hn n
    have hr := dstep_result_rel_n' n d x ds (st,y,ds) env ⟨ht ▸ hf,.step h⟩
    rw [ht] at hr
    generalize step_n env n (Dstep d x ds) = a at hr ⊢
    cases hr
    exact id

/- HOL4: ∀benv st decl c st' ffiname ws1 ws2 n env' ec locs p c'.
  dstep benv st decl c = Dffi st' (ffiname,ws1,ws2,n,env',ec) locs p c' ==>
  ffiname <> SharedMem mop -/
theorem dstep_not_SharedMem :
    ∀ mop,
      ∀ benv st decl c st' ffiname ws1 ws2 n env' ec locs p c',
      dstep benv st decl c = Dffi st' (ffiname,ws1,ws2,n,env',ec) locs p c' →
      ffiname ≠ SharedMem mop := by
  intros mop env st d c st' name w z n e cs l p ds h
  obtain ⟨s,_,_,_,rfl,_⟩ := Aux.M8PartB.dffi_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  intro bad
  cases bad

/- HOL4: semanticPrimitives$do_app s op vs ≠
  SOME (v,
        Rerr (Rabort (Rffi_error (Final_event (SharedMem s') conf ws outcome)))) -/
theorem do_app_not_SharedMem {φ : Type} :
    ∀ (s : store_ffi φ semanticPrimitives.v) op vs v s' conf ws outcome,
      semanticPrimitives.do_app s op vs ≠
      some (v,
            Rerr (Rabort (Rffi_error (Final_event (SharedMem s') conf ws outcome)))) := by
  rintro ⟨refs,ff⟩ op vs dst s conf ws out h
  by_cases he : ∃ n, op = FFI n
  · obtain ⟨n,rfl⟩ := he
    have eqn : semanticPrimitives.do_app (refs,ff) (FFI n) vs =
        match vs with
        | [Litv (StrLit a), Loc _ k] =>
          match store_lookup k refs with
          | some (W8array xs) =>
            match call_FFI ff (ExtCall n) (MAP (n2w ∘ ORD) (explode a)) xs with
            | FFI_return f ys =>
              match store_assign k (W8array ys) refs with
              | some r => some ((r,f), semanticPrimitives.Rval (Conv none []))
              | none => none
            | FFI_final ev => some ((refs,ff), Rerr (Rabort (Rffi_error ev)))
          | _ => none
        | _ => none := by
      cases vs with
      | nil => rfl
      | cons x xs =>
        cases x <;> try rfl
        rename_i a
        cases a <;> try rfl
        cases xs <;> try rfl
        rename_i y ys
        cases y <;> try rfl
        cases ys <;> rfl
    rw [eqn] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h
    · split at h <;> simp at h
    · rename_i hcall
      unfold call_FFI at hcall
      split at hcall <;> try contradiction
      split at hcall
      · split at hcall <;> grind
      · grind
  · have hr := do_app_rel refs op vs ff (fun n eq => he ⟨n,eq⟩)
    rw [h] at hr
    generalize itree_semantics.do_app refs op vs = z at hr
    cases z with
    | none => exact hr
    | some x =>
      obtain ⟨a,b⟩ := x
      obtain ⟨_,hr⟩ := hr
      cases hr

/- HOL4: smallStep$application op env (refs,ffi) vs vs' ≠
    Eabort (Rffi_error (Final_event (SharedMem s') conf ws outcome)) -/
theorem application_not_SharedMem {φ : Type} :
    ∀ op env refs (ffi : ffi_state φ × (Nat → Nat → Prop)) vs vs' s' conf ws outcome,
      smallStep.application op env (refs,ffi) vs vs' ≠
        Eabort (Rffi_error (Final_event (SharedMem s') conf ws outcome)) := by
  intro op env refs ff vs cs s conf ws out h
  letI : Nonempty φ := ⟨ff.1.ffi_state⟩
  rw [cml_application_thm] at h
  repeat' first | contradiction | split at h
  all_goals
    simp at h
  all_goals
    subst_vars
    rename_i hx
    exact do_app_not_SharedMem _ _ _ _ _ _ _ _ hx

/- HOL4: decl_step env (st,devb,dcs) ≠
  Dabort (Rffi_error (Final_event (SharedMem s') conf ws outcome)) -/
theorem decl_step_not_SharedMem {φ : Type} :
    ∀ env (st : state φ) devb dcs s' conf ws outcome,
      decl_step env (st,devb,dcs) ≠
      Dabort (Rffi_error (Final_event (SharedMem s') conf ws outcome)) := by
  intro env st dv ds s w z out he
  have no (a : smallStep.small_state φ) :
      e_step a ≠ Eabort (Rffi_error (Final_event (SharedMem s) w z out)) := by
    rintro h
    obtain ⟨en,sto,ev,cs⟩ := a
    cases ev with
    | Exp x =>
      cases x <;> simp only [e_step] at h <;> repeat' first | contradiction | split at h
      all_goals first | cases h | exact application_not_SharedMem _ _ _ _ _ _ _ _ _ _ h
    | Val x =>
      rw [e_step] at h
      unfold smallStep.«continue» at h
      repeat' first | contradiction | split at h
      all_goals first | cases h | exact application_not_SharedMem _ _ _ _ _ _ _ _ _ _ h
    | Exn x =>
      simp only [e_step] at h
      split at h <;> cases h
  cases dv with
  | Env a =>
    rw [decl_step] at he
    unfold smallStep.decl_continue at he
    split at he <;> cases he
  | Decl d =>
    cases d <;> simp only [decl_step] at he <;> repeat' first | contradiction | split at he
    all_goals cases he
  | ExpVal a ev ec l p =>
    cases ev <;> cases ec <;> simp only [decl_step] at he <;> repeat' first | contradiction | split at he
    all_goals cases he
    all_goals rename_i h; exact no _ h

/- HOL4: dstate_rel dsta st ∧ deval_rel deva devb ⇒

  ((∃n. trace_prefix n (oracle, ffi_st)
    (interp env (Dstep dsta deva dcs)) = (io, SOME Error)) ⇔

  ∃dst ffi'.
    (decl_step_reln env)^*
      (st with ffi := st.ffi with <| oracle := oracle; ffi_state := ffi_st |>,
       devb, dcs) dst ∧
    dget_ffi (Dstep dst) = SOME ffi' ∧
    ffi'.io_events = st.ffi.io_events ++ io ∧
    decl_step env dst = Dabort Rtype_error) -/
end itree_semanticsEquiv
namespace Aux.M8PartB
open HOL semanticPrimitives itree_semantics ast ffi mlstring smallStepProps itree_semanticsEquiv
open itree_semanticsProps hiding interp
open smallStep (decl_step decl_step_reln e_step Eabort Estuck Dabort)
open smallStep (Exp Val small_eval_dec empty_dec_env)

abbrev outcomeAt {φ : Type} (r : Option itree_semantics.result) (step : smallStep.decl_step_result φ) : Prop :=
  match r with
  | none => True
  | some Termination => step = .Ddone ∨ ∃ v, step = .Draise v
  | some Error => step = .Dabort Rtype_error
  | some (FinalFFI (s,w,z) o) => step = .Dabort (Rffi_error (Final_event s w z o))

def obs {φ : Type} (env : sem_env v) (f : ffi_state φ) (a : dstep_result) (n : Nat) :=
  trace_prefix n (f.oracle,f.ffi_state) (interp env a)

theorem one_halt (env a) (hh : is_halt a) :
    step_until_halt env a = match a with
      | .Dtype_error => .Err
      | .Dffi st ev l p c => .Act st ev l p c
      | _ => .Ret := by
  rcases halt_choice env a with ⟨_,h⟩ | ⟨n,h,e⟩
  · exact (h 0 hh).elim
  have he := is_halt_step_n_eq n 0 env a ⟨h,hh⟩
  rw [he] at e
  cases a <;> exact e

set_option maxHeartbeats 1000000 in
theorem trace_view {φ : Type} (env d x ds) (st : state φ) (y)
    (h : dstate_rel d st ∧ deval_rel x y) :
    let a := Dstep d x ds
    let b := (st,y,ds)
    (∃ d' x' c t v, dstep env d x ds = Dstep d' x' c ∧
      decl_step env b = smallStep.Dstep (t,v,c) ∧ st.ffi = t.ffi ∧
      (dstate_rel d' t ∧ deval_rel x' v) ∧
      ∀ n, obs env st.ffi a n = obs env t.ffi (Dstep d' x' c) n) ∨
    (∃ d' x' c t v event, decl_step env b = smallStep.Dstep (t,v,c) ∧
      t.ffi.io_events = st.ffi.io_events ++ [event] ∧
      (dstate_rel d' t ∧ deval_rel x' v) ∧
      ∀ n, obs env st.ffi a (n+1) =
        (event :: (obs env t.ffi (Dstep d' x' c) n).1,(obs env t.ffi (Dstep d' x' c) n).2)) ∨
    (∃ r k, (∀ n, obs env st.ffi a n = ([],if n < k then none else some r)) ∧
      (∀ o, outcomeAt (some o) (decl_step env b) ↔ o = r) ∧
      ∀ b', decl_step env b ≠ smallStep.Dstep b') := by
  letI : Nonempty φ := ⟨st.ffi.ffi_state⟩
  dsimp only
  have hu := step_until_halt_take_step d x ds env id
  have ho (n) := (trace_prefix_interp st.ffi.oracle st.ffi.ffi_state env (Dstep d x ds) n).2
  simp only [hu] at ho
  by_cases hn : is_Dffi (dstep env d x ds)
  · obtain ⟨d',s,⟨w,z,n,e,c⟩,l,p,ds',he⟩ := (is_Dffi_def _).mp hn
    obtain ⟨a,f,conf,cs,b,hw,hx,hy,hl,ne,hf,hs⟩ :=
      dstep_result_rel_single_FFI_strong _ _ _ _ _ _ env _ _ _ _ _ _ _ _ _ _ ⟨.step h,he⟩
    cases Option.some.inj hf
    obtain ⟨_,_,_,rfl,rfl,_⟩ := (dstep_to_Dffi _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp he
    have hc : ctxt_rel c cs := by
      have hv := h.2
      rw [hx,hy] at hv
      cases hv with
      | ev hc => exact hc.2
    simp only [he,one_halt _ (Dffi ..) trivial] at ho
    right
    cases hor : st.ffi.oracle (ExtCall s) st.ffi.ffi_state w z with
    | Oracle_return fs bytes =>
      by_cases len : LENGTH bytes = LENGTH z
      · simp only [hor,len,ne_eq,not_true_eq_false,false_and,if_false] at hs ho
        left
        refine ⟨{d with refs := LUPDATE (W8array bytes) n d.refs},
          ExpVal e (Val (Conv none [])) c l p,ds,_,_,IO_event (ExtCall s) w (ZIP (z,bytes)),
          hs,rfl,⟨?_,.ev hc⟩,fun i => ho i⟩
        exact ⟨congrArg (LUPDATE (W8array bytes) n) h.1.1,h.1.2⟩
      · simp only [hor, len, Ne.symm len, ne_eq, not_false_eq_true,if_true,true_and] at hs ho
        right
        rw [hs]
        refine ⟨FinalFFI (ExtCall s,w,z) FFI_failed,2,?_,?_,by simp⟩
        · rintro (_|i)
          · rfl
          · cases i <;> simp [obs,ho]
        · rintro (_|_|⟨⟨s',w',z'⟩,o⟩) <;> simp [outcomeAt,eq_comm,and_assoc]
    | Oracle_final out =>
      simp only [hor] at hs ho
      right
      rw [hs]
      refine ⟨FinalFFI (ExtCall s,w,z) out,2,?_,?_,by simp⟩
      · rintro (_|i)
        · rfl
        · cases i <;> simp [obs,ho]
      · rintro (_|_|⟨⟨s',w',z'⟩,o⟩) <;> simp [outcomeAt,eq_comm,and_assoc]
  obtain ⟨hr,hf⟩ := dstep_result_rel_single _ _ _ _ env ⟨.step h,hn⟩
  generalize ha : dstep env d x ds = a at hr hu ho ⊢
  generalize hb : decl_step env (st,y,ds) = b at hr hf ⊢
  cases hr with
  | step hh =>
    have he := Option.some.inj (hf _ rfl)
    left
    refine ⟨_,_,_,_,_,rfl,rfl,he,hh,?_⟩
    intro n
    unfold obs
    rw [he,itree_semanticsProps.interp,hu,← itree_semanticsProps.interp]
  | done | raise =>
    right; right
    refine ⟨Termination,1,?_,by rintro (_|_|⟨⟨s',w',z'⟩,o⟩) <;> simp [outcomeAt,eq_comm,and_assoc],by simp⟩
    rintro (_|i)
    · rfl
    · simp only [one_halt _ Ddone trivial,one_halt _ (Draise _) trivial] at ho
      exact ho i
  | err =>
    right; right
    refine ⟨Error,1,?_,by rintro (_|_|⟨⟨s',w',z'⟩,o⟩) <;> simp [outcomeAt,eq_comm,and_assoc],by simp⟩
    rintro (_|i)
    · rfl
    · simp only [one_halt _ Ddone trivial,one_halt _ (Draise _) trivial,one_halt _ Dtype_error trivial] at ho
      exact ho i

theorem obs_reach {φ : Type} (env d x ds) (st : state φ) (y)
    (h : dstate_rel d st ∧ deval_rel x y) (n) :
    ∃ b, RTC (decl_step_reln env) (st,y,ds) b ∧
      b.1.ffi.io_events = st.ffi.io_events ++ (obs env st.ffi (Dstep d x ds) n).1 ∧
      outcomeAt (obs env st.ffi (Dstep d x ds) n).2 (decl_step env b) := by
  induction n generalizing d x ds st y with
  | zero => exact ⟨_,.refl _,(List.append_nil _).symm,trivial⟩
  | succ n ih =>
    rcases halt_choice env (Dstep d x ds) with ⟨hd,_⟩ | ⟨m,hm,-⟩
    · have ht : obs env st.ffi (Dstep d x ds) (n+1) = ([],none) := by
        unfold obs
        rw [itree_semanticsProps.interp,hd]
        rfl
      rw [ht]
      exact ⟨_,.refl _,(List.append_nil _).symm,trivial⟩
    induction m generalizing d x ds st y with
    | zero => exact False.elim hm
    | succ m im =>
      rcases trace_view env d x ds st y h with
        ⟨a,u,c,t,v,ha,hb,hf,hr,ho⟩ | ⟨a,u,c,t,v,event,hb,hf,hr,ho⟩ | ⟨r,k,ho,hr,_⟩
      · rw [step_n,ha] at hm
        obtain ⟨b,hp,he,hs⟩ := im a u c t v hr hm
        rw [ho,hf]
        exact ⟨b,.step _ _ _ hb hp,he,hs⟩
      · obtain ⟨b,hp,he,hs⟩ := ih a u c t v hr
        rw [ho]
        refine ⟨b,.step _ _ _ hb hp,?_,hs⟩
        rw [he,hf,List.append_assoc]
        rfl
      · rw [ho]
        refine ⟨_,.refl _,(List.append_nil _).symm,?_⟩
        split
        · trivial
        · exact (hr _).mpr rfl

theorem reach_obs {φ : Type} (env : sem_env v) (b b' : smallStep.small_decl_state φ)
    (hp : RTC (decl_step_reln env) b b') (r) (hs : outcomeAt r (decl_step env b')) :
    ∀ d x, dstate_rel d b.1 ∧ deval_rel x b.2.1 →
      ∃ n io, obs env b.1.ffi (Dstep d x b.2.2) n = (io,r) ∧
        b'.1.ffi.io_events = b.1.ffi.io_events ++ io := by
  induction hp with
  | refl b =>
    rintro d x h
    obtain ⟨st,y,ds⟩ := b
    cases r with
    | none => exact ⟨0,[],rfl,(List.append_nil _).symm⟩
    | some o =>
      rcases trace_view env d x ds st y h with
        ⟨_,_,_,_,_,_,hb,_⟩ | ⟨_,_,_,_,_,_,hb,_⟩ | ⟨r,k,ho,hr,_⟩
      · rw [hb] at hs
        cases o <;> simp [outcomeAt] at hs
      · rw [hb] at hs
        cases o <;> simp [outcomeAt] at hs
      · cases (hr o).mp hs
        exact ⟨k,[],by simpa using ho k,(List.append_nil _).symm⟩
  | step b t z hb _ ih =>
    intro d x h
    obtain ⟨st,y,ds⟩ := b
    unfold decl_step_reln at hb
    rcases trace_view env d x ds st y h with
      ⟨a,u,c,s,v,_,he,hf,hr,ho⟩ | ⟨a,u,c,s,v,event,he,hf,hr,ho⟩ | ⟨_,_,_,_,ne⟩
    · cases smallStep.decl_step_result.Dstep.inj (hb.symm.trans he)
      obtain ⟨n,io,hn,hi⟩ := ih hs a u hr
      refine ⟨n,io,(ho n).trans hn,?_⟩
      dsimp only
      rw [hf]
      exact hi
    · cases smallStep.decl_step_result.Dstep.inj (hb.symm.trans he)
      obtain ⟨n,io,hn,hi⟩ := ih hs a u hr
      dsimp only at hn hi ⊢
      refine ⟨n+1,event::io,by rw [ho,hn],?_⟩
      rw [hi,hf,List.append_assoc]
      rfl
    · exact (ne t hb).elim

theorem trace_iff {φ : Type} (env d x ds) (st : state φ) (y)
    (h : dstate_rel d st ∧ deval_rel x y) (r io) :
    (∃ n, obs env st.ffi (Dstep d x ds) n = (io,r)) ↔
      ∃ b f, RTC (decl_step_reln env) (st,y,ds) b ∧
        dget_ffi (smallStep.Dstep b) = some f ∧ f.io_events = st.ffi.io_events ++ io ∧
        outcomeAt r (decl_step env b) := by
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨⟨t,v,c⟩,hp,he,hs⟩ := obs_reach env d x ds st y h n
    rw [hn] at he hs
    exact ⟨_,_,hp,rfl,he,hs⟩
  · rintro ⟨⟨t,v,c⟩,f,hp,hf,he,hs⟩
    cases Option.some.inj hf
    obtain ⟨n,io',hn,hi⟩ := reach_obs env _ _ hp r hs d x h
    have eq : io' = io := List.append_cancel_left (hi.symm.trans he)
    exact ⟨n,eq ▸ hn⟩

end Aux.M8PartB
namespace itree_semanticsEquiv
open HOL semanticPrimitives itree_semantics ast ffi mlstring smallStepProps
open itree_semanticsProps hiding interp
open smallStep (decl_step decl_step_reln e_step Eabort Estuck Dabort)
open smallStep (Exp Val small_eval_dec empty_dec_env)
open primTypes (prim_sem_env)

theorem trace_prefix_dec_Error {φ : Type} :
    ∀ dsta (st : state φ) deva devb oracle (ffi_st : φ) env dcs io,
      dstate_rel dsta st ∧ deval_rel deva devb →
    
      ((∃ n, trace_prefix n (oracle, ffi_st)
        (interp env (Dstep dsta deva dcs)) = (io, some Error)) ↔
    
      ∃ dst ffi',
        RTC (decl_step_reln env)
          ({ st with ffi := { st.ffi with oracle := oracle, ffi_state := ffi_st } },
           devb, dcs) dst ∧
        dget_ffi (smallStep.Dstep dst) = some ffi' ∧
        ffi'.io_events = st.ffi.io_events ++ io ∧
        decl_step env dst = Dabort Rtype_error) := by
  intro d st x y oc f env ds io h
  exact Aux.M8PartB.trace_iff env d x ds
    {st with ffi := {st.ffi with oracle := oc, ffi_state := f}} y h (some Error) io

/- HOL4: dstate_rel dsta st ∧ deval_rel deva devb ⇒

  ((∃n. trace_prefix n (oracle, ffi_st)
    (interp env (Dstep dsta deva dcs)) = (io, SOME Termination)) ⇔

  ∃dst ffi'.
    (decl_step_reln env)^*
      (st with ffi := st.ffi with <| oracle := oracle; ffi_state := ffi_st |>,
       devb, dcs) dst ∧
    dget_ffi (Dstep dst) = SOME ffi' ∧
    ffi'.io_events = st.ffi.io_events ++ io ∧
    (decl_step env dst = Ddone ∨ ∃v. decl_step env dst = Draise v)) -/
theorem trace_prefix_dec_Termination {φ : Type} :
    ∀ dsta (st : state φ) deva devb oracle (ffi_st : φ) env dcs io,
      dstate_rel dsta st ∧ deval_rel deva devb →
    
      ((∃ n, trace_prefix n (oracle, ffi_st)
        (interp env (Dstep dsta deva dcs)) = (io, some Termination)) ↔
    
      ∃ dst ffi',
        RTC (decl_step_reln env)
          ({ st with ffi := { st.ffi with oracle := oracle, ffi_state := ffi_st } },
           devb, dcs) dst ∧
        dget_ffi (smallStep.Dstep dst) = some ffi' ∧
        ffi'.io_events = st.ffi.io_events ++ io ∧
        (decl_step env dst = smallStep.Ddone ∨ ∃ v, decl_step env dst = smallStep.Draise v)) := by
  intro d st x y oc f env ds io h
  exact Aux.M8PartB.trace_iff env d x ds
    {st with ffi := {st.ffi with oracle := oc, ffi_state := f}} y h (some Termination) io

/- HOL4: dstate_rel dsta st ∧ deval_rel deva devb ⇒

  ((∃n. trace_prefix n (oracle, ffi_st)
    (interp env (Dstep dsta deva dcs)) = (io, SOME $ FinalFFI (s,conf,ws) outcome)) ⇔

  ∃dst ffi'.
    (decl_step_reln env)^*
      (st with ffi := st.ffi with <| oracle := oracle; ffi_state := ffi_st |>,
       devb, dcs) dst ∧
    dget_ffi (Dstep dst) = SOME ffi' ∧
    ffi'.io_events = st.ffi.io_events ++ io ∧
    decl_step env dst = Dabort (Rffi_error $ Final_event s conf ws outcome)) -/
theorem trace_prefix_dec_FinalFFI {φ : Type} :
    ∀ dsta (st : state φ) deva devb oracle (ffi_st : φ) env dcs io s conf ws outcome,
      dstate_rel dsta st ∧ deval_rel deva devb →
    
      ((∃ n, trace_prefix n (oracle, ffi_st)
        (interp env (Dstep dsta deva dcs)) = (io, some (FinalFFI (s,conf,ws) outcome))) ↔
    
      ∃ dst ffi',
        RTC (decl_step_reln env)
          ({ st with ffi := { st.ffi with oracle := oracle, ffi_state := ffi_st } },
           devb, dcs) dst ∧
        dget_ffi (smallStep.Dstep dst) = some ffi' ∧
        ffi'.io_events = st.ffi.io_events ++ io ∧
        decl_step env dst = Dabort (Rffi_error (Final_event s conf ws outcome))) := by
  intro d st x y oc f env ds io s w z o h
  exact Aux.M8PartB.trace_iff env d x ds
    {st with ffi := {st.ffi with oracle := oc, ffi_state := f}} y h (some (FinalFFI (s,w,z) o)) io

/- HOL4: dstate_rel dsta st ∧ deval_rel deva devb ∧
  (decl_step_reln env)^* (st, devb, dcs) dst ∧
  (FST dst).ffi.io_events = st.ffi.io_events ++ io ⇒
  ∃n.
    trace_prefix n (st.ffi.oracle, st.ffi.ffi_state)
      (interp env (Dstep dsta deva dcs)) = (io, NONE) -/
theorem decl_step_trace_prefix_io_events_lemma {φ : Type} :
    ∀ dsta (st : state φ) deva devb env dcs dst io,
      dstate_rel dsta st ∧ deval_rel deva devb ∧
      RTC (decl_step_reln env) (st, devb, dcs) dst ∧
      (Prod.fst dst).ffi.io_events = st.ffi.io_events ++ io →
      ∃ n,
        trace_prefix n (st.ffi.oracle, st.ffi.ffi_state)
          (interp env (Dstep dsta deva dcs)) = (io, none) := by
  rintro d st x y env ds ⟨t,v,c⟩ io ⟨hd,hx,hp,he⟩
  exact (Aux.M8PartB.trace_iff env d x ds st y ⟨hd,hx⟩ none io).mpr ⟨_,_,hp,rfl,he,trivial⟩

/- HOL4: ∀env n io oracle ffi_st dsta st deva devb dcs.
  dstate_rel dsta st ∧ deval_rel deva devb ∧
  trace_prefix n (oracle, ffi_st) (interp env (Dstep dsta deva dcs)) = (io, NONE)
  ⇒ ∃st' devb' dcs'.
      RTC (decl_step_reln env)
        (st with ffi := st.ffi with <| oracle := oracle; ffi_state := ffi_st |>,devb,dcs)
        (st',devb',dcs') ∧
      st'.ffi.io_events = st.ffi.io_events ++ io -/
theorem trace_prefix_decl_step_io_events_lemma {φ : Type} :
    ∀ env n io oracle (ffi_st : φ) dsta (st : state φ) deva devb dcs,
      dstate_rel dsta st ∧ deval_rel deva devb ∧
      trace_prefix n (oracle, ffi_st) (interp env (Dstep dsta deva dcs)) = (io, none)
      → ∃ st' devb' dcs',
          RTC (decl_step_reln env)
            ({ st with ffi := { st.ffi with oracle := oracle, ffi_state := ffi_st } },devb,dcs)
            (st',devb',dcs') ∧
          st'.ffi.io_events = st.ffi.io_events ++ io := by
  rintro env n io oc f d st x y ds ⟨hd,hx,hn⟩
  obtain ⟨⟨t,v,c⟩,g,hp,hf,he,_⟩ := (Aux.M8PartB.trace_iff env d x ds
    {st with ffi := {st.ffi with oracle := oc, ffi_state := f}} y ⟨hd,hx⟩ none io).mp ⟨n,hn⟩
  cases Option.some.inj hf
  exact ⟨t,v,c,hp,he⟩

/- HOL4: dstate_rel dst st ⇔ dstate_of st = dst -/
theorem dstate_rel_dstate_of {φ : Type} :
    ∀ dst (st : state φ),
      dstate_rel dst st ↔ dstate_of st = dst := by
  intro dst st
  constructor
  · intro h
    cases dst
    simp_all [dstate_rel, dstate_of]
  · intro h
    cases h
    simp [dstate_rel, dstate_of]

/- HOL4: evaluate_decs ck env st [] res ⇔ res = (st, Rval empty_dec_env) -/
theorem evaluate_decs_NIL {φ : Type} :
    ∀ ck env (st : state φ) res,
      bigStep.evaluate_decs ck env st [] res ↔ res = (st, semanticPrimitives.Rval empty_dec_env) := by
  intro ck env st res
  constructor
  · intro h
    cases h
    rfl
  · intro h
    cases h
    exact bigStep.evaluate_decs.nil

/- HOL4: small_eval_dec env (st,Decl (Dlocal [] prog),[]) = small_eval_decs env st prog -/
theorem small_eval_decs_eq_Dlocal {φ : Type} :
    ∀ env (st : state φ) prog,
      small_eval_dec env (st,smallStep.Decl (Dlocal [] prog),[]) = small_eval_decs env st prog := by
  exact Aux.M8PartB.empty_local

/- HOL4: (small_eval_decs env st ds (st',Rval e) ∨
   small_eval_decs env st ds (st',Rerr (Rraise v)))
  ⇒ ∃n io.
      trace_prefix n (itree_ffi st) (itree_of st env ds) = (io, SOME Termination) ∧
      st'.ffi.io_events = st.ffi.io_events ++ io -/
theorem small_eval_decs_trace_prefix_termination {φ : Type} :
    ∀ env (st : state φ) ds st' e v,
      (small_eval_decs env st ds (st',semanticPrimitives.Rval e) ∨
       small_eval_decs env st ds (st',Rerr (semanticPrimitives.Rraise v)))
      → ∃ n io,
          trace_prefix n (itree_ffi st) (itree_of st env ds) = (io, some Termination) ∧
          st'.ffi.io_events = st.ffi.io_events ++ io := by
  intro env st ds st' e v h
  rw [← small_eval_decs_eq_Dlocal] at h
  rcases h with h | h
  · rw [small_eval_dec] at h
    obtain ⟨io, he⟩ := (evaluateProps.Aux.isPREFIX_iff _ _).mp
      (RTC_decl_step_reln_io_events_mono _ _ _ h).1
    obtain ⟨n, hn⟩ := (trace_prefix_dec_Termination (dstate_of st) st (Decl (Dlocal [] ds)) (smallStep.Decl (Dlocal [] ds))
      st.ffi.oracle st.ffi.ffi_state env [] io ⟨(dstate_rel_dstate_of _ _).mpr rfl, .decl⟩).mpr
      ⟨_, _, h, rfl, he, Or.inl rfl⟩
    exact ⟨n, io, hn, he⟩
  · rw [small_eval_dec] at h
    obtain ⟨d, c, h, hx⟩ := h
    obtain ⟨io, he⟩ := (evaluateProps.Aux.isPREFIX_iff _ _).mp
      (RTC_decl_step_reln_io_events_mono _ _ _ h).1
    obtain ⟨n, hn⟩ := (trace_prefix_dec_Termination (dstate_of st) st (Decl (Dlocal [] ds)) (smallStep.Decl (Dlocal [] ds))
      st.ffi.oracle st.ffi.ffi_state env [] io ⟨(dstate_rel_dstate_of _ _).mpr rfl, .decl⟩).mpr
      ⟨_, _, h, rfl, he, Or.inr ⟨v, hx⟩⟩
    exact ⟨n, io, hn, he⟩

/- HOL4: trace_prefix n (itree_ffi st) (itree_of st env ds) = (io, SOME Termination)
  ⇒ ∃st' e v.
      (small_eval_decs env st ds (st', Rval e) ∨
       small_eval_decs env st ds (st', Rerr (Rraise v))) ∧
      st'.ffi.io_events = st.ffi.io_events ++ io -/
theorem trace_prefix_small_eval_decs_termination {φ : Type} :
    ∀ n (st : state φ) env ds io,
      trace_prefix n (itree_ffi st) (itree_of st env ds) = (io, some Termination)
      → ∃ st' e v,
          (small_eval_decs env st ds (st', semanticPrimitives.Rval e) ∨
           small_eval_decs env st ds (st', Rerr (semanticPrimitives.Rraise v))) ∧
          st'.ffi.io_events = st.ffi.io_events ++ io := by
  intro n st env ds io hn
  obtain ⟨⟨st', d, c⟩, f, h, hf, he, hx⟩ := (trace_prefix_dec_Termination (dstate_of st) st (Decl (Dlocal [] ds)) (smallStep.Decl (Dlocal [] ds))
    st.ffi.oracle st.ffi.ffi_state env [] io ⟨(dstate_rel_dstate_of _ _).mpr rfl, .decl⟩).mp ⟨n, hn⟩
  have eq : st'.ffi = f := Option.some.inj hf
  subst f
  rw [← small_eval_decs_eq_Dlocal]
  rcases hx with hd | ⟨v, hv⟩
  · obtain ⟨e, rfl, rfl⟩ := (decl_step_to_Ddone _ _ _ _).mp hd
    exact ⟨st', e, bind_exn_v, Or.inl h, he⟩
  · exact ⟨st', env, v, Or.inr ⟨d, c, h, hv⟩, he⟩

/- HOL4: small_eval_decs env st ds (st', Rerr (Rabort Rtype_error))
  ⇒ ∃n io.
      trace_prefix n (itree_ffi st) (itree_of st env ds) = (io, SOME Error) ∧
      st'.ffi.io_events = st.ffi.io_events ++ io -/
theorem small_eval_decs_trace_prefix_type_error {φ : Type} :
    ∀ env (st : state φ) ds st',
      small_eval_decs env st ds (st', Rerr (Rabort Rtype_error))
      → ∃ n io,
          trace_prefix n (itree_ffi st) (itree_of st env ds) = (io, some Error) ∧
          st'.ffi.io_events = st.ffi.io_events ++ io := by
  intro env st ds st' h
  rw [← small_eval_decs_eq_Dlocal] at h
  rw [small_eval_dec] at h
  obtain ⟨d, c, h, hx⟩ := h
  obtain ⟨io, he⟩ := (evaluateProps.Aux.isPREFIX_iff _ _).mp
    (RTC_decl_step_reln_io_events_mono _ _ _ h).1
  obtain ⟨n, hn⟩ := (trace_prefix_dec_Error (dstate_of st) st (Decl (Dlocal [] ds)) (smallStep.Decl (Dlocal [] ds))
    st.ffi.oracle st.ffi.ffi_state env [] io ⟨(dstate_rel_dstate_of _ _).mpr rfl, .decl⟩).mpr
    ⟨_, _, h, rfl, he, hx⟩
  exact ⟨n, io, hn, he⟩

/- HOL4: trace_prefix n (itree_ffi st) (itree_of st env ds) = (io, SOME Error)
  ⇒ ∃st'. small_eval_decs env st ds (st', Rerr (Rabort Rtype_error)) -/
theorem trace_prefix_small_eval_decs_type_error {φ : Type} :
    ∀ n (st : state φ) env ds io,
      trace_prefix n (itree_ffi st) (itree_of st env ds) = (io, some Error)
      → ∃ st', small_eval_decs env st ds (st', Rerr (Rabort Rtype_error)) := by
  intro n st env ds io hn
  obtain ⟨⟨st', d, c⟩, f, h, hf, he, hx⟩ := (trace_prefix_dec_Error (dstate_of st) st (Decl (Dlocal [] ds)) (smallStep.Decl (Dlocal [] ds))
    st.ffi.oracle st.ffi.ffi_state env [] io ⟨(dstate_rel_dstate_of _ _).mpr rfl, .decl⟩).mp ⟨n, hn⟩
  have eq : st'.ffi = f := Option.some.inj hf
  subst f
  rw [← small_eval_decs_eq_Dlocal]
  exact ⟨st', d, c, h, hx⟩

/- HOL4: small_eval_decs env st ds
    (st', Rerr (Rabort $ Rffi_error $ Final_event s conf ws outcome))
  ⇒ ∃n io.
      trace_prefix n (itree_ffi st) (itree_of st env ds) =
        (io, SOME $ FinalFFI (s,conf,ws) outcome) ∧
      st'.ffi.io_events = st.ffi.io_events ++ io -/
theorem small_eval_decs_trace_prefix_ffi_error {φ : Type} :
    ∀ env (st : state φ) ds st' s conf ws outcome,
      small_eval_decs env st ds
        (st', Rerr (Rabort (Rffi_error (Final_event s conf ws outcome))))
      → ∃ n io,
          trace_prefix n (itree_ffi st) (itree_of st env ds) =
            (io, some (FinalFFI (s,conf,ws) outcome)) ∧
          st'.ffi.io_events = st.ffi.io_events ++ io := by
  intro env st ds st' s conf ws outcome h
  rw [← small_eval_decs_eq_Dlocal] at h
  rw [small_eval_dec] at h
  obtain ⟨d, c, h, hx⟩ := h
  obtain ⟨io, he⟩ := (evaluateProps.Aux.isPREFIX_iff _ _).mp
    (RTC_decl_step_reln_io_events_mono _ _ _ h).1
  obtain ⟨n, hn⟩ := (trace_prefix_dec_FinalFFI (dstate_of st) st (Decl (Dlocal [] ds)) (smallStep.Decl (Dlocal [] ds))
    st.ffi.oracle st.ffi.ffi_state env [] io s conf ws outcome ⟨(dstate_rel_dstate_of _ _).mpr rfl, .decl⟩).mpr
    ⟨_, _, h, rfl, he, hx⟩
  exact ⟨n, io, hn, he⟩

/- HOL4: trace_prefix n (itree_ffi st) (itree_of st env ds) =
    (io, SOME $ FinalFFI (s,conf,ws) outcome)
  ⇒ ∃st'. small_eval_decs env st ds
            (st', Rerr (Rabort $ Rffi_error $ Final_event s conf ws outcome)) ∧
      st'.ffi.io_events = st.ffi.io_events ++ io -/
theorem trace_prefix_small_eval_decs_ffi_error {φ : Type} :
    ∀ n (st : state φ) env ds io s conf ws outcome,
      trace_prefix n (itree_ffi st) (itree_of st env ds) =
        (io, some (FinalFFI (s,conf,ws) outcome))
      → ∃ st', small_eval_decs env st ds
                (st', Rerr (Rabort (Rffi_error (Final_event s conf ws outcome)))) ∧
          st'.ffi.io_events = st.ffi.io_events ++ io := by
  intro n st env ds io s conf ws outcome hn
  obtain ⟨⟨st', d, c⟩, f, h, hf, he, hx⟩ := (trace_prefix_dec_FinalFFI (dstate_of st) st (Decl (Dlocal [] ds)) (smallStep.Decl (Dlocal [] ds))
    st.ffi.oracle st.ffi.ffi_state env [] io s conf ws outcome ⟨(dstate_rel_dstate_of _ _).mpr rfl, .decl⟩).mp ⟨n, hn⟩
  have eq : st'.ffi = f := Option.some.inj hf
  subst f
  rw [← small_eval_decs_eq_Dlocal]
  exact ⟨st', ⟨d, c, h, hx⟩, he⟩

/- HOL4: (decl_step_reln env)^* (st,Decl (Dlocal [] ds),[]) (st',dev,dcs)
  ⇒ ∃n io.
      trace_prefix n (itree_ffi st) (itree_of st env ds) = (io, NONE) ∧
      st'.ffi.io_events = st.ffi.io_events ++ io -/
theorem decl_step_trace_prefix_io_events {φ : Type} :
    ∀ env (st : state φ) ds st' dev dcs,
      RTC (decl_step_reln env) (st,smallStep.Decl (Dlocal [] ds),[]) (st',dev,dcs)
      → ∃ n io,
          trace_prefix n (itree_ffi st) (itree_of st env ds) = (io, none) ∧
          st'.ffi.io_events = st.ffi.io_events ++ io := by
  intro env st ds st' dev dcs h
  obtain ⟨io, he⟩ := (evaluateProps.Aux.isPREFIX_iff _ _).mp
    (RTC_decl_step_reln_io_events_mono _ _ _ h).1
  obtain ⟨n, hn⟩ := decl_step_trace_prefix_io_events_lemma (dstate_of st) st (Decl (Dlocal [] ds)) (smallStep.Decl (Dlocal [] ds))
    env [] _ io ⟨(dstate_rel_dstate_of _ _).mpr rfl, .decl, h, he⟩
  exact ⟨n, io, hn, he⟩

/- HOL4: trace_prefix n (itree_ffi st) (itree_of st env ds) = (io, NONE)
  ⇒ ∃st' dev dcs.
      (decl_step_reln env)^* (st,Decl (Dlocal [] ds),[]) (st',dev,dcs) ∧
      st'.ffi.io_events = st.ffi.io_events ++ io -/
theorem trace_prefix_decl_step_io_events {φ : Type} :
    ∀ n (st : state φ) env ds io,
      trace_prefix n (itree_ffi st) (itree_of st env ds) = (io, none)
      → ∃ st' dev dcs,
          RTC (decl_step_reln env) (st,smallStep.Decl (Dlocal [] ds),[]) (st',dev,dcs) ∧
          st'.ffi.io_events = st.ffi.io_events ++ io := by
  intro n st env ds io h
  exact trace_prefix_decl_step_io_events_lemma env n io st.ffi.oracle st.ffi.ffi_state
    (dstate_of st) st (Decl (Dlocal [] ds)) (smallStep.Decl (Dlocal [] ds)) []
    ⟨(dstate_rel_dstate_of _ _).mpr rfl, .decl, h⟩

/- HOL4: ∀(ffi:'ffi ffi_state) po.
    dstate_of ((FST $ THE $ prim_sem_env ffi) with ptr_eq_oracle := po) =
    start_dstate po -/
theorem start_dstate {φ : Type} [Nonempty φ] :
    ∀ (ffi : ffi_state φ) po,
          dstate_of { (THE (prim_sem_env ffi)).1 with ptr_eq_oracle := po } = itree_semantics.start_dstate po := by
  intro f po
  rw [primSemEnv.prim_sem_env_eq]
  rfl

/- HOL4: ∀ffi:'ffi ffi_state. SND $ THE $ prim_sem_env ffi = start_env -/
theorem start_env {φ : Type} [Nonempty φ] :
    ∀ ffi : ffi_state φ, (THE (prim_sem_env ffi)).2 = itree_semantics.start_env := by
  intro f
  rw [primSemEnv.prim_sem_env_eq]
  rfl

/- HOL4: (FST $ THE $ prim_sem_env f) with ffi := f' = (FST $ THE $ prim_sem_env f') -/
theorem prim_sem_env_change_ffi {φ : Type} [Nonempty φ] {ψ : Type} [Nonempty ψ] (f : ffi_state φ) (f' : ffi_state ψ) :
    { (THE (prim_sem_env f)).1 with ffi := f' } = (THE (prim_sem_env f')).1 := by
  rw [primSemEnv.prim_sem_env_eq, primSemEnv.prim_sem_env_eq]
  rfl

/- HOL4: ∀(ffi:'ffi ffi_state) po prog.
    itree_of ((FST $ THE $ prim_sem_env ffi) with ptr_eq_oracle := po) start_env prog =
    itree_semantics po prog -/
theorem itree_semantics_itree_of {φ : Type} [Nonempty φ] :
    ∀ (ffi : ffi_state φ) po prog,
          itree_of { (THE (prim_sem_env ffi)).1 with ptr_eq_oracle := po } itree_semantics.start_env prog =
          itree_semantics.itree_semantics po prog := by
  intro f po prog
  unfold itree_of
  rw [start_dstate]
  rfl

end itree_semanticsEquiv
