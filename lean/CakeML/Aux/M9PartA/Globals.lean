import CakeML.Compiler.Backend.Semantics.FlatSem

namespace Aux.M9PartA
open Classical HOL flatLang flatSem

set_option Elab.async false in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem prim_globals {κ φ : Type} {s s' : state κ φ} {op : flatLang.op}
    {vs : List v} {r : semanticPrimitives.result v v}
    (R : List (Option v) → Prop) (same : R s.globals)
    (alloc : ∀ n, R (s.globals ++ REPLICATE n none))
    (init : ∀ n x, n < LENGTH s.globals ∧ IS_NONE (EL n s.globals) →
      R (LUPDATE (some x) n s.globals)) :
    do_app s op vs = some (s', r) → R s'.globals := by
  have miss (a : flatLang.op) (xs : List v) (h : do_app s a xs = none) :
      do_app s a xs = some (s',r) → R s'.globals := by
    rw [h]
    intro he
    contradiction
  -- Split primitive arguments as in the effects lemma for the flat semantics.
  cases op
  case' Src a => cases a
  case' ThunkOp m => cases m
  all_goals try exact miss _ _ rfl
  case' Equality | PolyCompare | PtrEq | Test | ListAppend =>
    cases vs <;> try exact miss _ _ rfl
    rename_i x0 ys1
    cases ys1 <;> try exact miss _ _ rfl
    rename_i x1 ys2
    cases ys2 <;> try exact miss _ _ rfl
  case' UnsafeIndexArith | UnsafeIndexTest =>
    cases vs <;> try exact miss _ _ rfl
    rename_i x0 ys1
    cases x0 <;> try exact miss _ _ rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl
    cases ys1 <;> try exact miss _ _ rfl
    rename_i x1 ys2
    cases x1 <;> try exact miss _ _ rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl
  case' FromTo | Opref | Implode | Explode | Strcat | VfromList | AllocThunk | GlobalVarInit | Id =>
    cases vs <;> try exact miss _ _ rfl
    rename_i x0 ys1
    cases ys1 <;> try exact miss _ _ rfl
  case' Opassign | UpdateThunk =>
    cases vs <;> try exact miss _ _ rfl
    rename_i x0 ys1
    cases x0 <;> try exact miss _ _ rfl
    cases ys1 <;> try exact miss _ _ rfl
    rename_i x1 ys2
    cases ys2 <;> try exact miss _ _ rfl
  case' Aw8alloc | Strsub | Strsub_unsafe | ConfigGC =>
    cases vs <;> try exact miss _ _ rfl
    rename_i x0 ys1
    cases x0 <;> try exact miss _ _ rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl
    cases ys1 <;> try exact miss _ _ rfl
    rename_i x1 ys2
    cases x1 <;> try exact miss _ _ rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl
    cases ys2 <;> try exact miss _ _ rfl
  case' Aw8sub | Aw8sub_unsafe | Aw8subBit | Aw8subBit_unsafe | XorAw8Str_unsafe | Vsub_unsafe | Vsub | Asub | Asub_unsafe =>
    cases vs <;> try exact miss _ _ rfl
    rename_i x0 ys1
    cases x0 <;> try exact miss _ _ rfl
    cases ys1 <;> try exact miss _ _ rfl
    rename_i x1 ys2
    cases x1 <;> try exact miss _ _ rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl
    cases ys2 <;> try exact miss _ _ rfl
  case' Aw8ScanEq | Aw8ScanNeq =>
    cases vs <;> try exact miss _ _ rfl
    rename_i x0 ys1
    cases x0 <;> try exact miss _ _ rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl
    cases ys1 <;> try exact miss _ _ rfl
    rename_i x1 ys2
    cases x1 <;> try exact miss _ _ rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl
    cases ys2 <;> try exact miss _ _ rfl
    rename_i x2 ys3
    cases x2 <;> try exact miss _ _ rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl
    cases ys3 <;> try exact miss _ _ rfl
    rename_i x3 ys4
    cases x3 <;> try exact miss _ _ rfl
    cases ys4 <;> try exact miss _ _ rfl
  case' Aw8length | Vlength | Alength | LenEq | El =>
    cases vs <;> try exact miss _ _ rfl
    rename_i x0 ys1
    cases x0 <;> try exact miss _ _ rfl
    cases ys1 <;> try exact miss _ _ rfl
  case' Aw8update | Aw8update_unsafe | CopyAw8Str | CopyVecVec | CopyArrVec =>
    cases vs <;> try exact miss _ _ rfl
    rename_i x0 ys1
    cases x0 <;> try exact miss _ _ rfl
    cases ys1 <;> try exact miss _ _ rfl
    rename_i x1 ys2
    cases x1 <;> try exact miss _ _ rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl
    cases ys2 <;> try exact miss _ _ rfl
    rename_i x2 ys3
    cases x2 <;> try exact miss _ _ rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl
    cases ys3 <;> try exact miss _ _ rfl
  case' Aw8updateBit | Aw8updateBit_unsafe | Aupdate | Aupdate_unsafe =>
    cases vs <;> try exact miss _ _ rfl
    rename_i x0 ys1
    cases x0 <;> try exact miss _ _ rfl
    cases ys1 <;> try exact miss _ _ rfl
    rename_i x1 ys2
    cases x1 <;> try exact miss _ _ rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl
    cases ys2 <;> try exact miss _ _ rfl
    rename_i x2 ys3
    cases ys3 <;> try exact miss _ _ rfl
  case' CopyStrStr =>
    cases vs <;> try exact miss _ _ rfl
    rename_i x0 ys1
    cases x0 <;> try exact miss _ _ rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl
    cases ys1 <;> try exact miss _ _ rfl
    rename_i x1 ys2
    cases x1 <;> try exact miss _ _ rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl
    cases ys2 <;> try exact miss _ _ rfl
    rename_i x2 ys3
    cases x2 <;> try exact miss _ _ rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl
    cases ys3 <;> try exact miss _ _ rfl
  case' CopyStrAw8 =>
    cases vs <;> try exact miss _ _ rfl
    rename_i x0 ys1
    cases x0 <;> try exact miss _ _ rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl
    cases ys1 <;> try exact miss _ _ rfl
    rename_i x1 ys2
    cases x1 <;> try exact miss _ _ rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl
    cases ys2 <;> try exact miss _ _ rfl
    rename_i x2 ys3
    cases x2 <;> try exact miss _ _ rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl
    cases ys3 <;> try exact miss _ _ rfl
    rename_i x3 ys4
    cases x3 <;> try exact miss _ _ rfl
    cases ys4 <;> try exact miss _ _ rfl
    rename_i x4 ys5
    cases x4 <;> try exact miss _ _ rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl
    cases ys5 <;> try exact miss _ _ rfl
  case' CopyAw8Aw8 | CopyVecArr | CopyArrArr =>
    cases vs <;> try exact miss _ _ rfl
    rename_i x0 ys1
    cases x0 <;> try exact miss _ _ rfl
    cases ys1 <;> try exact miss _ _ rfl
    rename_i x1 ys2
    cases x1 <;> try exact miss _ _ rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl
    cases ys2 <;> try exact miss _ _ rfl
    rename_i x2 ys3
    cases x2 <;> try exact miss _ _ rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl
    cases ys3 <;> try exact miss _ _ rfl
    rename_i x3 ys4
    cases x3 <;> try exact miss _ _ rfl
    cases ys4 <;> try exact miss _ _ rfl
    rename_i x4 ys5
    cases x4 <;> try exact miss _ _ rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl
    cases ys5 <;> try exact miss _ _ rfl
  case' StrScanEq | StrScanNeq =>
    cases vs <;> try exact miss _ _ rfl
    rename_i x0 ys1
    cases x0 <;> try exact miss _ _ rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl
    cases ys1 <;> try exact miss _ _ rfl
    rename_i x1 ys2
    cases x1 <;> try exact miss _ _ rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl
    cases ys2 <;> try exact miss _ _ rfl
    rename_i x2 ys3
    cases x2 <;> try exact miss _ _ rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl
    cases ys3 <;> try exact miss _ _ rfl
    rename_i x3 ys4
    cases x3 <;> try exact miss _ _ rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl
    cases ys4 <;> try exact miss _ _ rfl
  case' Strlen =>
    cases vs <;> try exact miss _ _ rfl
    rename_i x0 ys1
    cases x0 <;> try exact miss _ _ rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl
    cases ys1 <;> try exact miss _ _ rfl
  case' Aalloc =>
    cases vs <;> try exact miss _ _ rfl
    rename_i x0 ys1
    cases x0 <;> try exact miss _ _ rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl
    cases ys1 <;> try exact miss _ _ rfl
    rename_i x1 ys2
    cases ys2 <;> try exact miss _ _ rfl
  case' FFI =>
    cases vs <;> try exact miss _ _ rfl
    rename_i x0 ys1
    cases x0 <;> try exact miss _ _ rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl
    cases ys1 <;> try exact miss _ _ rfl
    rename_i x1 ys2
    cases x1 <;> try exact miss _ _ rfl
    cases ys2 <;> try exact miss _ _ rfl
  case' GlobalVarAlloc | GlobalVarLookup =>
    cases vs <;> try exact miss _ _ rfl
  case' TagLenEq =>
    cases vs <;> try exact miss _ _ rfl
    rename_i x0 ys1
    cases x0 <;> try exact miss _ _ rfl
    rename_i tag args
    cases tag <;> try exact miss _ _ rfl
    cases ys1 <;> try exact miss _ _ rfl
  case' El.cons.Loc => cases ys1 <;> try exact miss _ _ rfl
  all_goals
    delta do_app
    try dsimp only
    repeat' split
  all_goals
    intro he
    first | contradiction | cases he
  all_goals first | exact same | exact alloc _ | exact init _ _ (by assumption)

end Aux.M9PartA
