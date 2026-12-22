import CakeML.Compiler.Backend.Semantics.FlatSem
import CakeML.Semantics.Proofs.EvaluateProps

open Classical HOL flatLang flatSem
open semanticPrimitives (result)

namespace Aux.M4PartA

variable {κ φ : Type}

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem effects (s : state κ φ) (o : op) (vs : List v) (k : Nat) :
    do_app {s with clock := s.clock + k} o vs =
      (do_app s o vs).map (fun (t,r) => ({t with clock := t.clock + k},r)) ∧
    ∀ t r, do_app s o vs = some (t,r) →
      t.eval_config = s.eval_config ∧ (o ≠ Src ast.PtrEq → t.ptr_eq_oracle = s.ptr_eq_oracle) ∧
      isPREFIX s.ffi.io_events t.ffi.io_events := by
  have miss (a : op) (xs : List v) (h : do_app s a xs = none)
      (h' : do_app {s with clock := s.clock + k} a xs = none) :
      do_app {s with clock := s.clock + k} a xs =
        (do_app s a xs).map (fun (t,r) => ({t with clock := t.clock + k},r)) ∧
      ∀ t r, do_app s a xs = some (t,r) →
        t.eval_config = s.eval_config ∧ (a ≠ Src ast.PtrEq → t.ptr_eq_oracle = s.ptr_eq_oracle) ∧
        isPREFIX s.ffi.io_events t.ffi.io_events := by
    rw [h,h']
    exact ⟨rfl, by intros; contradiction⟩
  cases o
  case' Src a => cases a
  case' ThunkOp m => cases m
  all_goals try exact miss _ _ rfl rfl
  case' Equality | PolyCompare | PtrEq | Test | ListAppend =>
    cases vs <;> try exact miss _ _ rfl rfl
    rename_i x0 ys1
    cases ys1 <;> try exact miss _ _ rfl rfl
    rename_i x1 ys2
    cases ys2 <;> try exact miss _ _ rfl rfl
  case' UnsafeIndexArith | UnsafeIndexTest =>
    cases vs <;> try exact miss _ _ rfl rfl
    rename_i x0 ys1
    cases x0 <;> try exact miss _ _ rfl rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl rfl
    cases ys1 <;> try exact miss _ _ rfl rfl
    rename_i x1 ys2
    cases x1 <;> try exact miss _ _ rfl rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl rfl
  case' FromTo | Opref | Implode | Explode | Strcat | VfromList | AllocThunk | GlobalVarInit | Id =>
    cases vs <;> try exact miss _ _ rfl rfl
    rename_i x0 ys1
    cases ys1 <;> try exact miss _ _ rfl rfl
  case' Opassign | UpdateThunk =>
    cases vs <;> try exact miss _ _ rfl rfl
    rename_i x0 ys1
    cases x0 <;> try exact miss _ _ rfl rfl
    cases ys1 <;> try exact miss _ _ rfl rfl
    rename_i x1 ys2
    cases ys2 <;> try exact miss _ _ rfl rfl
  case' Aw8alloc | Strsub | Strsub_unsafe | ConfigGC =>
    cases vs <;> try exact miss _ _ rfl rfl
    rename_i x0 ys1
    cases x0 <;> try exact miss _ _ rfl rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl rfl
    cases ys1 <;> try exact miss _ _ rfl rfl
    rename_i x1 ys2
    cases x1 <;> try exact miss _ _ rfl rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl rfl
    cases ys2 <;> try exact miss _ _ rfl rfl
  case' Aw8sub | Aw8sub_unsafe | Aw8subBit | Aw8subBit_unsafe | XorAw8Str_unsafe | Vsub_unsafe | Vsub | Asub | Asub_unsafe =>
    cases vs <;> try exact miss _ _ rfl rfl
    rename_i x0 ys1
    cases x0 <;> try exact miss _ _ rfl rfl
    cases ys1 <;> try exact miss _ _ rfl rfl
    rename_i x1 ys2
    cases x1 <;> try exact miss _ _ rfl rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl rfl
    cases ys2 <;> try exact miss _ _ rfl rfl
  case' Aw8ScanEq | Aw8ScanNeq =>
    cases vs <;> try exact miss _ _ rfl rfl
    rename_i x0 ys1
    cases x0 <;> try exact miss _ _ rfl rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl rfl
    cases ys1 <;> try exact miss _ _ rfl rfl
    rename_i x1 ys2
    cases x1 <;> try exact miss _ _ rfl rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl rfl
    cases ys2 <;> try exact miss _ _ rfl rfl
    rename_i x2 ys3
    cases x2 <;> try exact miss _ _ rfl rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl rfl
    cases ys3 <;> try exact miss _ _ rfl rfl
    rename_i x3 ys4
    cases x3 <;> try exact miss _ _ rfl rfl
    cases ys4 <;> try exact miss _ _ rfl rfl
  case' Aw8length | Vlength | Alength | LenEq | El =>
    cases vs <;> try exact miss _ _ rfl rfl
    rename_i x0 ys1
    cases x0 <;> try exact miss _ _ rfl rfl
    cases ys1 <;> try exact miss _ _ rfl rfl
  case' Aw8update | Aw8update_unsafe | CopyAw8Str | CopyVecVec | CopyArrVec =>
    cases vs <;> try exact miss _ _ rfl rfl
    rename_i x0 ys1
    cases x0 <;> try exact miss _ _ rfl rfl
    cases ys1 <;> try exact miss _ _ rfl rfl
    rename_i x1 ys2
    cases x1 <;> try exact miss _ _ rfl rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl rfl
    cases ys2 <;> try exact miss _ _ rfl rfl
    rename_i x2 ys3
    cases x2 <;> try exact miss _ _ rfl rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl rfl
    cases ys3 <;> try exact miss _ _ rfl rfl
  case' Aw8updateBit | Aw8updateBit_unsafe | Aupdate | Aupdate_unsafe =>
    cases vs <;> try exact miss _ _ rfl rfl
    rename_i x0 ys1
    cases x0 <;> try exact miss _ _ rfl rfl
    cases ys1 <;> try exact miss _ _ rfl rfl
    rename_i x1 ys2
    cases x1 <;> try exact miss _ _ rfl rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl rfl
    cases ys2 <;> try exact miss _ _ rfl rfl
    rename_i x2 ys3
    cases ys3 <;> try exact miss _ _ rfl rfl
  case' CopyStrStr =>
    cases vs <;> try exact miss _ _ rfl rfl
    rename_i x0 ys1
    cases x0 <;> try exact miss _ _ rfl rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl rfl
    cases ys1 <;> try exact miss _ _ rfl rfl
    rename_i x1 ys2
    cases x1 <;> try exact miss _ _ rfl rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl rfl
    cases ys2 <;> try exact miss _ _ rfl rfl
    rename_i x2 ys3
    cases x2 <;> try exact miss _ _ rfl rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl rfl
    cases ys3 <;> try exact miss _ _ rfl rfl
  case' CopyStrAw8 =>
    cases vs <;> try exact miss _ _ rfl rfl
    rename_i x0 ys1
    cases x0 <;> try exact miss _ _ rfl rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl rfl
    cases ys1 <;> try exact miss _ _ rfl rfl
    rename_i x1 ys2
    cases x1 <;> try exact miss _ _ rfl rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl rfl
    cases ys2 <;> try exact miss _ _ rfl rfl
    rename_i x2 ys3
    cases x2 <;> try exact miss _ _ rfl rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl rfl
    cases ys3 <;> try exact miss _ _ rfl rfl
    rename_i x3 ys4
    cases x3 <;> try exact miss _ _ rfl rfl
    cases ys4 <;> try exact miss _ _ rfl rfl
    rename_i x4 ys5
    cases x4 <;> try exact miss _ _ rfl rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl rfl
    cases ys5 <;> try exact miss _ _ rfl rfl
  case' CopyAw8Aw8 | CopyVecArr | CopyArrArr =>
    cases vs <;> try exact miss _ _ rfl rfl
    rename_i x0 ys1
    cases x0 <;> try exact miss _ _ rfl rfl
    cases ys1 <;> try exact miss _ _ rfl rfl
    rename_i x1 ys2
    cases x1 <;> try exact miss _ _ rfl rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl rfl
    cases ys2 <;> try exact miss _ _ rfl rfl
    rename_i x2 ys3
    cases x2 <;> try exact miss _ _ rfl rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl rfl
    cases ys3 <;> try exact miss _ _ rfl rfl
    rename_i x3 ys4
    cases x3 <;> try exact miss _ _ rfl rfl
    cases ys4 <;> try exact miss _ _ rfl rfl
    rename_i x4 ys5
    cases x4 <;> try exact miss _ _ rfl rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl rfl
    cases ys5 <;> try exact miss _ _ rfl rfl
  case' StrScanEq | StrScanNeq =>
    cases vs <;> try exact miss _ _ rfl rfl
    rename_i x0 ys1
    cases x0 <;> try exact miss _ _ rfl rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl rfl
    cases ys1 <;> try exact miss _ _ rfl rfl
    rename_i x1 ys2
    cases x1 <;> try exact miss _ _ rfl rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl rfl
    cases ys2 <;> try exact miss _ _ rfl rfl
    rename_i x2 ys3
    cases x2 <;> try exact miss _ _ rfl rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl rfl
    cases ys3 <;> try exact miss _ _ rfl rfl
    rename_i x3 ys4
    cases x3 <;> try exact miss _ _ rfl rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl rfl
    cases ys4 <;> try exact miss _ _ rfl rfl
  case' Strlen =>
    cases vs <;> try exact miss _ _ rfl rfl
    rename_i x0 ys1
    cases x0 <;> try exact miss _ _ rfl rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl rfl
    cases ys1 <;> try exact miss _ _ rfl rfl
  case' Aalloc =>
    cases vs <;> try exact miss _ _ rfl rfl
    rename_i x0 ys1
    cases x0 <;> try exact miss _ _ rfl rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl rfl
    cases ys1 <;> try exact miss _ _ rfl rfl
    rename_i x1 ys2
    cases ys2 <;> try exact miss _ _ rfl rfl
  case' FFI =>
    cases vs <;> try exact miss _ _ rfl rfl
    rename_i x0 ys1
    cases x0 <;> try exact miss _ _ rfl rfl
    rename_i lit
    cases lit <;> try exact miss _ _ rfl rfl
    cases ys1 <;> try exact miss _ _ rfl rfl
    rename_i x1 ys2
    cases x1 <;> try exact miss _ _ rfl rfl
    cases ys2 <;> try exact miss _ _ rfl rfl
  case' GlobalVarAlloc | GlobalVarLookup =>
    cases vs <;> try exact miss _ _ rfl rfl
  case' TagLenEq =>
    cases vs <;> try exact miss _ _ rfl rfl
    rename_i x0 ys1
    cases x0 <;> try exact miss _ _ rfl rfl
    rename_i tag args
    cases tag <;> try exact miss _ _ rfl rfl
    cases ys1 <;> try exact miss _ _ rfl rfl
  case' El.cons.Loc => cases ys1 <;> try exact miss _ _ rfl rfl
  all_goals
    delta do_app
    try dsimp only
    repeat' split
  all_goals
    refine ⟨rfl, ?_⟩
    intro t r e
    first | contradiction | cases e
  all_goals
    refine ⟨rfl, ?_, ?_⟩
    · intro h; first | rfl | contradiction
    · first
      | exact evaluateProps.Aux.isPREFIX_refl _
      | exact (evaluateProps.Aux.call_FFI_mono _ _ ⟨_, _, _, _, by assumption⟩).1

end Aux.M4PartA
