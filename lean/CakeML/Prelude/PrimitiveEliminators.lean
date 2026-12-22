import CakeML.Semantics.SemanticPrimitives

open HOL
noncomputable section

/- HOL4: (∀a0 f f0 f1 f2 f3 f4. lit_CASE (IntLit a0) f f0 f1 f2 f3 f4 = f a0) ∧
  (∀a0 f f0 f1 f2 f3 f4. lit_CASE (Char a0) f f0 f1 f2 f3 f4 = f0 a0) ∧
  (∀a0 f f0 f1 f2 f3 f4. lit_CASE (StrLit a0) f f0 f1 f2 f3 f4 = f1 a0) ∧
  (∀a0 f f0 f1 f2 f3 f4. lit_CASE (Word8 a0) f f0 f1 f2 f3 f4 = f2 a0) ∧
  (∀a0 f f0 f1 f2 f3 f4. lit_CASE (Word64 a0) f f0 f1 f2 f3 f4 = f3 a0) ∧
  ∀a0 f f0 f1 f2 f3 f4. lit_CASE (Float64 a0) f f0 f1 f2 f3 f4 = f4 a0 -/
def ast.lit_CASE {α : Type} (l : ast.lit) (i : Int → α) (c : char → α)
    (s : mlstring.mlstring → α) (b : word8 → α) (w f : word64 → α) : α :=
  match l with
  | .IntLit x => i x
  | .Char x => c x
  | .StrLit x => s x
  | .Word8 x => b x
  | .Word64 x => w x
  | .Float64 x => f x

/- HOL4: ast$word_size_CASE (case x of W8 => v0 | W64 => v1) -/
def ast.word_size_CASE {α : Type} (x : ast.word_size) (v0 v1 : α) : α :=
  match x with | .W8 => v0 | .W64 => v1

/- HOL4: (∀a0 a1 f f0. ffi_result_CASE (FFI_return a0 a1) f f0 = f a0 a1) ∧
  ∀a0 f f0. ffi_result_CASE (FFI_final a0) f f0 = f0 a0 -/
def ffi.ffi_result_CASE {φ α : Type} (r : ffi.ffi_result φ)
    (f : ffi.ffi_state φ → List word8 → α) (g : ffi.final_event → α) : α :=
  match r with | .FFI_return s xs => f s xs | .FFI_final e => g e

namespace semanticPrimitives

/- HOL4: (∀a0 f f0 f1 f2. store_v_CASE (Refv a0) f f0 f1 f2 = f a0) ∧
  (∀a0 f f0 f1 f2. store_v_CASE (W8array a0) f f0 f1 f2 = f0 a0) ∧
  (∀a0 f f0 f1 f2. store_v_CASE (Varray a0) f f0 f1 f2 = f1 a0) ∧
  ∀a0 a1 f f0 f1 f2. store_v_CASE (Thunk a0 a1) f f0 f1 f2 = f2 a0 a1 -/
def store_v_CASE {α β : Type} (s : store_v α) (f : α → β) (g : List word8 → β)
    (h : List α → β) (k : ast.thunk_mode → α → β) : β :=
  match s with
  | .Refv x => f x
  | .W8array xs => g xs
  | .Varray xs => h xs
  | .Thunk m x => k m x

/- HOL4: (∀a0 f v. eq_result_CASE (Eq_val a0) f v = f a0) ∧ ∀f v. eq_result_CASE Eq_type_error f v = v -/
def eq_result_CASE {α : Type} (r : eq_result) (f : Prop → α) (v : α) : α :=
  match r with | .Eq_val b => f b | .Eq_type_error => v

/- HOL4: (∀a0 f v. cmp_result_CASE (Cmp_val a0) f v = f a0) ∧ ∀f v. cmp_result_CASE Cmp_type_error f v = v -/
def cmp_result_CASE {α : Type} (r : cmp_result) (f : Int → α) (v : α) : α :=
  match r with | .Cmp_val n => f n | .Cmp_type_error => v

/- HOL4: (∀a0 f f0. result_CASE (Rval a0) f f0 = f a0) ∧ ∀a0 f f0. result_CASE (Rerr a0) f f0 = f0 a0 -/
def result_CASE {α β γ : Type} (r : result α β) (f : α → γ) (g : error_result β → γ) : γ :=
  match r with | .Rval x => f x | .Rerr e => g e

/- HOL4: (∀a0 f f0. error_result_CASE (Rraise a0) f f0 = f a0) ∧ ∀a0 f f0. error_result_CASE (Rabort a0) f f0 = f0 a0 -/
def error_result_CASE {α β : Type} (r : error_result α) (f : α → β) (g : abort → β) : β :=
  match r with | .Rraise x => f x | .Rabort e => g e

end semanticPrimitives
