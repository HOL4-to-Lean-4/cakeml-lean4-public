import CakeML.Compiler.Backend.DataSpace
import CakeML.Compiler.Backend.DataToWord
import CakeML.Compiler.Backend.Semantics.BvlSem
import CakeML.Prelude.M16Library
import CakeML.Prelude.McMultiwordMissing

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace dataSem
open HOL
open asm (Arch32 Arch64)
open ast (Evaluated NotEvaluated StrLit W8 opb shift test thunk_mode thunk_op word_size)
open backendProps (arch_smallnum_app bounded_smallnum_app)
open backend_common (SmallDiv SmallMod bool_to_tag bytes_to_mlstring closure_tag cons_tag is_exn_tag is_smallnum metadata nil_tag opw partial_app_tag small_enough_int smallnum_op tuple_tag)
open bvlSem (MutBlock ValueArray ref)
open closLang (BlockOp BoolNot BoolTest BoundsCheckArray BoundsCheckBit BoundsCheckBlock BoundsCheckByte Build Con ConcatByteVec ConfigGC Cons ConsExtend Const Constant CopyByte CopyWord DerefBit DerefByte DerefByteVec El ElemAt EqualConst FFI FP_bop FP_cmp FP_top FP_uop FinaliseCons FromList FromListByte GlobOp GreaterEq Install IntOp IsSmallnum Label LenEq Length LengthBlock LengthByte LengthByteVec LessEq ListAppend MemOp Mult MutCons PolyCompare PtrEqual Ref RefArray RefByte ScanByte Smallnum Str StringCmp TagEq TagLenEq ThunkOp ToListByte Update UpdateBit UpdateByte UpdateCons WordFromInt WordFromWord WordOp WordOpw WordShift WordShiftVar WordTest WordToInt XorByte block_op const const_part glob_op int_op mem_op op word_op)
open closSem (opw_lookup)
open dataLang (Assign Call Force If MakeSpace Move Raise Return Skip Tick op_requires_names op_space_reset prog)
open data_space (op_space_req)
open data_to_word (Add_location AnyArith_call_tree AppendLenLoop_location AppendMainLoop_location Append_location ByteCopyAdd_location ByteCopyAlign_location ByteCopyLoop_location ByteCopyNew_location ByteCopySub_location ByteCopy_location Compare1_location Compare_location Div_location Equal1_location Equal_location FromList1_location FromList_location MemCopy_location Mod_location Mul_location RefArray_location RefByte_location Replicate_location ScanEq_location ScanNeq_location SmallnumDivMod_location StringCmpLoop_location Sub_location WordCopyAdd_location WordCopyLoop_location WordCopySub_location WordCopy_location XorLoop_location)
open ffi (Diverge ExtCall FFI_outcome Fail Success Terminate behaviour call_FFI ffi_result ffi_state ffiname final_event io_event outcome)
open fpSem (fp_bop fp_bop_comp fp_cmp_comp fp_cmp_t fp_top fp_top_comp fp_uop fp_uop_comp)
open misc (shift_seq the)
open mlstring (explode implode mlstring strlen)
open multiword (b2n)
open semanticPrimitives (Cmp_type_error Cmp_val Rabort Rerr Rffi_error Rraise Rtimeout_error Rtype_error Rval abort cmp_result compare_int compare_lit copy_array error_result result str_cmp xor_bytes)
open semanticPrimitivesProps (shift_lookup)
open sptree (delete domain fromAList fromList insert inter lookup mk_wf size toList union)
open word_depth (call_tree max_depth)

inductive v where
  | Number (_ : Int)
  | Word64 (_ : word (Fin 64))
  | Block (_ : Nat) (_ : Nat) (_ : List v)
  | CodePtr (_ : Nat)
  | RefPtr (_ : Prop) (_ : Nat)
  deriving Inhabited

/- HOL4: ∀b. Boolv b = Block 0 (bool_to_tag b) [] -/
def Boolv (b : Prop) : v := v.Block 0 (bool_to_tag b) []

/- HOL4: Unit = Block 0 tuple_tag [] -/
def Unit : v := v.Block 0 tuple_tag []

structure limits where
  heap_limit : Nat
  length_limit : Nat
  stack_limit : Nat
  arch_64_bit : Prop
  has_fp_ops : Prop
  has_fp_tops : Prop
  deriving Inhabited

/- HOL4: ∀lims. arch_size lims = if lims.arch_64_bit then 64 else 32 -/
def arch_size (lims : limits) : Nat := if limits.arch_64_bit lims then 64 else 32

/- HOL4: ∀r n refs seen. check_res r (n,refs,seen) = if size refs ≤ size r then (n,refs,seen) else (n,r,seen) -/
def check_res {α β γ : Type} : spt β → α × spt β × γ → α × spt β × γ
  | r, (n, refs, seen) => if size refs ≤ size r then (n, refs, seen) else (n, r, seen)

/- HOL4: ∀arch64 i. small_num arch64 i ⇔ if arch64 then -(2 ** 62) ≤ i ∧ i < 2 ** 62 else -(2 ** 30) ≤ i ∧ i < 2 ** 30 -/
def small_num (arch64 : Prop) (i : Int) : Prop :=
  if arch64 then -int_exp (int_of_num 2) 62 ≤ i ∧ i < int_exp (int_of_num 2) 62
  else -int_exp (int_of_num 2) 30 ≤ i ∧ i < int_exp (int_of_num 2) 30

/- HOL4: ∀n arch64.
    bignum_digits arch64 n =
    if n = 0 then 0 else (let d = if arch64 then 64 else 32 in 1 + bignum_digits arch64 (n DIV 2 ** d)) -/
def bignum_digits : Prop → Nat → Nat
  | arch64, n =>
    if n = 0 then 0
    else
      let d := (if arch64 then 64 else 32 : Nat);
      (1 : Nat) + bignum_digits arch64 (n / (2 : Nat) ^ d)
  termination_by _ x => sizeOf x
  decreasing_by all_goals hol_decreasing

/- HOL4: ∀arch64 i. bignum_size arch64 i = 1 + bignum_digits arch64 (Num (ABS i)) -/
def bignum_size (arch64 : Prop) (i : Int) : Nat := 1 + bignum_digits arch64 (Num (ABS i))

/- HOL4: (∀seen refs lims. size_of lims [] refs seen = (0,refs,seen)) ∧
  (∀ys y x seen refs lims.
     size_of lims (x::y::ys) refs seen =
     (let
        (n1,refs1,seen1) = size_of lims (y::ys) refs seen;
        (n2,refs2,seen2) = size_of lims [x] refs1 seen1
      in
        (n1 + n2,refs2,seen2))) ∧ (∀v0 seen refs lims. size_of lims [Word64 v0] refs seen = (3,refs,seen)) ∧
  (∀seen refs lims i.
     size_of lims [Number i] refs seen =
     (if small_num lims.arch_64_bit i then 0 else bignum_size lims.arch_64_bit i,refs,seen)) ∧
  (∀v1 seen refs lims. size_of lims [CodePtr v1] refs seen = (0,refs,seen)) ∧
  (∀v2 seen refs r lims.
     size_of lims [RefPtr v2 r] refs seen =
     case lookup r refs of
       NONE => (0,refs,seen)
     | SOME (ValueArray vs) =>
       (let (n,refs',seen') = size_of lims vs (delete r refs) seen in (n + LENGTH vs + 1,refs',seen'))
     | SOME (ByteArray v3 bs) => (LENGTH bs DIV (arch_size lims DIV 8) + 2,delete r refs,seen)
     | SOME (Thunk v5 v) => (let (n,refs',seen') = size_of lims [v] (delete r refs) seen in (n + 2,refs',seen'))
     | SOME (MutBlock tg fin ls c rs) =>
       (let
          (n,refs',seen') = size_of lims (ls ++ [c] ++ rs) (delete r refs) seen
        in
          (n + LENGTH ls + LENGTH rs + 2,refs',seen'))) ∧
  (∀ts tag seen refs lims. size_of lims [Block ts tag []] refs seen = (if is_exn_tag tag then 1 else 0,refs,seen)) ∧
  ∀v24 v23 ts tag seen refs lims.
    size_of lims [Block ts tag (v23::v24)] refs seen =
    if IS_SOME (lookup ts seen) then (0,refs,seen)
    else
      (let
         (n,refs',seen') = size_of lims (v23::v24) refs (insert ts () seen)
       in
         (n + LENGTH (v23::v24) + 1,refs',seen')) -/
theorem check_res_size {A : Type} {r : spt (ref v)} {x : Nat × spt (ref v) × A} {n : Nat} {r1 : spt (ref v)} {s1 : A}
    (h : check_res r x = (n, r1, s1)) : sptree.size r1 ≤ sptree.size r := by
  obtain ⟨a, b, c⟩ := x
  simp only [check_res] at h
  split at h <;> (injection h with _ h; injection h with h _; subst h) <;> first | assumption | exact Nat.le_refl _

theorem check_res_id {A : Type} {r : spt (ref v)} {x : Nat × spt (ref v) × A} (h : sptree.size x.2.1 ≤ sptree.size r) : check_res r x = x := by
  obtain ⟨a, b, c⟩ := x
  simp only [check_res]; rw [if_pos h]
theorem check_res_le {A : Type} (r : spt (ref v)) (x : Nat × spt (ref v) × A) : sptree.size (check_res r x).2.1 ≤ sptree.size r :=
  check_res_size (n := (check_res r x).1) (s1 := (check_res r x).2.2) rfl
def size_of : limits → List v → spt (ref v) → spt _root_.Unit → Nat × spt (ref v) × spt _root_.Unit
  | lims, [], refs, seen => (0, refs, seen)
  | lims, x :: y :: ys, refs, seen =>
    match _h : check_res refs (size_of lims (y :: ys) refs seen) with
    | (n1, (refs1, seen1)) =>
      let (n2, (refs2, seen2)) := size_of lims [x] refs1 seen1;
      (n1 + n2, refs2, seen2)
  | lims, [v.Word64 v0], refs, seen => (3, refs, seen)
  | lims, [v.Number i], refs, seen =>
    (if small_num (limits.arch_64_bit lims) i then 0 else bignum_size (limits.arch_64_bit lims) i, refs, seen)
  | lims, [v.CodePtr v1], refs, seen => (0, refs, seen)
  | lims, [v.RefPtr v2 r], refs, seen =>
    match _h : lookup r refs with
    | none => (0, refs, seen)
    | some (.ValueArray vs) =>
      let (n, (refs', seen')) := size_of lims vs (delete r refs) seen;
      (n + LENGTH vs + (1 : Nat), refs', seen')
    | some (.ByteArray _ bs) => (LENGTH bs / (arch_size lims / (8 : Nat)) + (2 : Nat), delete r refs, seen)
    | some (.Thunk _ v) =>
      let (n, (refs', seen')) := size_of lims [v] (delete r refs) seen;
      (n + (2 : Nat), refs', seen')
    | some (.MutBlock _ _ ls c rs) =>
      let (n, (refs', seen')) := size_of lims (APPEND (APPEND ls [c]) rs) (delete r refs) seen;
      (n + LENGTH ls + LENGTH rs + (2 : Nat), refs', seen')
  | lims, [v.Block ts tag []], refs, seen => (if is_exn_tag tag then 1 else 0, refs, seen)
  | lims, [v.Block ts tag (v23 :: v24)], refs, seen =>
    if IS_SOME (lookup ts seen) then (0, refs, seen)
    else
      let (n, (refs', seen')) := size_of lims (v23 :: v24) refs (sptree.insert ts () seen);
      (n + LENGTH (v23 :: v24) + (1 : Nat), refs', seen')
  termination_by _ vs refs _ => (sptree.size refs, sizeOf vs)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ ((word_depth.Aux.size_delete_bounds _ _).2 _ (by assumption))
      | (apply Prod.Lex.right; simp; done)
      | (apply Prod.Lex.right; simp; omega)
      | (have hs := check_res_size _h
         rcases Nat.lt_or_eq_of_le hs with h1 | h1
         · exact Prod.Lex.left _ _ h1
         · rw [h1]; apply Prod.Lex.right; cases ys <;> simp <;> omega)

theorem size_of_size (lims : limits) (vs : List v) (refs : spt (ref v)) (seen : spt _root_.Unit) :
    sptree.size (size_of lims vs refs seen).2.1 ≤ sptree.size refs := by
  have sd := fun (r : Nat) (t : spt (ref v)) => (word_depth.Aux.size_delete_bounds t r)
  match vs with
  | [] => rw [size_of]; exact Nat.le_refl _
  | x :: y :: ys =>
    rw [size_of]
    have h1 := check_res_le refs (size_of lims (y :: ys) refs seen)
    revert h1
    generalize check_res refs (size_of lims (y :: ys) refs seen) = q
    obtain ⟨n1, r1, s1⟩ := q
    intro h1
    exact Nat.le_trans (size_of_size lims [x] r1 s1) h1
  | [.Word64 _] => rw [size_of]; exact Nat.le_refl _
  | [.Number _] => rw [size_of]; exact Nat.le_refl _
  | [.CodePtr _] => rw [size_of]; exact Nat.le_refl _
  | [.RefPtr _ r] =>
    rw [size_of]
    split
    · exact Nat.le_refl _
    · next vs h => exact Nat.le_trans (size_of_size lims vs (delete r refs) seen) (sd _ _).1
    · exact (sd _ _).1
    · next v h => exact Nat.le_trans (size_of_size lims [v] (delete r refs) seen) (sd _ _).1
    · next ls c rs h => exact Nat.le_trans (size_of_size lims (APPEND (APPEND ls [c]) rs) (delete r refs) seen) (sd _ _).1
  | [.Block _ _ []] => rw [size_of]; exact Nat.le_refl _
  | [.Block ts _ (a :: l)] =>
    rw [size_of]
    split
    · exact Nat.le_refl _
    · exact size_of_size lims (a :: l) refs (sptree.insert ts () seen)
  termination_by (sptree.size refs, sizeOf vs)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ ((word_depth.Aux.size_delete_bounds _ _).2 _ (by assumption))
      | (apply Prod.Lex.right; simp; done)
      | (apply Prod.Lex.right; simp; omega)
      | (rcases Nat.lt_or_eq_of_le h1 with h1 | h1
         · exact Prod.Lex.left _ _ h1
         · simp only at h1; rw [h1]; apply Prod.Lex.right; cases ys <;> simp <;> omega)


inductive stack where
  | Env (_ : Option Nat) (_ : spt v)
  | Exc (_ : Option Nat) (_ : spt v) (_ : Nat)
  deriving Inhabited

/- HOL4: (∀v0 env. extract_stack (Env v0 env) = toList env) ∧ ∀v1 env v2. extract_stack (Exc v1 env v2) = toList env -/
def extract_stack : stack → List v
  | stack.Env v0 env => toList env
  | stack.Exc v1 env v2 => toList env

/- HOL4: global_to_vs NONE = [] ∧ ∀n. global_to_vs (SOME n) = [RefPtr T n] -/
def global_to_vs : Option Nat → List v
  | none => []
  | some n => [v.RefPtr True n]

structure state (γ ffi : Type) where
  locals : spt v
  locals_size : Option Nat
  stack : List stack
  stack_max : Option Nat
  stack_frame_sizes : spt Nat
  global : Option Nat
  handler : Nat
  refs : spt (ref v)
  compile : γ → List (Nat × Nat × prog × metadata) → Option (mlstring × List (word (Fin 64)) × γ)
  clock : Nat
  arch_width : asm.arch_width
  code : spt (Nat × prog × metadata)
  ffi : ffi_state ffi
  space : Nat
  tstamps : Option Nat
  limits : limits
  safe_for_space : Prop
  peak_heap_length : Nat
  compile_oracle : Nat → γ × List (Nat × Nat × prog × metadata)
  ptr_eq_oracle : Nat → Nat → Prop

/- HOL4: ∀s. stack_to_vs s = toList s.locals ++ FLAT (MAP extract_stack s.stack) ++ global_to_vs s.global -/
def stack_to_vs {γ ffi : Type} (s : state γ ffi) : List v :=
  APPEND (APPEND (toList (state.locals s)) (FLAT (MAP extract_stack (state.stack s)))) (global_to_vs (state.global s))

/- HOL4: ∀s. size_of_heap s = (let (n,_0,_1) = size_of s.limits (stack_to_vs s) s.refs LN in n) -/
def size_of_heap {γ ffi : Type} (s : state γ ffi) : Nat :=
  let (n, (_, _)) := size_of (state.limits s) (stack_to_vs s) (state.refs s) LN;
  n

/- HOL4: ∀refs. no_thunks_in_refs refs ⇔ ∀k e v. lookup k refs ≠ SOME (Thunk e v) -/
def no_thunks_in_refs {α : Type} (refs : spt (ref α)) : Prop :=
  ∀ (k : Nat) (e : thunk_mode) (v : α), ¬lookup k refs = some (bvlSem.Thunk e v)

/- HOL4: ∀s k. add_space s k = s with <|space := k; safe_for_space := add_space_safe k s; peak_heap_length := heap_peak k s|> -/
def add_space {γ ffi : Type} (s : state γ ffi) (k : Nat) : state γ ffi :=
  { s with
    space := k,
    safe_for_space :=
      state.safe_for_space s ∧
        no_thunks_in_refs (state.refs s) ∧ size_of_heap s + k ≤ limits.heap_limit (state.limits s),
    peak_heap_length := MAX (state.peak_heap_length s) (size_of_heap s + k) }

/- HOL4: ∀op_args s. size_of_heap_args op_args s = (let (n,_0,_1) = size_of s.limits (op_args ++ stack_to_vs s) s.refs LN in n) -/
def size_of_heap_args {γ ffi : Type} (op_args : List v) (s : state γ ffi) : Nat :=
  let (n, (_, _)) := size_of (state.limits s) (APPEND op_args (stack_to_vs s)) (state.refs s) LN;
  n

/- HOL4: ∀k s. consume_space k s = if s.space < k then NONE else SOME (s with space := s.space − k) -/
def consume_space {γ ffi : Type} (k : Nat) (s : state γ ffi) : Option (state γ ffi) :=
  if state.space s < k then none else some { s with space := state.space s - k }

/- HOL4: ∀op v0. allowed_op op v0 ⇔ op ≠ Install ∧ ∀t i. op ≠ MemOp (MutCons t i) -/
def allowed_op (op : closLang.op) (v0 : α) : Prop := ¬op = Install ∧ ∀ (t i : Nat), ¬op = MemOp (MutCons t i)

/- HOL4: (∀ts tag. v_to_list (Block ts tag []) = if tag = nil_tag then SOME [] else NONE) ∧
  (∀ts tag h bt.
     v_to_list (Block ts tag [h; bt]) =
     if tag = cons_tag then case v_to_list bt of NONE => NONE | SOME t => SOME (h::t) else NONE) ∧
  (∀v. v_to_list (Number v) = NONE) ∧ (∀v1. v_to_list (Word64 v1) = NONE) ∧
  (∀v3 v2 v16. v_to_list (Block v2 v3 [v16]) = NONE) ∧
  (∀v3 v25 v24 v20 v2 v16. v_to_list (Block v2 v3 (v16::v20::v24::v25)) = NONE) ∧ (∀v5. v_to_list (CodePtr v5) = NONE) ∧
  ∀v7 v6. v_to_list (RefPtr v6 v7) = NONE -/
def v_to_list : v → Option (List v)
  | v.Block ts tag [] => if tag = nil_tag then some [] else none
  | v.Block ts tag [h, bt] =>
    if tag = cons_tag then
      match v_to_list bt with
      | none => none
      | some t => some (h :: t)
    else none
  | dataSem.v.Number v => none
  | v.Word64 v1 => none
  | v.Block v2 v3 [v16] => none
  | v.Block v2 v3 (v16 :: v20 :: v24 :: v25) => none
  | v.CodePtr v5 => none
  | v.RefPtr v6 v7 => none

/- HOL4: space_consumed s (BlockOp (ConsExtend tag)) (Block v0 v1 xs'::Number lower::Number len::Number tot::xs) =
  LENGTH (xs ++ TAKE (Num len) (DROP (Num lower) xs')) + 1 ∧
  space_consumed s (MemOp (CopyWord T)) [src; off; Number len] = (if len = 0 then 0 else Num len + 1) ∧
  space_consumed s (MemOp RefArray) [Number len; v2] = Num len + 1 ∧
  space_consumed s (MemOp (RefByte v3)) [Number len; v4] = Num len DIV (arch_size s.limits DIV 8) + 2 ∧
  space_consumed s (MemOp (CopyByte T)) [v5; v6; Number len] = Num len DIV (arch_size s.limits DIV 8) + 2 ∧
  space_consumed s (BlockOp (FromList n)) [Number len; lv] = Num len + 1 ∧
  space_consumed s (IntOp Add) [Number i1; Number i2] =
  (if
     small_num s.limits.arch_64_bit i1 ∧ small_num s.limits.arch_64_bit i2 ∧ small_num s.limits.arch_64_bit (i1 + i2)
   then
     0
   else (let il = bignum_size s.limits.arch_64_bit i1; jl = bignum_size s.limits.arch_64_bit i2 in 2 * il + 2 * jl)) ∧
  space_consumed s (IntOp Sub) [Number i1; Number i2] =
  (if
     small_num s.limits.arch_64_bit i1 ∧ small_num s.limits.arch_64_bit i2 ∧ small_num s.limits.arch_64_bit (i1 − i2)
   then
     0
   else (let il = bignum_size s.limits.arch_64_bit i1; jl = bignum_size s.limits.arch_64_bit i2 in 2 * il + 2 * jl)) ∧
  space_consumed s (IntOp Mult) [Number i1; Number i2] =
  (if
     small_num s.limits.arch_64_bit i1 ∧ 0 ≤ i1 ∧ small_num s.limits.arch_64_bit i2 ∧ 0 ≤ i2 ∧
     small_num s.limits.arch_64_bit (i1 * i2)
   then
     0
   else (let il = bignum_size s.limits.arch_64_bit i1; jl = bignum_size s.limits.arch_64_bit i2 in 2 * il + 2 * jl)) ∧
  space_consumed s (IntOp Div) [Number i1; Number i2] =
  (if
     small_num s.limits.arch_64_bit i1 ∧ 0 ≤ i1 ∧ small_num s.limits.arch_64_bit i2 ∧ 0 ≤ i2 ∧
     small_num s.limits.arch_64_bit (i1 / i2)
   then
     0
   else (let il = bignum_size s.limits.arch_64_bit i1; jl = bignum_size s.limits.arch_64_bit i2 in 2 * il + 2 * jl)) ∧
  space_consumed s (IntOp Mod) [Number i1; Number i2] =
  (if
     small_num s.limits.arch_64_bit i1 ∧ 0 ≤ i1 ∧ small_num s.limits.arch_64_bit i2 ∧ 0 ≤ i2 ∧
     small_num s.limits.arch_64_bit (i1 % i2)
   then
     0
   else (let il = bignum_size s.limits.arch_64_bit i1; jl = bignum_size s.limits.arch_64_bit i2 in 2 * il + 2 * jl)) ∧
  space_consumed s (BlockOp ListAppend) [lv1; lv2] = (case v_to_list lv1 of NONE => 0 | SOME l => SUC (LENGTH l) * 3) ∧
  space_consumed s op [] = 0 ∧ space_consumed s op [v10] = 0 ∧ space_consumed s (Label v22) [v10; v14] = 0 ∧
  space_consumed s (FFI v23) [v10; v14] = 0 ∧ space_consumed s (IntOp (Const v70)) [Number v54; Number v38] = 0 ∧
  space_consumed s (IntOp Less) [Number v54; Number v38] = 0 ∧
  space_consumed s (IntOp LessEq) [Number v54; Number v38] = 0 ∧
  space_consumed s (IntOp Greater) [Number v54; Number v38] = 0 ∧
  space_consumed s (IntOp GreaterEq) [Number v54; Number v38] = 0 ∧
  space_consumed s (IntOp (IsSmallnum v71)) [Number v54; Number v38] = 0 ∧
  space_consumed s (IntOp (Smallnum v72)) [Number v54; Number v38] = 0 ∧
  space_consumed s (IntOp v24) [Word64 v55; Number v38] = 0 ∧
  space_consumed s (IntOp v24) [Block v56 v57 v58; Number v38] = 0 ∧
  space_consumed s (IntOp v24) [CodePtr v59; Number v38] = 0 ∧
  space_consumed s (IntOp v24) [RefPtr v60 v61; Number v38] = 0 ∧ space_consumed s (IntOp v24) [v10; Word64 v39] = 0 ∧
  space_consumed s (IntOp v24) [v10; Block v40 v41 v42] = 0 ∧ space_consumed s (IntOp v24) [v10; CodePtr v43] = 0 ∧
  space_consumed s (IntOp v24) [v10; RefPtr v44 v45] = 0 ∧ space_consumed s (WordOp v25) [v10; v14] = 0 ∧
  space_consumed s (BlockOp (Cons v76)) [v10; v14] = 0 ∧ space_consumed s (BlockOp (ElemAt v77)) [v10; v14] = 0 ∧
  space_consumed s (BlockOp (TagLenEq v78 v79)) [v10; v14] = 0 ∧ space_consumed s (BlockOp (LenEq v80)) [v10; v14] = 0 ∧
  space_consumed s (BlockOp (TagEq v81)) [v10; v14] = 0 ∧ space_consumed s (BlockOp LengthBlock) [v10; v14] = 0 ∧
  space_consumed s (BlockOp (BoolTest v82)) [v10; v14] = 0 ∧ space_consumed s (BlockOp BoolNot) [v10; v14] = 0 ∧
  space_consumed s (BlockOp BoundsCheckBlock) [v10; v14] = 0 ∧
  space_consumed s (BlockOp (ConsExtend v83)) [v10; v14] = 0 ∧
  space_consumed s (BlockOp (FromList v84)) [Word64 v101; v14] = 0 ∧
  space_consumed s (BlockOp (FromList v84)) [Block v102 v103 v104; v14] = 0 ∧
  space_consumed s (BlockOp (FromList v84)) [CodePtr v105; v14] = 0 ∧
  space_consumed s (BlockOp (FromList v84)) [RefPtr v106 v107; v14] = 0 ∧
  space_consumed s (BlockOp (Constant v85)) [v10; v14] = 0 ∧ space_consumed s (BlockOp Equal) [v10; v14] = 0 ∧
  space_consumed s (BlockOp PolyCompare) [v10; v14] = 0 ∧ space_consumed s (BlockOp PtrEqual) [v10; v14] = 0 ∧
  space_consumed s (BlockOp (EqualConst v86)) [v10; v14] = 0 ∧ space_consumed s (BlockOp (Build v87)) [v10; v14] = 0 ∧
  space_consumed s (GlobOp v27) [v10; v14] = 0 ∧ space_consumed s (MemOp Ref) [Number v116; v14] = 0 ∧
  space_consumed s (MemOp Update) [Number v116; v14] = 0 ∧ space_consumed s (MemOp El) [Number v116; v14] = 0 ∧
  space_consumed s (MemOp Length) [Number v116; v14] = 0 ∧ space_consumed s (MemOp LengthByte) [Number v116; v14] = 0 ∧
  space_consumed s (MemOp (ScanByte v133)) [Number v116; v14] = 0 ∧
  space_consumed s (MemOp DerefByte) [Number v116; v14] = 0 ∧
  space_consumed s (MemOp UpdateByte) [Number v116; v14] = 0 ∧
  space_consumed s (MemOp DerefBit) [Number v116; v14] = 0 ∧ space_consumed s (MemOp UpdateBit) [Number v116; v14] = 0 ∧
  space_consumed s (MemOp ConcatByteVec) [Number v116; v14] = 0 ∧
  space_consumed s (MemOp (CopyWord v134)) [Number v116; v14] = 0 ∧
  space_consumed s (MemOp (CopyByte v135)) [Number v116; v14] = 0 ∧
  space_consumed s (MemOp FromListByte) [Number v116; v14] = 0 ∧
  space_consumed s (MemOp ToListByte) [Number v116; v14] = 0 ∧
  space_consumed s (MemOp LengthByteVec) [Number v116; v14] = 0 ∧
  space_consumed s (MemOp DerefByteVec) [Number v116; v14] = 0 ∧
  space_consumed s (MemOp (StringCmp v136 v137)) [Number v116; v14] = 0 ∧
  space_consumed s (MemOp XorByte) [Number v116; v14] = 0 ∧
  space_consumed s (MemOp BoundsCheckArray) [Number v116; v14] = 0 ∧
  space_consumed s (MemOp BoundsCheckBit) [Number v116; v14] = 0 ∧
  space_consumed s (MemOp (BoundsCheckByte v138)) [Number v116; v14] = 0 ∧
  space_consumed s (MemOp (MutCons v139 v140)) [Number v116; v14] = 0 ∧
  space_consumed s (MemOp UpdateCons) [Number v116; v14] = 0 ∧
  space_consumed s (MemOp FinaliseCons) [Number v116; v14] = 0 ∧
  space_consumed s (MemOp ConfigGC) [Number v116; v14] = 0 ∧ space_consumed s (MemOp v28) [Word64 v117; v14] = 0 ∧
  space_consumed s (MemOp v28) [Block v118 v119 v120; v14] = 0 ∧ space_consumed s (MemOp v28) [CodePtr v121; v14] = 0 ∧
  space_consumed s (MemOp v28) [RefPtr v122 v123; v14] = 0 ∧ space_consumed s Install [v10; v14] = 0 ∧
  space_consumed s (ThunkOp v29) [v10; v14] = 0 ∧ space_consumed s (Label v170) [v10; v14; Number v154] = 0 ∧
  space_consumed s (FFI v171) [v10; v14; Number v154] = 0 ∧ space_consumed s (IntOp v172) [v10; v14; Number v154] = 0 ∧
  space_consumed s (WordOp v173) [v10; v14; Number v154] = 0 ∧
  space_consumed s (BlockOp v174) [v10; v14; Number v154] = 0 ∧
  space_consumed s (GlobOp v175) [v10; v14; Number v154] = 0 ∧
  space_consumed s (MemOp Ref) [v10; v14; Number v154] = 0 ∧
  space_consumed s (MemOp Update) [v10; v14; Number v154] = 0 ∧
  space_consumed s (MemOp El) [v10; v14; Number v154] = 0 ∧
  space_consumed s (MemOp Length) [v10; v14; Number v154] = 0 ∧
  space_consumed s (MemOp LengthByte) [v10; v14; Number v154] = 0 ∧
  space_consumed s (MemOp (RefByte v186)) [v10; v14; Number v154] = 0 ∧
  space_consumed s (MemOp RefArray) [v10; v14; Number v154] = 0 ∧
  space_consumed s (MemOp (ScanByte v187)) [v10; v14; Number v154] = 0 ∧
  space_consumed s (MemOp DerefByte) [v10; v14; Number v154] = 0 ∧
  space_consumed s (MemOp UpdateByte) [v10; v14; Number v154] = 0 ∧
  space_consumed s (MemOp DerefBit) [v10; v14; Number v154] = 0 ∧
  space_consumed s (MemOp UpdateBit) [v10; v14; Number v154] = 0 ∧
  space_consumed s (MemOp ConcatByteVec) [v10; v14; Number v154] = 0 ∧
  space_consumed s (MemOp (CopyWord F)) [v10; v14; Number v154] = 0 ∧
  space_consumed s (MemOp (CopyByte F)) [v10; v14; Number v154] = 0 ∧
  space_consumed s (MemOp FromListByte) [v10; v14; Number v154] = 0 ∧
  space_consumed s (MemOp ToListByte) [v10; v14; Number v154] = 0 ∧
  space_consumed s (MemOp LengthByteVec) [v10; v14; Number v154] = 0 ∧
  space_consumed s (MemOp DerefByteVec) [v10; v14; Number v154] = 0 ∧
  space_consumed s (MemOp (StringCmp v190 v191)) [v10; v14; Number v154] = 0 ∧
  space_consumed s (MemOp XorByte) [v10; v14; Number v154] = 0 ∧
  space_consumed s (MemOp BoundsCheckArray) [v10; v14; Number v154] = 0 ∧
  space_consumed s (MemOp BoundsCheckBit) [v10; v14; Number v154] = 0 ∧
  space_consumed s (MemOp (BoundsCheckByte v192)) [v10; v14; Number v154] = 0 ∧
  space_consumed s (MemOp (MutCons v193 v194)) [v10; v14; Number v154] = 0 ∧
  space_consumed s (MemOp UpdateCons) [v10; v14; Number v154] = 0 ∧
  space_consumed s (MemOp FinaliseCons) [v10; v14; Number v154] = 0 ∧
  space_consumed s (MemOp ConfigGC) [v10; v14; Number v154] = 0 ∧ space_consumed s Install [v10; v14; Number v154] = 0 ∧
  space_consumed s (ThunkOp v177) [v10; v14; Number v154] = 0 ∧ space_consumed s op [v10; v14; Word64 v155] = 0 ∧
  space_consumed s op [v10; v14; Block v156 v157 v158] = 0 ∧ space_consumed s op [v10; v14; CodePtr v159] = 0 ∧
  space_consumed s op [v10; v14; RefPtr v160 v161] = 0 ∧ space_consumed s op (Number v204::v14::v18::v150::v151) = 0 ∧
  space_consumed s op (Word64 v205::v14::v18::v150::v151) = 0 ∧
  space_consumed s (Label v268) (Block v206 v207 v208::Number v252::Number v236::Number v220::v151) = 0 ∧
  space_consumed s (FFI v269) (Block v206 v207 v208::Number v252::Number v236::Number v220::v151) = 0 ∧
  space_consumed s (IntOp v270) (Block v206 v207 v208::Number v252::Number v236::Number v220::v151) = 0 ∧
  space_consumed s (WordOp v271) (Block v206 v207 v208::Number v252::Number v236::Number v220::v151) = 0 ∧
  space_consumed s (BlockOp (Cons v284)) (Block v206 v207 v208::Number v252::Number v236::Number v220::v151) = 0 ∧
  space_consumed s (BlockOp (ElemAt v285)) (Block v206 v207 v208::Number v252::Number v236::Number v220::v151) = 0 ∧
  space_consumed s (BlockOp (TagLenEq v286 v287)) (Block v206 v207 v208::Number v252::Number v236::Number v220::v151) =
  0 ∧ space_consumed s (BlockOp (LenEq v288)) (Block v206 v207 v208::Number v252::Number v236::Number v220::v151) = 0 ∧
  space_consumed s (BlockOp (TagEq v289)) (Block v206 v207 v208::Number v252::Number v236::Number v220::v151) = 0 ∧
  space_consumed s (BlockOp LengthBlock) (Block v206 v207 v208::Number v252::Number v236::Number v220::v151) = 0 ∧
  space_consumed s (BlockOp (BoolTest v290)) (Block v206 v207 v208::Number v252::Number v236::Number v220::v151) = 0 ∧
  space_consumed s (BlockOp BoolNot) (Block v206 v207 v208::Number v252::Number v236::Number v220::v151) = 0 ∧
  space_consumed s (BlockOp BoundsCheckBlock) (Block v206 v207 v208::Number v252::Number v236::Number v220::v151) = 0 ∧
  space_consumed s (BlockOp (FromList v292)) (Block v206 v207 v208::Number v252::Number v236::Number v220::v151) = 0 ∧
  space_consumed s (BlockOp ListAppend) (Block v206 v207 v208::Number v252::Number v236::Number v220::v151) = 0 ∧
  space_consumed s (BlockOp (Constant v293)) (Block v206 v207 v208::Number v252::Number v236::Number v220::v151) = 0 ∧
  space_consumed s (BlockOp Equal) (Block v206 v207 v208::Number v252::Number v236::Number v220::v151) = 0 ∧
  space_consumed s (BlockOp PolyCompare) (Block v206 v207 v208::Number v252::Number v236::Number v220::v151) = 0 ∧
  space_consumed s (BlockOp PtrEqual) (Block v206 v207 v208::Number v252::Number v236::Number v220::v151) = 0 ∧
  space_consumed s (BlockOp (EqualConst v294)) (Block v206 v207 v208::Number v252::Number v236::Number v220::v151) = 0 ∧
  space_consumed s (BlockOp (Build v295)) (Block v206 v207 v208::Number v252::Number v236::Number v220::v151) = 0 ∧
  space_consumed s (GlobOp v273) (Block v206 v207 v208::Number v252::Number v236::Number v220::v151) = 0 ∧
  space_consumed s (MemOp v274) (Block v206 v207 v208::Number v252::Number v236::Number v220::v151) = 0 ∧
  space_consumed s Install (Block v206 v207 v208::Number v252::Number v236::Number v220::v151) = 0 ∧
  space_consumed s (ThunkOp v275) (Block v206 v207 v208::Number v252::Number v236::Number v220::v151) = 0 ∧
  space_consumed s op (Block v206 v207 v208::Word64 v253::Number v236::Number v220::v151) = 0 ∧
  space_consumed s op (Block v206 v207 v208::Block v254 v255 v256::Number v236::Number v220::v151) = 0 ∧
  space_consumed s op (Block v206 v207 v208::CodePtr v257::Number v236::Number v220::v151) = 0 ∧
  space_consumed s op (Block v206 v207 v208::RefPtr v258 v259::Number v236::Number v220::v151) = 0 ∧
  space_consumed s op (Block v206 v207 v208::v14::Word64 v237::Number v220::v151) = 0 ∧
  space_consumed s op (Block v206 v207 v208::v14::Block v238 v239 v240::Number v220::v151) = 0 ∧
  space_consumed s op (Block v206 v207 v208::v14::CodePtr v241::Number v220::v151) = 0 ∧
  space_consumed s op (Block v206 v207 v208::v14::RefPtr v242 v243::Number v220::v151) = 0 ∧
  space_consumed s op (Block v206 v207 v208::v14::v18::Word64 v221::v151) = 0 ∧
  space_consumed s op (Block v206 v207 v208::v14::v18::Block v222 v223 v224::v151) = 0 ∧
  space_consumed s op (Block v206 v207 v208::v14::v18::CodePtr v225::v151) = 0 ∧
  space_consumed s op (Block v206 v207 v208::v14::v18::RefPtr v226 v227::v151) = 0 ∧
  space_consumed s op (CodePtr v209::v14::v18::v150::v151) = 0 ∧
  space_consumed s op (RefPtr v210 v211::v14::v18::v150::v151) = 0 -/
def space_consumed {γ ffi : Type} : state γ ffi → closLang.op → List v → Nat
  | s, BlockOp (ConsExtend tag), v.Block v0 v1 xs' :: v.Number lower :: v.Number len :: v.Number tot :: xs =>
    LENGTH (APPEND xs (TAKE (Num len) (DROP (Num lower) xs'))) + 1
  | s, MemOp (CopyWord b), [src, off, v.Number len] =>
    if b then (if len = int_of_num 0 then 0 else Num len + 1) else (0)
  | s, MemOp RefArray, [v.Number len, v2] => Num len + 1
  | s, MemOp (RefByte v3), [v.Number len, v4] => Num len / (arch_size (state.limits s) / 8) + 2
  | s, MemOp (CopyByte b), [v5, v6, v.Number len] =>
    if b then (Num len / (arch_size (state.limits s) / 8) + 2) else (0)
  | s, BlockOp (FromList n), [v.Number len, lv] => Num len + 1
  | s, IntOp int_op.Add, [v.Number i1, v.Number i2] =>
    if
        small_num (limits.arch_64_bit (state.limits s)) i1 ∧
          small_num (limits.arch_64_bit (state.limits s)) i2 ∧
            small_num (limits.arch_64_bit (state.limits s)) (i1 + i2) then
      0
    else
      let il := bignum_size (limits.arch_64_bit (state.limits s)) i1;
      let jl := bignum_size (limits.arch_64_bit (state.limits s)) i2;
      2 * il + 2 * jl
  | s, IntOp int_op.Sub, [v.Number i1, v.Number i2] =>
    if
        small_num (limits.arch_64_bit (state.limits s)) i1 ∧
          small_num (limits.arch_64_bit (state.limits s)) i2 ∧
            small_num (limits.arch_64_bit (state.limits s)) (i1 - i2) then
      0
    else
      let il := bignum_size (limits.arch_64_bit (state.limits s)) i1;
      let jl := bignum_size (limits.arch_64_bit (state.limits s)) i2;
      2 * il + 2 * jl
  | s, IntOp Mult, [v.Number i1, v.Number i2] =>
    if
        small_num (limits.arch_64_bit (state.limits s)) i1 ∧
          int_of_num 0 ≤ i1 ∧
            small_num (limits.arch_64_bit (state.limits s)) i2 ∧
              int_of_num 0 ≤ i2 ∧ small_num (limits.arch_64_bit (state.limits s)) (i1 * i2) then
      0
    else
      let il := bignum_size (limits.arch_64_bit (state.limits s)) i1;
      let jl := bignum_size (limits.arch_64_bit (state.limits s)) i2;
      2 * il + 2 * jl
  | s, IntOp int_op.Div, [v.Number i1, v.Number i2] =>
    if
        small_num (limits.arch_64_bit (state.limits s)) i1 ∧
          int_of_num 0 ≤ i1 ∧
            small_num (limits.arch_64_bit (state.limits s)) i2 ∧
              int_of_num 0 ≤ i2 ∧ small_num (limits.arch_64_bit (state.limits s)) (int_div i1 i2) then
      0
    else
      let il := bignum_size (limits.arch_64_bit (state.limits s)) i1;
      let jl := bignum_size (limits.arch_64_bit (state.limits s)) i2;
      2 * il + 2 * jl
  | s, IntOp int_op.Mod, [v.Number i1, v.Number i2] =>
    if
        small_num (limits.arch_64_bit (state.limits s)) i1 ∧
          int_of_num 0 ≤ i1 ∧
            small_num (limits.arch_64_bit (state.limits s)) i2 ∧
              int_of_num 0 ≤ i2 ∧ small_num (limits.arch_64_bit (state.limits s)) (int_mod i1 i2) then
      0
    else
      let il := bignum_size (limits.arch_64_bit (state.limits s)) i1;
      let jl := bignum_size (limits.arch_64_bit (state.limits s)) i2;
      2 * il + 2 * jl
  | s, BlockOp ListAppend, [lv1, lv2] =>
    match v_to_list lv1 with
    | none => 0
    | some l => Nat.succ (LENGTH l) * 3
  | s, op, [] => 0
  | s, op, [v10] => 0
  | s, Label v22, [v10, v14] => 0
  | s, FFI v23, [v10, v14] => 0
  | s, IntOp (Const v70), [v.Number v54, v.Number v38] => 0
  | s, IntOp closLang.Less, [v.Number v54, v.Number v38] => 0
  | s, IntOp LessEq, [v.Number v54, v.Number v38] => 0
  | s, IntOp closLang.Greater, [v.Number v54, v.Number v38] => 0
  | s, IntOp GreaterEq, [v.Number v54, v.Number v38] => 0
  | s, IntOp (IsSmallnum v71), [v.Number v54, v.Number v38] => 0
  | s, IntOp (Smallnum v72), [v.Number v54, v.Number v38] => 0
  | s, IntOp v24, [v.Word64 v55, v.Number v38] => 0
  | s, IntOp v24, [v.Block v56 v57 v58, v.Number v38] => 0
  | s, IntOp v24, [v.CodePtr v59, v.Number v38] => 0
  | s, IntOp v24, [v.RefPtr v60 v61, v.Number v38] => 0
  | s, IntOp v24, [v10, v.Word64 v39] => 0
  | s, IntOp v24, [v10, v.Block v40 v41 v42] => 0
  | s, IntOp v24, [v10, v.CodePtr v43] => 0
  | s, IntOp v24, [v10, v.RefPtr v44 v45] => 0
  | s, WordOp v25, [v10, v14] => 0
  | s, BlockOp (Cons v76), [v10, v14] => 0
  | s, BlockOp (ElemAt v77), [v10, v14] => 0
  | s, BlockOp (TagLenEq v78 v79), [v10, v14] => 0
  | s, BlockOp (LenEq v80), [v10, v14] => 0
  | s, BlockOp (TagEq v81), [v10, v14] => 0
  | s, BlockOp LengthBlock, [v10, v14] => 0
  | s, BlockOp (BoolTest v82), [v10, v14] => 0
  | s, BlockOp BoolNot, [v10, v14] => 0
  | s, BlockOp BoundsCheckBlock, [v10, v14] => 0
  | s, BlockOp (ConsExtend v83), [v10, v14] => 0
  | s, BlockOp (FromList v84), [v.Word64 v101, v14] => 0
  | s, BlockOp (FromList v84), [v.Block v102 v103 v104, v14] => 0
  | s, BlockOp (FromList v84), [v.CodePtr v105, v14] => 0
  | s, BlockOp (FromList v84), [v.RefPtr v106 v107, v14] => 0
  | s, BlockOp (Constant v85), [v10, v14] => 0
  | s, BlockOp closLang.Equal, [v10, v14] => 0
  | s, BlockOp PolyCompare, [v10, v14] => 0
  | s, BlockOp PtrEqual, [v10, v14] => 0
  | s, BlockOp (EqualConst v86), [v10, v14] => 0
  | s, BlockOp (Build v87), [v10, v14] => 0
  | s, GlobOp v27, [v10, v14] => 0
  | s, MemOp Ref, [v.Number v116, v14] => 0
  | s, MemOp Update, [v.Number v116, v14] => 0
  | s, MemOp El, [v.Number v116, v14] => 0
  | s, MemOp Length, [v.Number v116, v14] => 0
  | s, MemOp LengthByte, [v.Number v116, v14] => 0
  | s, MemOp (ScanByte v133), [v.Number v116, v14] => 0
  | s, MemOp DerefByte, [v.Number v116, v14] => 0
  | s, MemOp UpdateByte, [v.Number v116, v14] => 0
  | s, MemOp DerefBit, [v.Number v116, v14] => 0
  | s, MemOp UpdateBit, [v.Number v116, v14] => 0
  | s, MemOp ConcatByteVec, [v.Number v116, v14] => 0
  | s, MemOp (CopyWord v134), [v.Number v116, v14] => 0
  | s, MemOp (CopyByte v135), [v.Number v116, v14] => 0
  | s, MemOp FromListByte, [v.Number v116, v14] => 0
  | s, MemOp ToListByte, [v.Number v116, v14] => 0
  | s, MemOp LengthByteVec, [v.Number v116, v14] => 0
  | s, MemOp DerefByteVec, [v.Number v116, v14] => 0
  | s, MemOp (StringCmp v136 v137), [v.Number v116, v14] => 0
  | s, MemOp XorByte, [v.Number v116, v14] => 0
  | s, MemOp BoundsCheckArray, [v.Number v116, v14] => 0
  | s, MemOp BoundsCheckBit, [v.Number v116, v14] => 0
  | s, MemOp (BoundsCheckByte v138), [v.Number v116, v14] => 0
  | s, MemOp (MutCons v139 v140), [v.Number v116, v14] => 0
  | s, MemOp UpdateCons, [v.Number v116, v14] => 0
  | s, MemOp FinaliseCons, [v.Number v116, v14] => 0
  | s, MemOp ConfigGC, [v.Number v116, v14] => 0
  | s, MemOp v28, [v.Word64 v117, v14] => 0
  | s, MemOp v28, [v.Block v118 v119 v120, v14] => 0
  | s, MemOp v28, [v.CodePtr v121, v14] => 0
  | s, MemOp v28, [v.RefPtr v122 v123, v14] => 0
  | s, Install, [v10, v14] => 0
  | s, ThunkOp v29, [v10, v14] => 0
  | s, Label v170, [v10, v14, v.Number v154] => 0
  | s, FFI v171, [v10, v14, v.Number v154] => 0
  | s, IntOp v172, [v10, v14, v.Number v154] => 0
  | s, WordOp v173, [v10, v14, v.Number v154] => 0
  | s, BlockOp v174, [v10, v14, v.Number v154] => 0
  | s, GlobOp v175, [v10, v14, v.Number v154] => 0
  | s, MemOp Ref, [v10, v14, v.Number v154] => 0
  | s, MemOp Update, [v10, v14, v.Number v154] => 0
  | s, MemOp El, [v10, v14, v.Number v154] => 0
  | s, MemOp Length, [v10, v14, v.Number v154] => 0
  | s, MemOp LengthByte, [v10, v14, v.Number v154] => 0
  | s, MemOp (RefByte v186), [v10, v14, v.Number v154] => 0
  | s, MemOp RefArray, [v10, v14, v.Number v154] => 0
  | s, MemOp (ScanByte v187), [v10, v14, v.Number v154] => 0
  | s, MemOp DerefByte, [v10, v14, v.Number v154] => 0
  | s, MemOp UpdateByte, [v10, v14, v.Number v154] => 0
  | s, MemOp DerefBit, [v10, v14, v.Number v154] => 0
  | s, MemOp UpdateBit, [v10, v14, v.Number v154] => 0
  | s, MemOp ConcatByteVec, [v10, v14, v.Number v154] => 0
  | s, MemOp FromListByte, [v10, v14, v.Number v154] => 0
  | s, MemOp ToListByte, [v10, v14, v.Number v154] => 0
  | s, MemOp LengthByteVec, [v10, v14, v.Number v154] => 0
  | s, MemOp DerefByteVec, [v10, v14, v.Number v154] => 0
  | s, MemOp (StringCmp v190 v191), [v10, v14, v.Number v154] => 0
  | s, MemOp XorByte, [v10, v14, v.Number v154] => 0
  | s, MemOp BoundsCheckArray, [v10, v14, v.Number v154] => 0
  | s, MemOp BoundsCheckBit, [v10, v14, v.Number v154] => 0
  | s, MemOp (BoundsCheckByte v192), [v10, v14, v.Number v154] => 0
  | s, MemOp (MutCons v193 v194), [v10, v14, v.Number v154] => 0
  | s, MemOp UpdateCons, [v10, v14, v.Number v154] => 0
  | s, MemOp FinaliseCons, [v10, v14, v.Number v154] => 0
  | s, MemOp ConfigGC, [v10, v14, v.Number v154] => 0
  | s, Install, [v10, v14, v.Number v154] => 0
  | s, ThunkOp v177, [v10, v14, v.Number v154] => 0
  | s, op, [v10, v14, v.Word64 v155] => 0
  | s, op, [v10, v14, v.Block v156 v157 v158] => 0
  | s, op, [v10, v14, v.CodePtr v159] => 0
  | s, op, [v10, v14, v.RefPtr v160 v161] => 0
  | s, op, v.Number v204 :: v14 :: v18 :: v150 :: v151 => 0
  | s, op, v.Word64 v205 :: v14 :: v18 :: v150 :: v151 => 0
  | s, Label v268, v.Block v206 v207 v208 :: v.Number v252 :: v.Number v236 :: v.Number v220 :: v151 => 0
  | s, FFI v269, v.Block v206 v207 v208 :: v.Number v252 :: v.Number v236 :: v.Number v220 :: v151 => 0
  | s, IntOp v270, v.Block v206 v207 v208 :: v.Number v252 :: v.Number v236 :: v.Number v220 :: v151 => 0
  | s, WordOp v271, v.Block v206 v207 v208 :: v.Number v252 :: v.Number v236 :: v.Number v220 :: v151 => 0
  | s, BlockOp (Cons v284), v.Block v206 v207 v208 :: v.Number v252 :: v.Number v236 :: v.Number v220 :: v151 =>
    0
  | s, BlockOp (ElemAt v285), v.Block v206 v207 v208 :: v.Number v252 :: v.Number v236 :: v.Number v220 :: v151 =>
    0
  | s, BlockOp (TagLenEq v286 v287), v.Block v206 v207 v208 :: v.Number v252 :: v.Number v236 :: v.Number v220 :: v151 =>
    0
  | s, BlockOp (LenEq v288), v.Block v206 v207 v208 :: v.Number v252 :: v.Number v236 :: v.Number v220 :: v151 =>
    0
  | s, BlockOp (TagEq v289), v.Block v206 v207 v208 :: v.Number v252 :: v.Number v236 :: v.Number v220 :: v151 =>
    0
  | s, BlockOp LengthBlock, v.Block v206 v207 v208 :: v.Number v252 :: v.Number v236 :: v.Number v220 :: v151 =>
    0
  | s, BlockOp (BoolTest v290), v.Block v206 v207 v208 :: v.Number v252 :: v.Number v236 :: v.Number v220 :: v151 =>
    0
  | s, BlockOp BoolNot, v.Block v206 v207 v208 :: v.Number v252 :: v.Number v236 :: v.Number v220 :: v151 =>
    0
  | s, BlockOp BoundsCheckBlock, v.Block v206 v207 v208 :: v.Number v252 :: v.Number v236 :: v.Number v220 :: v151 =>
    0
  | s, BlockOp (FromList v292), v.Block v206 v207 v208 :: v.Number v252 :: v.Number v236 :: v.Number v220 :: v151 =>
    0
  | s, BlockOp ListAppend, v.Block v206 v207 v208 :: v.Number v252 :: v.Number v236 :: v.Number v220 :: v151 =>
    0
  | s, BlockOp (Constant v293), v.Block v206 v207 v208 :: v.Number v252 :: v.Number v236 :: v.Number v220 :: v151 =>
    0
  | s, BlockOp closLang.Equal, v.Block v206 v207 v208 :: v.Number v252 :: v.Number v236 :: v.Number v220 :: v151 =>
    0
  | s, BlockOp PolyCompare, v.Block v206 v207 v208 :: v.Number v252 :: v.Number v236 :: v.Number v220 :: v151 =>
    0
  | s, BlockOp PtrEqual, v.Block v206 v207 v208 :: v.Number v252 :: v.Number v236 :: v.Number v220 :: v151 =>
    0
  | s, BlockOp (EqualConst v294), v.Block v206 v207 v208 :: v.Number v252 :: v.Number v236 :: v.Number v220 :: v151 =>
    0
  | s, BlockOp (Build v295), v.Block v206 v207 v208 :: v.Number v252 :: v.Number v236 :: v.Number v220 :: v151 =>
    0
  | s, GlobOp v273, v.Block v206 v207 v208 :: v.Number v252 :: v.Number v236 :: v.Number v220 :: v151 => 0
  | s, MemOp v274, v.Block v206 v207 v208 :: v.Number v252 :: v.Number v236 :: v.Number v220 :: v151 => 0
  | s, Install, v.Block v206 v207 v208 :: v.Number v252 :: v.Number v236 :: v.Number v220 :: v151 => 0
  | s, ThunkOp v275, v.Block v206 v207 v208 :: v.Number v252 :: v.Number v236 :: v.Number v220 :: v151 => 0
  | s, op, v.Block v206 v207 v208 :: v.Word64 v253 :: v.Number v236 :: v.Number v220 :: v151 => 0
  | s, op, v.Block v206 v207 v208 :: v.Block v254 v255 v256 :: v.Number v236 :: v.Number v220 :: v151 => 0
  | s, op, v.Block v206 v207 v208 :: v.CodePtr v257 :: v.Number v236 :: v.Number v220 :: v151 => 0
  | s, op, v.Block v206 v207 v208 :: v.RefPtr v258 v259 :: v.Number v236 :: v.Number v220 :: v151 => 0
  | s, op, v.Block v206 v207 v208 :: v14 :: v.Word64 v237 :: v.Number v220 :: v151 => 0
  | s, op, v.Block v206 v207 v208 :: v14 :: v.Block v238 v239 v240 :: v.Number v220 :: v151 => 0
  | s, op, v.Block v206 v207 v208 :: v14 :: v.CodePtr v241 :: v.Number v220 :: v151 => 0
  | s, op, v.Block v206 v207 v208 :: v14 :: v.RefPtr v242 v243 :: v.Number v220 :: v151 => 0
  | s, op, v.Block v206 v207 v208 :: v14 :: v18 :: v.Word64 v221 :: v151 => 0
  | s, op, v.Block v206 v207 v208 :: v14 :: v18 :: v.Block v222 v223 v224 :: v151 => 0
  | s, op, v.Block v206 v207 v208 :: v14 :: v18 :: v.CodePtr v225 :: v151 => 0
  | s, op, v.Block v206 v207 v208 :: v14 :: v18 :: v.RefPtr v226 v227 :: v151 => 0
  | s, op, v.CodePtr v209 :: v14 :: v18 :: v150 :: v151 => 0
  | s, op, v.RefPtr v210 v211 :: v14 :: v18 :: v150 :: v151 => 0

/- HOL4: (∀ts t ls. vb_size (Block ts t ls) = 1 + t + SUM (MAP vb_size ls) + LENGTH ls) ∧ (∀v. vb_size (Number v) = 1) ∧
  (∀v1. vb_size (Word64 v1) = 1) ∧ (∀v5. vb_size (CodePtr v5) = 1) ∧ ∀v7 v6. vb_size (RefPtr v6 v7) = 1 -/
def vb_size : v → Nat
  | v.Block ts t ls => 1 + t + SUM (MAP vb_size ls) + LENGTH ls
  | dataSem.v.Number v => 1
  | v.Word64 v1 => 1
  | v.CodePtr v5 => 1
  | v.RefPtr v6 v7 => 1

/- HOL4: (∀ts t ls. vs_depth (Block ts t ls) = vs_depth_list ls) ∧ (∀v2. vs_depth (Number v2) = 0) ∧
  (∀v3. vs_depth (Word64 v3) = 0) ∧ (∀v7. vs_depth (CodePtr v7) = 0) ∧ (∀v9 v8. vs_depth (RefPtr v8 v9) = 0) ∧
  vs_depth_list [] = 0 ∧ ∀xs x. vs_depth_list (x::xs) = MAX (1 + vs_depth x) (vs_depth_list xs) -/
mutual
def vs_depth : v → Nat
  | v.Block ts t ls => vs_depth_list ls
  | v.Number v2 => 0
  | v.Word64 v3 => 0
  | v.CodePtr v7 => 0
  | v.RefPtr v8 v9 => 0
def vs_depth_list : List v → Nat
  | [] => 0
  | x :: xs => MAX (1 + vs_depth x) (vs_depth_list xs)
end

/- HOL4: ∀n tsz.
    eq_code_stack_max n tsz =
    OPTION_MAP ($* n)
      (OPTION_MAP2 MAX (lookup Equal_location tsz)
         (OPTION_MAP2 MAX (lookup Equal1_location tsz)
            (OPTION_MAP2 MAX (lookup Compare_location tsz) (lookup Compare1_location tsz)))) -/
def eq_code_stack_max (n : Nat) (tsz : spt Nat) : Option Nat :=
  OPTION_MAP (HMul.hMul n)
    (OPTION_MAP2 MAX (lookup Equal_location tsz)
      (OPTION_MAP2 MAX (lookup Equal1_location tsz)
        (OPTION_MAP2 MAX (lookup Compare_location tsz) (lookup Compare1_location tsz))))

/- HOL4: stack_consumed sfs lims (IntOp (Smallnum op)) vs =
  (if allowed_op (IntOp (Smallnum op)) (LENGTH vs) then
     if op = SmallDiv ∨ op = SmallMod then lookup SmallnumDivMod_location sfs else SOME 0
   else NONE) ∧
  stack_consumed sfs lims (MemOp (CopyWord v0)) vs =
  OPTION_MAP2 MAX (lookup WordCopy_location sfs)
    (OPTION_MAP2 MAX (lookup WordCopyLoop_location sfs)
       (OPTION_MAP2 MAX (lookup WordCopyAdd_location sfs) (lookup WordCopySub_location sfs))) ∧
  stack_consumed sfs lims (MemOp (CopyByte new)) vs =
  OPTION_MAP2 MAX (lookup (if new then ByteCopyNew_location else ByteCopy_location) sfs)
    (OPTION_MAP2 MAX (lookup ByteCopyAlign_location sfs)
       (OPTION_MAP2 MAX (lookup ByteCopyLoop_location sfs)
          (OPTION_MAP2 MAX (lookup ByteCopyAdd_location sfs) (if new then SOME 0 else lookup ByteCopySub_location sfs)))) ∧
  stack_consumed sfs lims (MemOp (RefByte v3)) vs =
  OPTION_MAP2 MAX (lookup RefByte_location sfs) (lookup Replicate_location sfs) ∧
  stack_consumed sfs lims (MemOp RefArray) vs =
  OPTION_MAP2 MAX (lookup RefArray_location sfs) (lookup Replicate_location sfs) ∧
  stack_consumed sfs lims (MemOp (ScanByte neq)) vs = lookup (if neq then ScanNeq_location else ScanEq_location) sfs ∧
  stack_consumed sfs lims (MemOp XorByte) vs = lookup XorLoop_location sfs ∧
  stack_consumed sfs lims (MemOp (StringCmp b cmp)) vs = lookup StringCmpLoop_location sfs ∧
  stack_consumed sfs lims (BlockOp (ConsExtend v4)) vs = lookup MemCopy_location sfs ∧
  stack_consumed sfs lims (BlockOp (FromList v5)) vs =
  OPTION_MAP2 MAX (lookup FromList_location sfs) (lookup FromList1_location sfs) ∧
  stack_consumed sfs lims (BlockOp ListAppend) vs =
  OPTION_MAP2 MAX (lookup Append_location sfs)
    (OPTION_MAP2 MAX (lookup AppendLenLoop_location sfs) (lookup AppendMainLoop_location sfs)) ∧
  stack_consumed sfs lims (IntOp Div) [Number n1; Number n2] =
  (if
     small_num lims.arch_64_bit n1 ∧ 0 ≤ n1 ∧ small_num lims.arch_64_bit n2 ∧ 0 ≤ n2 ∧
     small_num lims.arch_64_bit (n1 / n2)
   then
     lookup SmallnumDivMod_location sfs
   else OPTION_MAP2 MAX (lookup Div_location sfs) (max_depth sfs AnyArith_call_tree)) ∧
  stack_consumed sfs lims (IntOp Mod) [Number n1; Number n2] =
  (if
     small_num lims.arch_64_bit n1 ∧ 0 ≤ n1 ∧ small_num lims.arch_64_bit n2 ∧ 0 ≤ n2 ∧
     small_num lims.arch_64_bit (n1 % n2)
   then
     lookup SmallnumDivMod_location sfs
   else OPTION_MAP2 MAX (lookup Mod_location sfs) (max_depth sfs AnyArith_call_tree)) ∧
  stack_consumed sfs lims (IntOp Mult) [Number n1; Number n2] =
  (if
     small_num lims.arch_64_bit n1 ∧ 0 ≤ n1 ∧ small_num lims.arch_64_bit n2 ∧ 0 ≤ n2 ∧
     small_num lims.arch_64_bit (n1 * n2)
   then
     SOME 0
   else OPTION_MAP2 MAX (lookup Mul_location sfs) (max_depth sfs AnyArith_call_tree)) ∧
  stack_consumed sfs lims (BlockOp Equal) [v1; v2] = eq_code_stack_max (MIN (vs_depth v1 + 1) (vs_depth v2 + 1)) sfs ∧
  stack_consumed sfs lims (BlockOp PolyCompare) [v1; v2] =
  eq_code_stack_max (MIN (vs_depth v1 + 1) (vs_depth v2 + 1)) sfs ∧
  stack_consumed sfs lims (IntOp Sub) [Number n1; Number n2] =
  (if small_num lims.arch_64_bit n1 ∧ small_num lims.arch_64_bit n2 ∧ small_num lims.arch_64_bit (n1 − n2) then SOME 0
   else OPTION_MAP2 MAX (lookup Sub_location sfs) (max_depth sfs AnyArith_call_tree)) ∧
  stack_consumed sfs lims (IntOp Add) [Number n1; Number n2] =
  (if small_num lims.arch_64_bit n1 ∧ small_num lims.arch_64_bit n2 ∧ small_num lims.arch_64_bit (n1 + n2) then SOME 0
   else OPTION_MAP2 MAX (lookup Add_location sfs) (max_depth sfs AnyArith_call_tree)) ∧
  stack_consumed sfs lims (IntOp LessEq) vs =
  OPTION_MAP2 MAX (lookup Compare_location sfs) (lookup Compare1_location sfs) ∧
  stack_consumed sfs lims (IntOp Less) vs = OPTION_MAP2 MAX (lookup Compare_location sfs) (lookup Compare1_location sfs) ∧
  stack_consumed sfs lims (Label v11) vs = (if allowed_op (Label v11) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (FFI v12) vs = (if allowed_op (FFI v12) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp (Const v27)) vs = (if allowed_op (IntOp (Const v27)) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Add) [] = (if allowed_op (IntOp Add) (LENGTH []) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Add) [Number v37] =
  (if allowed_op (IntOp Add) (LENGTH [Number v37]) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Add) (Number v37::Number v57::v73::v74) =
  (if allowed_op (IntOp Add) (LENGTH (Number v37::Number v57::v73::v74)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Add) (Number v37::Word64 v58::v54) =
  (if allowed_op (IntOp Add) (LENGTH (Number v37::Word64 v58::v54)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Add) (Number v37::Block v59 v60 v61::v54) =
  (if allowed_op (IntOp Add) (LENGTH (Number v37::Block v59 v60 v61::v54)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Add) (Number v37::CodePtr v62::v54) =
  (if allowed_op (IntOp Add) (LENGTH (Number v37::CodePtr v62::v54)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Add) (Number v37::RefPtr v63 v64::v54) =
  (if allowed_op (IntOp Add) (LENGTH (Number v37::RefPtr v63 v64::v54)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Add) (Word64 v38::v34) =
  (if allowed_op (IntOp Add) (LENGTH (Word64 v38::v34)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Add) (Block v39 v40 v41::v34) =
  (if allowed_op (IntOp Add) (LENGTH (Block v39 v40 v41::v34)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Add) (CodePtr v42::v34) =
  (if allowed_op (IntOp Add) (LENGTH (CodePtr v42::v34)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Add) (RefPtr v43 v44::v34) =
  (if allowed_op (IntOp Add) (LENGTH (RefPtr v43 v44::v34)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Sub) [] = (if allowed_op (IntOp Sub) (LENGTH []) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Sub) [Number v81] =
  (if allowed_op (IntOp Sub) (LENGTH [Number v81]) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Sub) (Number v81::Number v101::v117::v118) =
  (if allowed_op (IntOp Sub) (LENGTH (Number v81::Number v101::v117::v118)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Sub) (Number v81::Word64 v102::v98) =
  (if allowed_op (IntOp Sub) (LENGTH (Number v81::Word64 v102::v98)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Sub) (Number v81::Block v103 v104 v105::v98) =
  (if allowed_op (IntOp Sub) (LENGTH (Number v81::Block v103 v104 v105::v98)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Sub) (Number v81::CodePtr v106::v98) =
  (if allowed_op (IntOp Sub) (LENGTH (Number v81::CodePtr v106::v98)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Sub) (Number v81::RefPtr v107 v108::v98) =
  (if allowed_op (IntOp Sub) (LENGTH (Number v81::RefPtr v107 v108::v98)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Sub) (Word64 v82::v78) =
  (if allowed_op (IntOp Sub) (LENGTH (Word64 v82::v78)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Sub) (Block v83 v84 v85::v78) =
  (if allowed_op (IntOp Sub) (LENGTH (Block v83 v84 v85::v78)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Sub) (CodePtr v86::v78) =
  (if allowed_op (IntOp Sub) (LENGTH (CodePtr v86::v78)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Sub) (RefPtr v87 v88::v78) =
  (if allowed_op (IntOp Sub) (LENGTH (RefPtr v87 v88::v78)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Mult) [] = (if allowed_op (IntOp Mult) (LENGTH []) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Mult) [Number v125] =
  (if allowed_op (IntOp Mult) (LENGTH [Number v125]) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Mult) (Number v125::Number v145::v161::v162) =
  (if allowed_op (IntOp Mult) (LENGTH (Number v125::Number v145::v161::v162)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Mult) (Number v125::Word64 v146::v142) =
  (if allowed_op (IntOp Mult) (LENGTH (Number v125::Word64 v146::v142)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Mult) (Number v125::Block v147 v148 v149::v142) =
  (if allowed_op (IntOp Mult) (LENGTH (Number v125::Block v147 v148 v149::v142)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Mult) (Number v125::CodePtr v150::v142) =
  (if allowed_op (IntOp Mult) (LENGTH (Number v125::CodePtr v150::v142)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Mult) (Number v125::RefPtr v151 v152::v142) =
  (if allowed_op (IntOp Mult) (LENGTH (Number v125::RefPtr v151 v152::v142)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Mult) (Word64 v126::v122) =
  (if allowed_op (IntOp Mult) (LENGTH (Word64 v126::v122)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Mult) (Block v127 v128 v129::v122) =
  (if allowed_op (IntOp Mult) (LENGTH (Block v127 v128 v129::v122)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Mult) (CodePtr v130::v122) =
  (if allowed_op (IntOp Mult) (LENGTH (CodePtr v130::v122)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Mult) (RefPtr v131 v132::v122) =
  (if allowed_op (IntOp Mult) (LENGTH (RefPtr v131 v132::v122)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Div) [] = (if allowed_op (IntOp Div) (LENGTH []) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Div) [Number v169] =
  (if allowed_op (IntOp Div) (LENGTH [Number v169]) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Div) (Number v169::Number v189::v205::v206) =
  (if allowed_op (IntOp Div) (LENGTH (Number v169::Number v189::v205::v206)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Div) (Number v169::Word64 v190::v186) =
  (if allowed_op (IntOp Div) (LENGTH (Number v169::Word64 v190::v186)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Div) (Number v169::Block v191 v192 v193::v186) =
  (if allowed_op (IntOp Div) (LENGTH (Number v169::Block v191 v192 v193::v186)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Div) (Number v169::CodePtr v194::v186) =
  (if allowed_op (IntOp Div) (LENGTH (Number v169::CodePtr v194::v186)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Div) (Number v169::RefPtr v195 v196::v186) =
  (if allowed_op (IntOp Div) (LENGTH (Number v169::RefPtr v195 v196::v186)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Div) (Word64 v170::v166) =
  (if allowed_op (IntOp Div) (LENGTH (Word64 v170::v166)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Div) (Block v171 v172 v173::v166) =
  (if allowed_op (IntOp Div) (LENGTH (Block v171 v172 v173::v166)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Div) (CodePtr v174::v166) =
  (if allowed_op (IntOp Div) (LENGTH (CodePtr v174::v166)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Div) (RefPtr v175 v176::v166) =
  (if allowed_op (IntOp Div) (LENGTH (RefPtr v175 v176::v166)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Mod) [] = (if allowed_op (IntOp Mod) (LENGTH []) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Mod) [Number v213] =
  (if allowed_op (IntOp Mod) (LENGTH [Number v213]) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Mod) (Number v213::Number v233::v249::v250) =
  (if allowed_op (IntOp Mod) (LENGTH (Number v213::Number v233::v249::v250)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Mod) (Number v213::Word64 v234::v230) =
  (if allowed_op (IntOp Mod) (LENGTH (Number v213::Word64 v234::v230)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Mod) (Number v213::Block v235 v236 v237::v230) =
  (if allowed_op (IntOp Mod) (LENGTH (Number v213::Block v235 v236 v237::v230)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Mod) (Number v213::CodePtr v238::v230) =
  (if allowed_op (IntOp Mod) (LENGTH (Number v213::CodePtr v238::v230)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Mod) (Number v213::RefPtr v239 v240::v230) =
  (if allowed_op (IntOp Mod) (LENGTH (Number v213::RefPtr v239 v240::v230)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Mod) (Word64 v214::v210) =
  (if allowed_op (IntOp Mod) (LENGTH (Word64 v214::v210)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Mod) (Block v215 v216 v217::v210) =
  (if allowed_op (IntOp Mod) (LENGTH (Block v215 v216 v217::v210)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Mod) (CodePtr v218::v210) =
  (if allowed_op (IntOp Mod) (LENGTH (CodePtr v218::v210)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Mod) (RefPtr v219 v220::v210) =
  (if allowed_op (IntOp Mod) (LENGTH (RefPtr v219 v220::v210)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp Greater) vs = (if allowed_op (IntOp Greater) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp GreaterEq) vs = (if allowed_op (IntOp GreaterEq) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (IntOp (IsSmallnum v28)) vs =
  (if allowed_op (IntOp (IsSmallnum v28)) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (WordOp v14) vs = (if allowed_op (WordOp v14) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (BlockOp (Cons v253)) vs =
  (if allowed_op (BlockOp (Cons v253)) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (BlockOp (ElemAt v254)) vs =
  (if allowed_op (BlockOp (ElemAt v254)) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (BlockOp (TagLenEq v255 v256)) vs =
  (if allowed_op (BlockOp (TagLenEq v255 v256)) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (BlockOp (LenEq v257)) vs =
  (if allowed_op (BlockOp (LenEq v257)) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (BlockOp (TagEq v258)) vs =
  (if allowed_op (BlockOp (TagEq v258)) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (BlockOp LengthBlock) vs =
  (if allowed_op (BlockOp LengthBlock) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (BlockOp (BoolTest v259)) vs =
  (if allowed_op (BlockOp (BoolTest v259)) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (BlockOp BoolNot) vs = (if allowed_op (BlockOp BoolNot) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (BlockOp BoundsCheckBlock) vs =
  (if allowed_op (BlockOp BoundsCheckBlock) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (BlockOp (Constant v262)) vs =
  (if allowed_op (BlockOp (Constant v262)) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (BlockOp Equal) [] = (if allowed_op (BlockOp Equal) (LENGTH []) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (BlockOp Equal) [v277] = (if allowed_op (BlockOp Equal) (LENGTH [v277]) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (BlockOp Equal) (v277::v281::v285::v286) =
  (if allowed_op (BlockOp Equal) (LENGTH (v277::v281::v285::v286)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (BlockOp PolyCompare) [] =
  (if allowed_op (BlockOp PolyCompare) (LENGTH []) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (BlockOp PolyCompare) [v289] =
  (if allowed_op (BlockOp PolyCompare) (LENGTH [v289]) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (BlockOp PolyCompare) (v289::v293::v297::v298) =
  (if allowed_op (BlockOp PolyCompare) (LENGTH (v289::v293::v297::v298)) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (BlockOp PtrEqual) vs = (if allowed_op (BlockOp PtrEqual) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (BlockOp (EqualConst v263)) vs =
  (if allowed_op (BlockOp (EqualConst v263)) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (BlockOp (Build v264)) vs =
  (if allowed_op (BlockOp (Build v264)) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (GlobOp v16) vs = (if allowed_op (GlobOp v16) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (MemOp Ref) vs = (if allowed_op (MemOp Ref) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (MemOp Update) vs = (if allowed_op (MemOp Update) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (MemOp El) vs = (if allowed_op (MemOp El) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (MemOp Length) vs = (if allowed_op (MemOp Length) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (MemOp LengthByte) vs = (if allowed_op (MemOp LengthByte) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (MemOp DerefByte) vs = (if allowed_op (MemOp DerefByte) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (MemOp UpdateByte) vs = (if allowed_op (MemOp UpdateByte) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (MemOp DerefBit) vs = (if allowed_op (MemOp DerefBit) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (MemOp UpdateBit) vs = (if allowed_op (MemOp UpdateBit) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (MemOp ConcatByteVec) vs =
  (if allowed_op (MemOp ConcatByteVec) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (MemOp FromListByte) vs =
  (if allowed_op (MemOp FromListByte) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (MemOp ToListByte) vs = (if allowed_op (MemOp ToListByte) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (MemOp LengthByteVec) vs =
  (if allowed_op (MemOp LengthByteVec) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (MemOp DerefByteVec) vs =
  (if allowed_op (MemOp DerefByteVec) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (MemOp BoundsCheckArray) vs =
  (if allowed_op (MemOp BoundsCheckArray) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (MemOp BoundsCheckBit) vs =
  (if allowed_op (MemOp BoundsCheckBit) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (MemOp (BoundsCheckByte v307)) vs =
  (if allowed_op (MemOp (BoundsCheckByte v307)) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (MemOp (MutCons v308 v309)) vs =
  (if allowed_op (MemOp (MutCons v308 v309)) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (MemOp UpdateCons) vs = (if allowed_op (MemOp UpdateCons) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (MemOp FinaliseCons) vs =
  (if allowed_op (MemOp FinaliseCons) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (MemOp ConfigGC) vs = (if allowed_op (MemOp ConfigGC) (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims Install vs = (if allowed_op Install (LENGTH vs) then SOME 0 else NONE) ∧
  stack_consumed sfs lims (ThunkOp v18) vs = if allowed_op (ThunkOp v18) (LENGTH vs) then SOME 0 else NONE -/
def stack_consumed : spt Nat → limits → closLang.op → List v → Option Nat
  | sfs, lims, IntOp (Smallnum op), vs =>
    if allowed_op (IntOp (Smallnum op)) (LENGTH vs) then
      if op = SmallDiv ∨ op = SmallMod then lookup SmallnumDivMod_location sfs else some 0
    else none
  | sfs, lims, MemOp (CopyWord v0), vs =>
    OPTION_MAP2 MAX (lookup WordCopy_location sfs)
      (OPTION_MAP2 MAX (lookup WordCopyLoop_location sfs)
        (OPTION_MAP2 MAX (lookup WordCopyAdd_location sfs) (lookup WordCopySub_location sfs)))
  | sfs, lims, MemOp (CopyByte new), vs =>
    OPTION_MAP2 MAX (lookup (if new then ByteCopyNew_location else ByteCopy_location) sfs)
      (OPTION_MAP2 MAX (lookup ByteCopyAlign_location sfs)
        (OPTION_MAP2 MAX (lookup ByteCopyLoop_location sfs)
          (OPTION_MAP2 MAX (lookup ByteCopyAdd_location sfs) (if new then some 0 else lookup ByteCopySub_location sfs))))
  | sfs, lims, MemOp (RefByte v3), vs =>
    OPTION_MAP2 MAX (lookup RefByte_location sfs) (lookup Replicate_location sfs)
  | sfs, lims, MemOp RefArray, vs =>
    OPTION_MAP2 MAX (lookup RefArray_location sfs) (lookup Replicate_location sfs)
  | sfs, lims, MemOp (ScanByte neq), vs => lookup (if neq then ScanNeq_location else ScanEq_location) sfs
  | sfs, lims, MemOp XorByte, vs => lookup XorLoop_location sfs
  | sfs, lims, MemOp (StringCmp b cmp), vs => lookup StringCmpLoop_location sfs
  | sfs, lims, BlockOp (ConsExtend v4), vs => lookup MemCopy_location sfs
  | sfs, lims, BlockOp (FromList v5), vs =>
    OPTION_MAP2 MAX (lookup FromList_location sfs) (lookup FromList1_location sfs)
  | sfs, lims, BlockOp ListAppend, vs =>
    OPTION_MAP2 MAX (lookup Append_location sfs)
      (OPTION_MAP2 MAX (lookup AppendLenLoop_location sfs) (lookup AppendMainLoop_location sfs))
  | sfs, lims, IntOp int_op.Div, [v.Number n1, v.Number n2] =>
    if
        small_num (limits.arch_64_bit lims) n1 ∧
          int_of_num 0 ≤ n1 ∧
            small_num (limits.arch_64_bit lims) n2 ∧
              int_of_num 0 ≤ n2 ∧ small_num (limits.arch_64_bit lims) (int_div n1 n2) then
      lookup SmallnumDivMod_location sfs
    else OPTION_MAP2 MAX (lookup Div_location sfs) (max_depth sfs AnyArith_call_tree)
  | sfs, lims, IntOp int_op.Mod, [v.Number n1, v.Number n2] =>
    if
        small_num (limits.arch_64_bit lims) n1 ∧
          int_of_num 0 ≤ n1 ∧
            small_num (limits.arch_64_bit lims) n2 ∧
              int_of_num 0 ≤ n2 ∧ small_num (limits.arch_64_bit lims) (int_mod n1 n2) then
      lookup SmallnumDivMod_location sfs
    else OPTION_MAP2 MAX (lookup Mod_location sfs) (max_depth sfs AnyArith_call_tree)
  | sfs, lims, IntOp Mult, [v.Number n1, v.Number n2] =>
    if
        small_num (limits.arch_64_bit lims) n1 ∧
          int_of_num 0 ≤ n1 ∧
            small_num (limits.arch_64_bit lims) n2 ∧
              int_of_num 0 ≤ n2 ∧ small_num (limits.arch_64_bit lims) (n1 * n2) then
      some 0
    else OPTION_MAP2 MAX (lookup Mul_location sfs) (max_depth sfs AnyArith_call_tree)
  | sfs, lims, BlockOp closLang.Equal, [v1, v2] =>
    eq_code_stack_max (MIN (vs_depth v1 + (1 : Nat)) (vs_depth v2 + (1 : Nat))) sfs
  | sfs, lims, BlockOp PolyCompare, [v1, v2] =>
    eq_code_stack_max (MIN (vs_depth v1 + (1 : Nat)) (vs_depth v2 + (1 : Nat))) sfs
  | sfs, lims, IntOp int_op.Sub, [v.Number n1, v.Number n2] =>
    if
        small_num (limits.arch_64_bit lims) n1 ∧
          small_num (limits.arch_64_bit lims) n2 ∧ small_num (limits.arch_64_bit lims) (n1 - n2) then
      some 0
    else OPTION_MAP2 MAX (lookup Sub_location sfs) (max_depth sfs AnyArith_call_tree)
  | sfs, lims, IntOp int_op.Add, [v.Number n1, v.Number n2] =>
    if
        small_num (limits.arch_64_bit lims) n1 ∧
          small_num (limits.arch_64_bit lims) n2 ∧ small_num (limits.arch_64_bit lims) (n1 + n2) then
      some 0
    else OPTION_MAP2 MAX (lookup Add_location sfs) (max_depth sfs AnyArith_call_tree)
  | sfs, lims, IntOp LessEq, vs =>
    OPTION_MAP2 MAX (lookup Compare_location sfs) (lookup Compare1_location sfs)
  | sfs, lims, IntOp closLang.Less, vs =>
    OPTION_MAP2 MAX (lookup Compare_location sfs) (lookup Compare1_location sfs)
  | sfs, lims, Label v11, vs => if allowed_op (Label v11) (LENGTH vs) then some 0 else none
  | sfs, lims, FFI v12, vs => if allowed_op (FFI v12) (LENGTH vs) then some 0 else none
  | sfs, lims, IntOp (Const v27), vs => if allowed_op (IntOp (Const v27)) (LENGTH vs) then some 0 else none
  | sfs, lims, IntOp int_op.Add, [] =>
    if allowed_op (IntOp int_op.Add) (LENGTH ([] : List v)) then some 0 else none
  | sfs, lims, IntOp int_op.Add, [v.Number v37] =>
    if allowed_op (IntOp int_op.Add) (LENGTH [v.Number v37]) then some 0 else none
  | sfs, lims, IntOp int_op.Add, v.Number v37 :: v.Number v57 :: v73 :: v74 =>
    if allowed_op (IntOp int_op.Add) (LENGTH (v.Number v37 :: v.Number v57 :: v73 :: v74)) then some 0 else none
  | sfs, lims, IntOp int_op.Add, v.Number v37 :: v.Word64 v58 :: v54 =>
    if allowed_op (IntOp int_op.Add) (LENGTH (v.Number v37 :: v.Word64 v58 :: v54)) then some 0 else none
  | sfs, lims, IntOp int_op.Add, v.Number v37 :: v.Block v59 v60 v61 :: v54 =>
    if allowed_op (IntOp int_op.Add) (LENGTH (v.Number v37 :: v.Block v59 v60 v61 :: v54)) then some 0 else none
  | sfs, lims, IntOp int_op.Add, v.Number v37 :: v.CodePtr v62 :: v54 =>
    if allowed_op (IntOp int_op.Add) (LENGTH (v.Number v37 :: v.CodePtr v62 :: v54)) then some 0 else none
  | sfs, lims, IntOp int_op.Add, v.Number v37 :: v.RefPtr v63 v64 :: v54 =>
    if allowed_op (IntOp int_op.Add) (LENGTH (v.Number v37 :: v.RefPtr v63 v64 :: v54)) then some 0 else none
  | sfs, lims, IntOp int_op.Add, v.Word64 v38 :: v34 =>
    if allowed_op (IntOp int_op.Add) (LENGTH (v.Word64 v38 :: v34)) then some 0 else none
  | sfs, lims, IntOp int_op.Add, v.Block v39 v40 v41 :: v34 =>
    if allowed_op (IntOp int_op.Add) (LENGTH (v.Block v39 v40 v41 :: v34)) then some 0 else none
  | sfs, lims, IntOp int_op.Add, v.CodePtr v42 :: v34 =>
    if allowed_op (IntOp int_op.Add) (LENGTH (v.CodePtr v42 :: v34)) then some 0 else none
  | sfs, lims, IntOp int_op.Add, v.RefPtr v43 v44 :: v34 =>
    if allowed_op (IntOp int_op.Add) (LENGTH (v.RefPtr v43 v44 :: v34)) then some 0 else none
  | sfs, lims, IntOp int_op.Sub, [] =>
    if allowed_op (IntOp int_op.Sub) (LENGTH ([] : List v)) then some 0 else none
  | sfs, lims, IntOp int_op.Sub, [v.Number v81] =>
    if allowed_op (IntOp int_op.Sub) (LENGTH [v.Number v81]) then some 0 else none
  | sfs, lims, IntOp int_op.Sub, v.Number v81 :: v.Number v101 :: v117 :: v118 =>
    if allowed_op (IntOp int_op.Sub) (LENGTH (v.Number v81 :: v.Number v101 :: v117 :: v118)) then some 0 else none
  | sfs, lims, IntOp int_op.Sub, v.Number v81 :: v.Word64 v102 :: v98 =>
    if allowed_op (IntOp int_op.Sub) (LENGTH (v.Number v81 :: v.Word64 v102 :: v98)) then some 0 else none
  | sfs, lims, IntOp int_op.Sub, v.Number v81 :: v.Block v103 v104 v105 :: v98 =>
    if allowed_op (IntOp int_op.Sub) (LENGTH (v.Number v81 :: v.Block v103 v104 v105 :: v98)) then some 0 else none
  | sfs, lims, IntOp int_op.Sub, v.Number v81 :: v.CodePtr v106 :: v98 =>
    if allowed_op (IntOp int_op.Sub) (LENGTH (v.Number v81 :: v.CodePtr v106 :: v98)) then some 0 else none
  | sfs, lims, IntOp int_op.Sub, v.Number v81 :: v.RefPtr v107 v108 :: v98 =>
    if allowed_op (IntOp int_op.Sub) (LENGTH (v.Number v81 :: v.RefPtr v107 v108 :: v98)) then some 0 else none
  | sfs, lims, IntOp int_op.Sub, v.Word64 v82 :: v78 =>
    if allowed_op (IntOp int_op.Sub) (LENGTH (v.Word64 v82 :: v78)) then some 0 else none
  | sfs, lims, IntOp int_op.Sub, v.Block v83 v84 v85 :: v78 =>
    if allowed_op (IntOp int_op.Sub) (LENGTH (v.Block v83 v84 v85 :: v78)) then some 0 else none
  | sfs, lims, IntOp int_op.Sub, v.CodePtr v86 :: v78 =>
    if allowed_op (IntOp int_op.Sub) (LENGTH (v.CodePtr v86 :: v78)) then some 0 else none
  | sfs, lims, IntOp int_op.Sub, v.RefPtr v87 v88 :: v78 =>
    if allowed_op (IntOp int_op.Sub) (LENGTH (v.RefPtr v87 v88 :: v78)) then some 0 else none
  | sfs, lims, IntOp Mult, [] => if allowed_op (IntOp Mult) (LENGTH ([] : List v)) then some 0 else none
  | sfs, lims, IntOp Mult, [v.Number v125] =>
    if allowed_op (IntOp Mult) (LENGTH [v.Number v125]) then some 0 else none
  | sfs, lims, IntOp Mult, v.Number v125 :: v.Number v145 :: v161 :: v162 =>
    if allowed_op (IntOp Mult) (LENGTH (v.Number v125 :: v.Number v145 :: v161 :: v162)) then some 0 else none
  | sfs, lims, IntOp Mult, v.Number v125 :: v.Word64 v146 :: v142 =>
    if allowed_op (IntOp Mult) (LENGTH (v.Number v125 :: v.Word64 v146 :: v142)) then some 0 else none
  | sfs, lims, IntOp Mult, v.Number v125 :: v.Block v147 v148 v149 :: v142 =>
    if allowed_op (IntOp Mult) (LENGTH (v.Number v125 :: v.Block v147 v148 v149 :: v142)) then some 0 else none
  | sfs, lims, IntOp Mult, v.Number v125 :: v.CodePtr v150 :: v142 =>
    if allowed_op (IntOp Mult) (LENGTH (v.Number v125 :: v.CodePtr v150 :: v142)) then some 0 else none
  | sfs, lims, IntOp Mult, v.Number v125 :: v.RefPtr v151 v152 :: v142 =>
    if allowed_op (IntOp Mult) (LENGTH (v.Number v125 :: v.RefPtr v151 v152 :: v142)) then some 0 else none
  | sfs, lims, IntOp Mult, v.Word64 v126 :: v122 =>
    if allowed_op (IntOp Mult) (LENGTH (v.Word64 v126 :: v122)) then some 0 else none
  | sfs, lims, IntOp Mult, v.Block v127 v128 v129 :: v122 =>
    if allowed_op (IntOp Mult) (LENGTH (v.Block v127 v128 v129 :: v122)) then some 0 else none
  | sfs, lims, IntOp Mult, v.CodePtr v130 :: v122 =>
    if allowed_op (IntOp Mult) (LENGTH (v.CodePtr v130 :: v122)) then some 0 else none
  | sfs, lims, IntOp Mult, v.RefPtr v131 v132 :: v122 =>
    if allowed_op (IntOp Mult) (LENGTH (v.RefPtr v131 v132 :: v122)) then some 0 else none
  | sfs, lims, IntOp int_op.Div, [] =>
    if allowed_op (IntOp int_op.Div) (LENGTH ([] : List v)) then some 0 else none
  | sfs, lims, IntOp int_op.Div, [v.Number v169] =>
    if allowed_op (IntOp int_op.Div) (LENGTH [v.Number v169]) then some 0 else none
  | sfs, lims, IntOp int_op.Div, v.Number v169 :: v.Number v189 :: v205 :: v206 =>
    if allowed_op (IntOp int_op.Div) (LENGTH (v.Number v169 :: v.Number v189 :: v205 :: v206)) then some 0 else none
  | sfs, lims, IntOp int_op.Div, v.Number v169 :: v.Word64 v190 :: v186 =>
    if allowed_op (IntOp int_op.Div) (LENGTH (v.Number v169 :: v.Word64 v190 :: v186)) then some 0 else none
  | sfs, lims, IntOp int_op.Div, v.Number v169 :: v.Block v191 v192 v193 :: v186 =>
    if allowed_op (IntOp int_op.Div) (LENGTH (v.Number v169 :: v.Block v191 v192 v193 :: v186)) then some 0 else none
  | sfs, lims, IntOp int_op.Div, v.Number v169 :: v.CodePtr v194 :: v186 =>
    if allowed_op (IntOp int_op.Div) (LENGTH (v.Number v169 :: v.CodePtr v194 :: v186)) then some 0 else none
  | sfs, lims, IntOp int_op.Div, v.Number v169 :: v.RefPtr v195 v196 :: v186 =>
    if allowed_op (IntOp int_op.Div) (LENGTH (v.Number v169 :: v.RefPtr v195 v196 :: v186)) then some 0 else none
  | sfs, lims, IntOp int_op.Div, v.Word64 v170 :: v166 =>
    if allowed_op (IntOp int_op.Div) (LENGTH (v.Word64 v170 :: v166)) then some 0 else none
  | sfs, lims, IntOp int_op.Div, v.Block v171 v172 v173 :: v166 =>
    if allowed_op (IntOp int_op.Div) (LENGTH (v.Block v171 v172 v173 :: v166)) then some 0 else none
  | sfs, lims, IntOp int_op.Div, v.CodePtr v174 :: v166 =>
    if allowed_op (IntOp int_op.Div) (LENGTH (v.CodePtr v174 :: v166)) then some 0 else none
  | sfs, lims, IntOp int_op.Div, v.RefPtr v175 v176 :: v166 =>
    if allowed_op (IntOp int_op.Div) (LENGTH (v.RefPtr v175 v176 :: v166)) then some 0 else none
  | sfs, lims, IntOp int_op.Mod, [] =>
    if allowed_op (IntOp int_op.Mod) (LENGTH ([] : List v)) then some 0 else none
  | sfs, lims, IntOp int_op.Mod, [v.Number v213] =>
    if allowed_op (IntOp int_op.Mod) (LENGTH [v.Number v213]) then some 0 else none
  | sfs, lims, IntOp int_op.Mod, v.Number v213 :: v.Number v233 :: v249 :: v250 =>
    if allowed_op (IntOp int_op.Mod) (LENGTH (v.Number v213 :: v.Number v233 :: v249 :: v250)) then some 0 else none
  | sfs, lims, IntOp int_op.Mod, v.Number v213 :: v.Word64 v234 :: v230 =>
    if allowed_op (IntOp int_op.Mod) (LENGTH (v.Number v213 :: v.Word64 v234 :: v230)) then some 0 else none
  | sfs, lims, IntOp int_op.Mod, v.Number v213 :: v.Block v235 v236 v237 :: v230 =>
    if allowed_op (IntOp int_op.Mod) (LENGTH (v.Number v213 :: v.Block v235 v236 v237 :: v230)) then some 0 else none
  | sfs, lims, IntOp int_op.Mod, v.Number v213 :: v.CodePtr v238 :: v230 =>
    if allowed_op (IntOp int_op.Mod) (LENGTH (v.Number v213 :: v.CodePtr v238 :: v230)) then some 0 else none
  | sfs, lims, IntOp int_op.Mod, v.Number v213 :: v.RefPtr v239 v240 :: v230 =>
    if allowed_op (IntOp int_op.Mod) (LENGTH (v.Number v213 :: v.RefPtr v239 v240 :: v230)) then some 0 else none
  | sfs, lims, IntOp int_op.Mod, v.Word64 v214 :: v210 =>
    if allowed_op (IntOp int_op.Mod) (LENGTH (v.Word64 v214 :: v210)) then some 0 else none
  | sfs, lims, IntOp int_op.Mod, v.Block v215 v216 v217 :: v210 =>
    if allowed_op (IntOp int_op.Mod) (LENGTH (v.Block v215 v216 v217 :: v210)) then some 0 else none
  | sfs, lims, IntOp int_op.Mod, v.CodePtr v218 :: v210 =>
    if allowed_op (IntOp int_op.Mod) (LENGTH (v.CodePtr v218 :: v210)) then some 0 else none
  | sfs, lims, IntOp int_op.Mod, v.RefPtr v219 v220 :: v210 =>
    if allowed_op (IntOp int_op.Mod) (LENGTH (v.RefPtr v219 v220 :: v210)) then some 0 else none
  | sfs, lims, IntOp closLang.Greater, vs =>
    if allowed_op (IntOp closLang.Greater) (LENGTH vs) then some 0 else none
  | sfs, lims, IntOp GreaterEq, vs => if allowed_op (IntOp GreaterEq) (LENGTH vs) then some 0 else none
  | sfs, lims, IntOp (IsSmallnum v28), vs =>
    if allowed_op (IntOp (IsSmallnum v28)) (LENGTH vs) then some 0 else none
  | sfs, lims, WordOp v14, vs => if allowed_op (WordOp v14) (LENGTH vs) then some 0 else none
  | sfs, lims, BlockOp (Cons v253), vs =>
    if allowed_op (BlockOp (Cons v253)) (LENGTH vs) then some 0 else none
  | sfs, lims, BlockOp (ElemAt v254), vs =>
    if allowed_op (BlockOp (ElemAt v254)) (LENGTH vs) then some 0 else none
  | sfs, lims, BlockOp (TagLenEq v255 v256), vs =>
    if allowed_op (BlockOp (TagLenEq v255 v256)) (LENGTH vs) then some 0 else none
  | sfs, lims, BlockOp (LenEq v257), vs =>
    if allowed_op (BlockOp (LenEq v257)) (LENGTH vs) then some 0 else none
  | sfs, lims, BlockOp (TagEq v258), vs =>
    if allowed_op (BlockOp (TagEq v258)) (LENGTH vs) then some 0 else none
  | sfs, lims, BlockOp LengthBlock, vs =>
    if allowed_op (BlockOp LengthBlock) (LENGTH vs) then some 0 else none
  | sfs, lims, BlockOp (BoolTest v259), vs =>
    if allowed_op (BlockOp (BoolTest v259)) (LENGTH vs) then some 0 else none
  | sfs, lims, BlockOp BoolNot, vs => if allowed_op (BlockOp BoolNot) (LENGTH vs) then some 0 else none
  | sfs, lims, BlockOp BoundsCheckBlock, vs =>
    if allowed_op (BlockOp BoundsCheckBlock) (LENGTH vs) then some 0 else none
  | sfs, lims, BlockOp (Constant v262), vs =>
    if allowed_op (BlockOp (Constant v262)) (LENGTH vs) then some 0 else none
  | sfs, lims, BlockOp closLang.Equal, [] =>
    if allowed_op (BlockOp closLang.Equal) (LENGTH ([] : List v)) then some 0 else none
  | sfs, lims, BlockOp closLang.Equal, [v277] =>
    if allowed_op (BlockOp closLang.Equal) (LENGTH [v277]) then some 0 else none
  | sfs, lims, BlockOp closLang.Equal, v277 :: v281 :: v285 :: v286 =>
    if allowed_op (BlockOp closLang.Equal) (LENGTH (v277 :: v281 :: v285 :: v286)) then some 0 else none
  | sfs, lims, BlockOp PolyCompare, [] =>
    if allowed_op (BlockOp PolyCompare) (LENGTH ([] : List v)) then some 0 else none
  | sfs, lims, BlockOp PolyCompare, [v289] =>
    if allowed_op (BlockOp PolyCompare) (LENGTH [v289]) then some 0 else none
  | sfs, lims, BlockOp PolyCompare, v289 :: v293 :: v297 :: v298 =>
    if allowed_op (BlockOp PolyCompare) (LENGTH (v289 :: v293 :: v297 :: v298)) then some 0 else none
  | sfs, lims, BlockOp PtrEqual, vs => if allowed_op (BlockOp PtrEqual) (LENGTH vs) then some 0 else none
  | sfs, lims, BlockOp (EqualConst v263), vs =>
    if allowed_op (BlockOp (EqualConst v263)) (LENGTH vs) then some 0 else none
  | sfs, lims, BlockOp (Build v264), vs =>
    if allowed_op (BlockOp (Build v264)) (LENGTH vs) then some 0 else none
  | sfs, lims, GlobOp v16, vs => if allowed_op (GlobOp v16) (LENGTH vs) then some 0 else none
  | sfs, lims, MemOp Ref, vs => if allowed_op (MemOp Ref) (LENGTH vs) then some 0 else none
  | sfs, lims, MemOp Update, vs => if allowed_op (MemOp Update) (LENGTH vs) then some 0 else none
  | sfs, lims, MemOp El, vs => if allowed_op (MemOp El) (LENGTH vs) then some 0 else none
  | sfs, lims, MemOp Length, vs => if allowed_op (MemOp Length) (LENGTH vs) then some 0 else none
  | sfs, lims, MemOp LengthByte, vs => if allowed_op (MemOp LengthByte) (LENGTH vs) then some 0 else none
  | sfs, lims, MemOp DerefByte, vs => if allowed_op (MemOp DerefByte) (LENGTH vs) then some 0 else none
  | sfs, lims, MemOp UpdateByte, vs => if allowed_op (MemOp UpdateByte) (LENGTH vs) then some 0 else none
  | sfs, lims, MemOp DerefBit, vs => if allowed_op (MemOp DerefBit) (LENGTH vs) then some 0 else none
  | sfs, lims, MemOp UpdateBit, vs => if allowed_op (MemOp UpdateBit) (LENGTH vs) then some 0 else none
  | sfs, lims, MemOp ConcatByteVec, vs =>
    if allowed_op (MemOp ConcatByteVec) (LENGTH vs) then some 0 else none
  | sfs, lims, MemOp FromListByte, vs =>
    if allowed_op (MemOp FromListByte) (LENGTH vs) then some 0 else none
  | sfs, lims, MemOp ToListByte, vs => if allowed_op (MemOp ToListByte) (LENGTH vs) then some 0 else none
  | sfs, lims, MemOp LengthByteVec, vs =>
    if allowed_op (MemOp LengthByteVec) (LENGTH vs) then some 0 else none
  | sfs, lims, MemOp DerefByteVec, vs =>
    if allowed_op (MemOp DerefByteVec) (LENGTH vs) then some 0 else none
  | sfs, lims, MemOp BoundsCheckArray, vs =>
    if allowed_op (MemOp BoundsCheckArray) (LENGTH vs) then some 0 else none
  | sfs, lims, MemOp BoundsCheckBit, vs =>
    if allowed_op (MemOp BoundsCheckBit) (LENGTH vs) then some 0 else none
  | sfs, lims, MemOp (BoundsCheckByte v307), vs =>
    if allowed_op (MemOp (BoundsCheckByte v307)) (LENGTH vs) then some 0 else none
  | sfs, lims, MemOp (MutCons v308 v309), vs =>
    if allowed_op (MemOp (MutCons v308 v309)) (LENGTH vs) then some 0 else none
  | sfs, lims, MemOp UpdateCons, vs => if allowed_op (MemOp UpdateCons) (LENGTH vs) then some 0 else none
  | sfs, lims, MemOp FinaliseCons, vs =>
    if allowed_op (MemOp FinaliseCons) (LENGTH vs) then some 0 else none
  | sfs, lims, MemOp ConfigGC, vs => if allowed_op (MemOp ConfigGC) (LENGTH vs) then some 0 else none
  | sfs, lims, Install, vs => if allowed_op Install (LENGTH vs) then some 0 else none
  | sfs, lims, ThunkOp v18, vs => if allowed_op (ThunkOp v18) (LENGTH vs) then some 0 else none

/- HOL4: ∀op vs s.
    do_space op vs s =
    if op_space_reset op then
      SOME (s with <|space := 0; safe_for_space := do_space_safe op vs s; peak_heap_length := do_space_peak op vs s|>)
    else if op_space_req op (LENGTH vs) = 0 then SOME s
    else consume_space (op_space_req op (LENGTH vs)) s -/
def do_space {γ ffi : Type} (op : closLang.op) (vs : List v) (s : state γ ffi) : Option (state γ ffi) :=
  if op_space_reset op then
    some
      { s with
        space := 0,
        safe_for_space :=
          if op_space_reset op then
            state.safe_for_space s ∧
              no_thunks_in_refs (state.refs s) ∧
                size_of_heap_args vs s + space_consumed s op vs ≤ limits.heap_limit (state.limits s)
          else state.safe_for_space s,
        peak_heap_length :=
          if op_space_reset op then MAX (state.peak_heap_length s) (size_of_heap_args vs s + space_consumed s op vs)
          else state.peak_heap_length s }
  else if op_space_req op (LENGTH vs) = 0 then some s else consume_space (op_space_req op (LENGTH vs)) s

/- HOL4: (∀n v0. size_of_stack_frame (Env n v0) = n) ∧ ∀n v1 v2. size_of_stack_frame (Exc n v1 v2) = OPTION_MAP ($+ 3) n -/
def size_of_stack_frame : stack → Option Nat
  | stack.Env n v0 => n
  | stack.Exc n v1 v2 => OPTION_MAP (HAdd.hAdd 3) n

/- HOL4: size_of_stack = FOLDR (OPTION_MAP2 $+ ∘ size_of_stack_frame) (SOME 1) -/
def size_of_stack : List stack → Option Nat := FOLDR (OPTION_MAP2 HAdd.hAdd ∘ size_of_stack_frame) (some 1)

/- HOL4: ∀op vs s.
    do_stack op vs s =
    (let
       new_stack =
         OPTION_MAP2 $+ (stack_consumed s.stack_frame_sizes s.limits op vs)
           (OPTION_MAP2 $+ (size_of_stack s.stack) s.locals_size)
     in
       s with
       <|safe_for_space := (s.safe_for_space ∧ the F (OPTION_MAP ($> s.limits.stack_limit) new_stack));
         stack_max := OPTION_MAP2 MAX s.stack_max new_stack|>) -/
def do_stack {γ ffi : Type} (op : closLang.op) (vs : List v) (s : state γ ffi) : state γ ffi :=
  let new_stack :=
    OPTION_MAP2 HAdd.hAdd (stack_consumed (state.stack_frame_sizes s) (state.limits s) op vs)
      (OPTION_MAP2 HAdd.hAdd (size_of_stack (state.stack s)) (state.locals_size s));
  { s with
    stack_max := OPTION_MAP2 MAX (state.stack_max s) new_stack,
    safe_for_space :=
      state.safe_for_space s ∧ the False (OPTION_MAP (GT.gt (limits.stack_limit (state.limits s))) new_stack) }

/- HOL4: ∀refs lv.
    v_to_mlstring refs lv =
    case lv of
      Number v9 => NONE
    | Word64 v10 => NONE
    | Block v11 v14 v22 => NONE
    | CodePtr v23 => NONE
    | RefPtr v24 p =>
      case lookup p refs of
        NONE => NONE
      | SOME (ValueArray v12) => NONE
      | SOME (ByteArray T bs) => SOME (bytes_to_mlstring bs)
      | SOME (ByteArray F bs) => NONE
      | SOME (Thunk v15 v16) => NONE
      | SOME (MutBlock v17 v18 v19 v20 v21) => NONE -/
def v_to_mlstring {α : Type} (refs : spt (ref α)) (lv : v) : Option mlstring :=
  match lv with
  | .RefPtr _ p =>
    (match lookup p refs with
    | none => none
    | some v1 =>
      match v1 with
      | .ByteArray v13 bs => if v13 then some (bytes_to_mlstring bs) else none
      | _ => none)
  | _ => none

/- HOL4: ∀lv. v_to_words lv = some ns. v_to_list lv = SOME (MAP Word64 ns) -/
def v_to_words (lv : v) : Option (List (word (Fin 64))) :=
  option_some fun ns => v_to_list lv = some (MAP v.Word64 ns)

/- HOL4: ∀t1 l1. isClos t1 l1 ⇔ (t1 = closure_tag ∨ t1 = partial_app_tag) ∧ l1 ≠ [] -/
def isClos {α : Type} (t1 : Nat) (l1 : List α) : Prop := (t1 = closure_tag ∨ t1 = partial_app_tag) ∧ ¬l1 = []

/- HOL4: (∀v4 v3 v0. do_cmp v0 (CodePtr v3) v4 = Cmp_type_error) ∧
  (∀v7 v52 v5. do_cmp v5 (Number v52) (CodePtr v7) = Cmp_type_error) ∧
  (∀v7 v53 v5. do_cmp v5 (Word64 v53) (CodePtr v7) = Cmp_type_error) ∧
  (∀v7 v56 v55 v54 v5. do_cmp v5 (Block v54 v55 v56) (CodePtr v7) = Cmp_type_error) ∧
  (∀v7 v59 v58 v5. do_cmp v5 (RefPtr v58 v59) (CodePtr v7) = Cmp_type_error) ∧
  (∀v8 n2 n1. do_cmp v8 (Number n1) (Number n2) = Cmp_val (compare_int n1 n2)) ∧
  (∀v9 v112 v10. do_cmp v9 (Number v10) (Word64 v112) = Cmp_type_error) ∧
  (∀v9 v115 v114 v113 v10. do_cmp v9 (Number v10) (Block v113 v114 v115) = Cmp_type_error) ∧
  (∀v9 v118 v117 v10. do_cmp v9 (Number v10) (RefPtr v117 v118) = Cmp_type_error) ∧
  (∀v61 v14 v12. do_cmp v12 (Word64 v61) (Number v14) = Cmp_type_error) ∧
  (∀v64 v63 v62 v14 v12. do_cmp v12 (Block v62 v63 v64) (Number v14) = Cmp_type_error) ∧
  (∀v67 v66 v14 v12. do_cmp v12 (RefPtr v66 v67) (Number v14) = Cmp_type_error) ∧
  (∀w2 w1 v15. do_cmp v15 (Word64 w1) (Word64 w2) = Cmp_val (compare_int (&w2n w1) (&w2n w2))) ∧
  (∀v17 v16 v140 v139 v138. do_cmp v16 (Word64 v17) (Block v138 v139 v140) = Cmp_type_error) ∧
  (∀v17 v16 v153 v152. do_cmp v16 (Word64 v17) (RefPtr v152 v153) = Cmp_type_error) ∧
  (∀v74 v71 v70 v21 v19. do_cmp v19 (Block v70 v71 v74) (Word64 v21) = Cmp_type_error) ∧
  (∀v84 v83 v21 v19. do_cmp v19 (RefPtr v83 v84) (Word64 v21) = Cmp_type_error) ∧
  (∀refs n2 n1 b2 b1.
     do_cmp refs (RefPtr b1 n1) (RefPtr b2 n2) =
     if b1 ∧ b2 then
       case (lookup n1 refs,lookup n2 refs) of
         (NONE,NONE) => Cmp_val (if n1 = n2 then 0 else 1)
       | (SOME (ValueArray v19),NONE) => Cmp_val (if n1 = n2 then 0 else 1)
       | (SOME (ByteArray T v21),NONE) => Cmp_type_error
       | (SOME (ByteArray F v21),NONE) => Cmp_val (if n1 = n2 then 0 else 1)
       | (SOME (Thunk v22 v23),NONE) => Cmp_val (if n1 = n2 then 0 else 1)
       | (SOME (MutBlock v24 v25 v26 v27 v28),NONE) => Cmp_val (if n1 = n2 then 0 else 1)
       | (NONE,SOME (ValueArray v42)) => Cmp_val (if n1 = n2 then 0 else 1)
       | (NONE,SOME (ByteArray T v44)) => Cmp_type_error
       | (NONE,SOME (ByteArray F v44)) => Cmp_val (if n1 = n2 then 0 else 1)
       | (NONE,SOME (Thunk v45 v46)) => Cmp_val (if n1 = n2 then 0 else 1)
       | (NONE,SOME (MutBlock v47 v48 v49 v50 v51)) => Cmp_val (if n1 = n2 then 0 else 1)
       | (SOME (ValueArray v92),SOME (ValueArray v72)) => Cmp_val (if n1 = n2 then 0 else 1)
       | (SOME (ByteArray T v94),SOME (ValueArray v72)) => Cmp_type_error
       | (SOME (ByteArray F v94),SOME (ValueArray v72)) => Cmp_val (if n1 = n2 then 0 else 1)
       | (SOME (Thunk v95 v96),SOME (ValueArray v72)) => Cmp_val (if n1 = n2 then 0 else 1)
       | (SOME (MutBlock v97 v98 v99 v100 v101),SOME (ValueArray v72)) => Cmp_val (if n1 = n2 then 0 else 1)
       | (SOME (ValueArray v122),SOME (ByteArray T bs2)) => Cmp_type_error
       | (SOME (ValueArray v122),SOME (ByteArray F bs2)) => Cmp_val (if n1 = n2 then 0 else 1)
       | (SOME (ByteArray T bs1),SOME (ByteArray T bs2)) =>
         compare_lit (StrLit (bytes_to_mlstring bs1)) (StrLit (bytes_to_mlstring bs2))
       | (SOME (ByteArray F bs1),SOME (ByteArray T bs2)) => Cmp_type_error
       | (SOME (ByteArray T bs1),SOME (ByteArray F bs2)) => Cmp_type_error
       | (SOME (ByteArray F bs1),SOME (ByteArray F bs2)) => Cmp_val (if n1 = n2 then 0 else 1)
       | (SOME (Thunk v125 v126),SOME (ByteArray T bs2)) => Cmp_type_error
       | (SOME (Thunk v125 v126),SOME (ByteArray F bs2)) => Cmp_val (if n1 = n2 then 0 else 1)
       | (SOME (MutBlock v127 v128 v129 v130 v131),SOME (ByteArray T bs2)) => Cmp_type_error
       | (SOME (MutBlock v127 v128 v129 v130 v131),SOME (ByteArray F bs2)) => Cmp_val (if n1 = n2 then 0 else 1)
       | (SOME (ValueArray v142),SOME (Thunk v75 v76)) => Cmp_val (if n1 = n2 then 0 else 1)
       | (SOME (ByteArray T v144),SOME (Thunk v75 v76)) => Cmp_type_error
       | (SOME (ByteArray F v144),SOME (Thunk v75 v76)) => Cmp_val (if n1 = n2 then 0 else 1)
       | (SOME (Thunk v145 v146),SOME (Thunk v75 v76)) => Cmp_val (if n1 = n2 then 0 else 1)
       | (SOME (MutBlock v147 v148 v149 v150 v151),SOME (Thunk v75 v76)) => Cmp_val (if n1 = n2 then 0 else 1)
       | (SOME (ValueArray v162),SOME (MutBlock v77 v78 v79 v80 v81)) => Cmp_val (if n1 = n2 then 0 else 1)
       | (SOME (ByteArray T v164),SOME (MutBlock v77 v78 v79 v80 v81)) => Cmp_type_error
       | (SOME (ByteArray F v164),SOME (MutBlock v77 v78 v79 v80 v81)) => Cmp_val (if n1 = n2 then 0 else 1)
       | (SOME (Thunk v165 v166),SOME (MutBlock v77 v78 v79 v80 v81)) => Cmp_val (if n1 = n2 then 0 else 1)
       | (SOME (MutBlock v167 v168 v169 v170 v171),SOME (MutBlock v77 v78 v79 v80 v81)) =>
         Cmp_val (if n1 = n2 then 0 else 1)
     else Cmp_type_error) ∧
  (∀v24 v23 v22 v184 v183 v182. do_cmp v22 (RefPtr v23 v24) (Block v182 v183 v184) = Cmp_type_error) ∧
  (∀v89 v88 v87 v29 v28 v26. do_cmp v26 (Block v87 v88 v89) (RefPtr v28 v29) = Cmp_type_error) ∧
  (∀v31 v30 t2 t1 refs l2 l1.
     do_cmp refs (Block v30 t1 l1) (Block v31 t2 l2) =
     if isClos t1 l1 ∨ isClos t2 l2 then if isClos t1 l1 ∧ isClos t2 l2 then Cmp_val 0 else Cmp_type_error
     else if t1 = t2 ∧ LENGTH l1 = LENGTH l2 then do_cmp_list refs l1 l2
     else if is_exn_tag t1 then Cmp_val 1
     else if t1 = t2 then Cmp_val (compare_int (&LENGTH l1) (&LENGTH l2))
     else if NULL l1 ∧ ¬NULL l2 then Cmp_val (-1)
     else if ¬NULL l1 ∧ NULL l2 then Cmp_val 1
     else Cmp_val (compare_int (&t1) (&t2))) ∧ (∀v32. do_cmp_list v32 [] [] = Cmp_val 0) ∧
  (∀ys v34 v33. do_cmp_list v33 [] (v34::ys) = Cmp_val (-1)) ∧ (∀xs v36 v35. do_cmp_list v35 (v36::xs) [] = Cmp_val 1) ∧
  ∀vs2 vs1 v2 v1 refs.
    do_cmp_list refs (v1::vs1) (v2::vs2) =
    case do_cmp refs v1 v2 of
      Cmp_val 0 => do_cmp_list refs vs1 vs2
    | Cmp_val n => Cmp_val n
    | Cmp_type_error => Cmp_type_error -/
mutual
def do_cmp {α : Type} : spt (ref α) → v → v → cmp_result
  | v0, v.CodePtr v3, v4 => Cmp_type_error
  | v5, v.Number v52, v.CodePtr v7 => Cmp_type_error
  | v5, v.Word64 v53, v.CodePtr v7 => Cmp_type_error
  | v5, v.Block v54 v55 v56, v.CodePtr v7 => Cmp_type_error
  | v5, v.RefPtr v58 v59, v.CodePtr v7 => Cmp_type_error
  | v8, v.Number n1, v.Number n2 => Cmp_val (compare_int n1 n2)
  | v9, v.Number v10, v.Word64 v112 => Cmp_type_error
  | v9, v.Number v10, v.Block v113 v114 v115 => Cmp_type_error
  | v9, v.Number v10, v.RefPtr v117 v118 => Cmp_type_error
  | v12, v.Word64 v61, v.Number v14 => Cmp_type_error
  | v12, v.Block v62 v63 v64, v.Number v14 => Cmp_type_error
  | v12, v.RefPtr v66 v67, v.Number v14 => Cmp_type_error
  | v15, v.Word64 w1, v.Word64 w2 => Cmp_val (compare_int (int_of_num (w2n w1)) (int_of_num (w2n w2)))
  | v16, v.Word64 v17, v.Block v138 v139 v140 => Cmp_type_error
  | v16, v.Word64 v17, v.RefPtr v152 v153 => Cmp_type_error
  | v19, v.Block v70 v71 v74, v.Word64 v21 => Cmp_type_error
  | v19, v.RefPtr v83 v84, v.Word64 v21 => Cmp_type_error
  | refs, v.RefPtr b1 n1, v.RefPtr b2 n2 =>
    if b1 ∧ b2 then
      match (lookup n1 refs, lookup n2 refs) with
      | (v2, v3) =>
        match v3 with
        | none =>
          (match v2 with
          | none => Cmp_val (if n1 = n2 then int_of_num 0 else int_of_num 1)
          | some v8 =>
            match v8 with
            | .ByteArray v20 _ => if v20 then Cmp_type_error else Cmp_val (if n1 = n2 then int_of_num 0 else int_of_num 1)
            | _ => Cmp_val (if n1 = n2 then int_of_num 0 else int_of_num 1))
        | some v6 =>
          match v2 with
          | none =>
            (match v6 with
            | .ByteArray v43 _ => if v43 then Cmp_type_error else Cmp_val (if n1 = n2 then int_of_num 0 else int_of_num 1)
            | _ => Cmp_val (if n1 = n2 then int_of_num 0 else int_of_num 1))
          | some v31 =>
            match v6 with
            | .ValueArray _ =>
              (match v31 with
              | .ByteArray v93 _ =>
                if v93 then Cmp_type_error else Cmp_val (if n1 = n2 then int_of_num 0 else int_of_num 1)
              | _ => Cmp_val (if n1 = n2 then int_of_num 0 else int_of_num 1))
            | .ByteArray v73 bs2 =>
              (match v31 with
              | .ByteArray v123 bs1 =>
                if v73 then
                  if v123 then compare_lit (StrLit (bytes_to_mlstring bs1)) (StrLit (bytes_to_mlstring bs2))
                  else Cmp_type_error
                else if v123 then Cmp_type_error else Cmp_val (if n1 = n2 then int_of_num 0 else int_of_num 1)
              | _ => if v73 then Cmp_type_error else Cmp_val (if n1 = n2 then int_of_num 0 else int_of_num 1))
            | .Thunk _ _ =>
              (match v31 with
              | .ByteArray v143 _ =>
                if v143 then Cmp_type_error else Cmp_val (if n1 = n2 then int_of_num 0 else int_of_num 1)
              | _ => Cmp_val (if n1 = n2 then int_of_num 0 else int_of_num 1))
            | .MutBlock _ _ _ _ _ =>
              match v31 with
              | .ByteArray v163 _ =>
                if v163 then Cmp_type_error else Cmp_val (if n1 = n2 then int_of_num 0 else int_of_num 1)
              | _ => Cmp_val (if n1 = n2 then int_of_num 0 else int_of_num 1)
    else Cmp_type_error
  | v22, v.RefPtr v23 v24, v.Block v182 v183 v184 => Cmp_type_error
  | v26, v.Block v87 v88 v89, v.RefPtr v28 v29 => Cmp_type_error
  | refs, v.Block v30 t1 l1, v.Block v31 t2 l2 =>
    if isClos t1 l1 ∨ isClos t2 l2 then if isClos t1 l1 ∧ isClos t2 l2 then Cmp_val (int_of_num 0) else Cmp_type_error
    else
      if t1 = t2 ∧ LENGTH l1 = LENGTH l2 then do_cmp_list refs l1 l2
      else
        if is_exn_tag t1 then Cmp_val (int_of_num 1)
        else
          if t1 = t2 then Cmp_val (compare_int (int_of_num (LENGTH l1)) (int_of_num (LENGTH l2)))
          else
            if NULL l1 ∧ ¬NULL l2 then Cmp_val (-int_of_num 1)
            else
              if ¬NULL l1 ∧ NULL l2 then Cmp_val (int_of_num 1) else Cmp_val (compare_int (int_of_num t1) (int_of_num t2))
def do_cmp_list {α : Type} : spt (ref α) → List v → List v → cmp_result
  | v32, [], [] => Cmp_val (int_of_num 0)
  | v33, [], v34 :: ys => Cmp_val (-int_of_num 1)
  | v35, v36 :: xs, [] => Cmp_val (int_of_num 1)
  | refs, v1 :: vs1, v2 :: vs2 =>
    match do_cmp refs v1 v2 with
    | .Cmp_val n => if n = int_of_num 0 then do_cmp_list refs vs1 vs2 else Cmp_val n
    | .Cmp_type_error => Cmp_type_error
end

/- HOL4: ∀vs s.
    do_install vs s =
    case vs of
      [] => Rerr (Rabort Rtype_error)
    | [v1] => Rerr (Rabort Rtype_error)
    | [v1; v2] => Rerr (Rabort Rtype_error)
    | [v1; v2; vl2] =>
      (case (v_to_mlstring s.refs v1,v_to_words v2) of
         (NONE,v5) => Rerr (Rabort Rtype_error)
       | (SOME bytes,NONE) => Rerr (Rabort Rtype_error)
       | (SOME bytes,SOME data) =>
         if vl2 ≠ Number (&LENGTH data) then Rerr (Rabort Rtype_error)
         else
           (let
              (cfg,progs) = s.compile_oracle 0;
              new_oracle = shift_seq 1 s.compile_oracle
            in
              case (s.compile cfg progs,progs) of
                (v2,[]) => Rerr (Rabort Rtype_error)
              | (NONE,v6::v7) => Rerr (Rabort Rtype_error)
              | (SOME (bytes',data',cfg'),(k,v21)::v7) =>
                if bytes = bytes' ∧ data = data' ∧ FST (new_oracle 0) = cfg' then
                  (let
                     s' =
                       s with
                       <|safe_for_space := F; code := union s.code (fromAList progs); compile_oracle := new_oracle;
                         ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle|>
                   in
                     Rval (CodePtr k,s'))
                else Rerr (Rabort Rtype_error)))
    | v1::v2::vl2::v24::v25 => Rerr (Rabort Rtype_error) -/
def do_install {α γ ffi : Type} (vs : List v) (s : state γ ffi) : result (v × state γ ffi) α :=
  match vs with
  | [] => Rerr (Rabort Rtype_error)
  | v1 :: v11 =>
    match v11 with
    | [] => Rerr (Rabort Rtype_error)
    | v2 :: v16 =>
      match v16 with
      | [] => Rerr (Rabort Rtype_error)
      | vl2 :: v20 =>
        match v20 with
        | [] =>
          (match (v_to_mlstring (state.refs s) v1, v_to_words v2) with
          | (v4, v5) =>
            match v4 with
            | none => Rerr (Rabort Rtype_error)
            | some bytes =>
              match v5 with
              | none => Rerr (Rabort Rtype_error)
              | some data =>
                if ¬vl2 = v.Number (int_of_num (LENGTH data)) then Rerr (Rabort Rtype_error)
                else
                  let (cfg, progs) := state.compile_oracle s 0;
                  let new_oracle := shift_seq 1 (state.compile_oracle s);
                  match (state.compile s cfg progs, progs) with
                  | (v2, v3) =>
                    match v3 with
                    | [] => Rerr (Rabort Rtype_error)
                    | v6 :: _ =>
                      match v2 with
                      | none => Rerr (Rabort Rtype_error)
                      | some v9 =>
                        match v9 with
                        | (bytes', v13) =>
                          match v13 with
                          | (data', cfg') =>
                            match v6 with
                            | (k, _) =>
                              if bytes = bytes' ∧ data = data' ∧ Prod.fst (new_oracle 0) = cfg' then
                                let s' :=
                                  { s with
                                    code := union (state.code s) (fromAList progs), safe_for_space := False,
                                    compile_oracle := new_oracle,
                                    ptr_eq_oracle := shift_seq 1 (state.ptr_eq_oracle s) };
                                Rval (v.CodePtr k, s')
                              else Rerr (Rabort Rtype_error))
        | _ :: _ => Rerr (Rabort Rtype_error)

/- HOL4: (∀ts t. list_to_v ts t [] = t) ∧ ∀ts t h l. list_to_v ts t (h::l) = Block ts cons_tag [h; list_to_v (ts + 1) t l] -/
def list_to_v : Nat → v → List v → v
  | ts, t, [] => t
  | ts, t, h :: l => v.Block ts cons_tag [h, list_to_v (ts + 1) t l]

/- HOL4: ∀s n f. with_fresh_ts s n f = case s.tstamps of NONE => f 0 s | SOME ts => f ts (s with tstamps := SOME (ts + n)) -/
def with_fresh_ts {α γ ffi : Type} (s : state γ ffi) (n : Nat) (f : Nat → state γ ffi → α) : α :=
  match state.tstamps s with
  | none => f 0 s
  | some ts => f ts { s with tstamps := some (ts + n) }

/- HOL4: (∀lims tag xs.
     lim_safe_part lims (Con tag xs) ⇔
     if xs = [] ∧ ¬is_exn_tag tag then tag < 2 ** arch_size lims DIV 16
     else
       LENGTH xs < 2 ** lims.length_limit ∧ LENGTH xs < 2 ** (arch_size lims − 4) ∧
       4 * tag < 2 ** arch_size lims DIV 16 ∧ 4 * tag < 2 ** (arch_size lims − lims.length_limit − 2)) ∧
  (∀lims i.
     lim_safe_part lims (Int i) ⇔
     if small_num lims.arch_64_bit i then T
     else (let il = bignum_size lims.arch_64_bit i in il ≤ 2 ** lims.length_limit)) ∧
  (∀lims s.
     lim_safe_part lims (Str s) ⇔
     (let
        i = strlen s
      in
        i DIV (arch_size lims DIV 8) < 2 ** arch_size lims DIV arch_size lims ∧
        i DIV (arch_size lims DIV 8) + 1 < 2 ** lims.length_limit ∧ small_num lims.arch_64_bit (&i))) ∧
  ∀lims w. lim_safe_part lims (W64 w) ⇔ 1 < lims.length_limit -/
def lim_safe_part : limits → const_part → Prop
  | lims, Con tag xs =>
    if xs = [] ∧ ¬is_exn_tag tag then tag < 2 ^ arch_size lims / 16
    else
      LENGTH xs < 2 ^ limits.length_limit lims ∧
        LENGTH xs < 2 ^ (arch_size lims - 4) ∧
          4 * tag < 2 ^ arch_size lims / 16 ∧ 4 * tag < 2 ^ (arch_size lims - limits.length_limit lims - 2)
  | lims, const_part.Int i =>
    if small_num (limits.arch_64_bit lims) i then True
    else
      let il := bignum_size (limits.arch_64_bit lims) i;
      il ≤ 2 ^ limits.length_limit lims
  | lims, Str s =>
    let i := strlen s;
    i / (arch_size lims / 8) < 2 ^ arch_size lims / arch_size lims ∧
      i / (arch_size lims / 8) + 1 < 2 ^ limits.length_limit lims ∧ small_num (limits.arch_64_bit lims) (int_of_num i)
  | lims, closLang.W64 w => 1 < limits.length_limit lims

/- HOL4: (lim_safe lims (BlockOp (Cons tag)) xs ⇔
   if xs = [] ∧ ¬is_exn_tag tag then tag < 2 ** arch_size lims DIV 16
   else
     LENGTH xs < 2 ** lims.length_limit ∧ LENGTH xs < 2 ** (arch_size lims − 4) ∧ 4 * tag < 2 ** arch_size lims DIV 16 ∧
     4 * tag < 2 ** (arch_size lims − lims.length_limit − 2)) ∧
  (lim_safe lims (MemOp (MutCons tag i')) xs ⇔
   LENGTH xs < 2 ** lims.length_limit ∧ LENGTH xs < 2 ** (arch_size lims − 4) ∧ 4 * tag < 2 ** arch_size lims DIV 16 ∧
   4 * tag < 2 ** (arch_size lims − lims.length_limit − 2)) ∧
  (lim_safe lims (BlockOp (FromList tag)) xs ⇔
   case xs of
     [] => T
   | [len] => T
   | [len; lv] =>
     (case v_to_list lv of
        NONE => T
      | SOME n =>
        if len = Number (&LENGTH n) then
          small_num lims.arch_64_bit (&LENGTH n) ∧ LENGTH n < 2 ** lims.length_limit ∧
          LENGTH n < arch_size lims DIV 16 ∧ 4 * tag < 2 ** (arch_size lims − lims.length_limit − 2) ∧
          4 * tag < 2 ** arch_size lims DIV 16
        else T)
   | len::lv::v10::v11 => T) ∧
  (lim_safe lims (BlockOp ListAppend) [x1; x2] ⇔
   case (v_to_list x1,v_to_list x2) of
     (NONE,v3) => T
   | (SOME xs,NONE) => T
   | (SOME xs,SOME ys) => 1 < lims.length_limit ∧ 3 * SUC (LENGTH xs) < 2 ** arch_size lims DIV 8) ∧
  (lim_safe lims (BlockOp (ConsExtend tag)) (Block v0 v1 xs'::Number lower::Number len::Number tot::xs) ⇔
   if lower < 0 ∨ len < 0 ∨ lower + len > &LENGTH xs' ∨ tot = 0 ∨ tot ≠ &LENGTH xs + len then T
   else
     LENGTH (xs ++ TAKE (Num len) (DROP (Num lower) xs')) < 2 ** lims.length_limit ∧
     LENGTH (xs ++ TAKE (Num len) (DROP (Num lower) xs')) < 2 ** arch_size lims DIV 16 ∧
     4 * tag < 2 ** arch_size lims DIV 16 ∧ 4 * tag < 2 ** (arch_size lims − lims.length_limit − 2)) ∧
  (lim_safe lims (IntOp Add) [Number i1; Number i2] ⇔
   if small_num lims.arch_64_bit i1 ∧ small_num lims.arch_64_bit i2 ∧ small_num lims.arch_64_bit (i1 + i2) then T
   else
     (let
        il = bignum_size lims.arch_64_bit i1;
        jl = bignum_size lims.arch_64_bit i2
      in
        il + jl ≤ 2 ** lims.length_limit)) ∧
  (lim_safe lims (IntOp Sub) [Number i1; Number i2] ⇔
   if small_num lims.arch_64_bit i1 ∧ small_num lims.arch_64_bit i2 ∧ small_num lims.arch_64_bit (i1 − i2) then T
   else
     (let
        il = bignum_size lims.arch_64_bit i1;
        jl = bignum_size lims.arch_64_bit i2
      in
        il + jl ≤ 2 ** lims.length_limit)) ∧
  (lim_safe lims (IntOp Mult) [Number i1; Number i2] ⇔
   if
     small_num lims.arch_64_bit i1 ∧ 0 ≤ i1 ∧ small_num lims.arch_64_bit i2 ∧ 0 ≤ i2 ∧
     small_num lims.arch_64_bit (i1 * i2)
   then
     T
   else
     (let
        il = bignum_size lims.arch_64_bit i1;
        jl = bignum_size lims.arch_64_bit i2
      in
        il + jl ≤ 2 ** lims.length_limit)) ∧
  (lim_safe lims (IntOp Div) [Number i1; Number i2] ⇔
   if
     small_num lims.arch_64_bit i1 ∧ 0 ≤ i1 ∧ small_num lims.arch_64_bit i2 ∧ 0 ≤ i2 ∧
     small_num lims.arch_64_bit (i1 / i2)
   then
     T
   else
     (let
        il = bignum_size lims.arch_64_bit i1;
        jl = bignum_size lims.arch_64_bit i2
      in
        il + jl ≤ 2 ** lims.length_limit)) ∧
  (lim_safe lims (IntOp Mod) [Number i1; Number i2] ⇔
   if
     small_num lims.arch_64_bit i1 ∧ 0 ≤ i1 ∧ small_num lims.arch_64_bit i2 ∧ 0 ≤ i2 ∧
     small_num lims.arch_64_bit (i1 % i2)
   then
     T
   else
     (let
        il = bignum_size lims.arch_64_bit i1;
        jl = bignum_size lims.arch_64_bit i2
      in
        il + jl ≤ 2 ** lims.length_limit)) ∧
  (lim_safe lims (MemOp (CopyWord T)) [src; off; Number len] ⇔
   len = 0 ∨ 0 ≤ len ∧ Num len < 2 ** arch_size lims DIV 16 ∧ Num len < 2 ** lims.length_limit) ∧
  (lim_safe lims (MemOp RefArray) [Number i; v] ⇔
   0 ≤ i ∧ Num i < 2 ** arch_size lims DIV 16 ∧ Num i < 2 ** lims.length_limit) ∧
  (lim_safe lims (MemOp (RefByte v2)) (Number i::xs) ⇔
   0 ≤ i ∧ Num i DIV (arch_size lims DIV 8) < 2 ** arch_size lims DIV arch_size lims ∧
   Num i DIV (arch_size lims DIV 8) + 1 < 2 ** lims.length_limit ∧ small_num lims.arch_64_bit i) ∧
  (lim_safe lims (MemOp (CopyByte T)) [v3; v4; Number i] ⇔
   0 ≤ i ∧ Num i DIV (arch_size lims DIV 8) < 2 ** arch_size lims DIV arch_size lims ∧
   Num i DIV (arch_size lims DIV 8) + 1 < 2 ** lims.length_limit ∧ small_num lims.arch_64_bit i) ∧
  (lim_safe lims (MemOp Ref) xs ⇔ LENGTH xs < 2 ** lims.length_limit ∧ LENGTH xs < 2 ** arch_size lims DIV 16) ∧
  (lim_safe lims (BlockOp (Build parts)) v5 ⇔ EVERY (lim_safe_part lims) parts) ∧
  (lim_safe lims (WordOp WordToInt) v6 ⇔ 1 < lims.length_limit) ∧
  (lim_safe lims (WordOp WordFromInt) v7 ⇔ 1 < lims.length_limit) ∧
  (lim_safe lims (WordOp (WordOpw W64 v8)) v9 ⇔ 1 < lims.length_limit) ∧
  (lim_safe lims (WordOp (WordShift W64 v10 v11)) v12 ⇔ 1 < lims.length_limit) ∧
  (lim_safe lims (WordOp (WordShiftVar W64 v13)) v14 ⇔ 1 < lims.length_limit) ∧
  (lim_safe lims (WordOp (WordFromWord v15)) v16 ⇔ 1 < lims.length_limit) ∧
  (lim_safe lims (WordOp (FP_cmp v17)) v18 ⇔ lims.has_fp_ops) ∧
  (lim_safe lims (WordOp (FP_uop v19)) v20 ⇔ lims.has_fp_ops ∧ (lims.arch_64_bit ∨ 1 < lims.length_limit)) ∧
  (lim_safe lims (WordOp (FP_bop v21)) v22 ⇔ lims.has_fp_ops ∧ (lims.arch_64_bit ∨ 1 < lims.length_limit)) ∧
  (lim_safe lims (WordOp (FP_top v23)) v24 ⇔
   lims.has_fp_ops ∧ lims.has_fp_tops ∧ (lims.arch_64_bit ∨ 1 < lims.length_limit)) ∧
  (lim_safe lims (Label v31) v26 ⇔ T) ∧ (lim_safe lims (FFI v32) v26 ⇔ T) ∧ (lim_safe lims (IntOp v33) [] ⇔ T) ∧
  (lim_safe lims (IntOp v33) [v47] ⇔ T) ∧ (lim_safe lims (IntOp (Const v91)) [Number v71; Number v55] ⇔ T) ∧
  (lim_safe lims (IntOp Less) [Number v71; Number v55] ⇔ T) ∧
  (lim_safe lims (IntOp LessEq) [Number v71; Number v55] ⇔ T) ∧
  (lim_safe lims (IntOp Greater) [Number v71; Number v55] ⇔ T) ∧
  (lim_safe lims (IntOp GreaterEq) [Number v71; Number v55] ⇔ T) ∧
  (lim_safe lims (IntOp (IsSmallnum v92)) [Number v71; Number v55] ⇔ T) ∧
  (lim_safe lims (IntOp (Smallnum v93)) [Number v71; Number v55] ⇔ T) ∧
  (lim_safe lims (IntOp v33) (Number v71::Number v55::v87::v88) ⇔ T) ∧
  (lim_safe lims (IntOp v33) (Word64 v72::Number v55::v52) ⇔ T) ∧
  (lim_safe lims (IntOp v33) (Block v73 v74 v75::Number v55::v52) ⇔ T) ∧
  (lim_safe lims (IntOp v33) (CodePtr v76::Number v55::v52) ⇔ T) ∧
  (lim_safe lims (IntOp v33) (RefPtr v77 v78::Number v55::v52) ⇔ T) ∧
  (lim_safe lims (IntOp v33) (v47::Word64 v56::v52) ⇔ T) ∧
  (lim_safe lims (IntOp v33) (v47::Block v57 v58 v59::v52) ⇔ T) ∧
  (lim_safe lims (IntOp v33) (v47::CodePtr v60::v52) ⇔ T) ∧ (lim_safe lims (IntOp v33) (v47::RefPtr v61 v62::v52) ⇔ T) ∧
  (lim_safe lims (WordOp (WordOpw W8 v98)) v26 ⇔ T) ∧ (lim_safe lims (WordOp (WordShift W8 v100 v101)) v26 ⇔ T) ∧
  (lim_safe lims (WordOp (WordShiftVar W8 v103)) v26 ⇔ T) ∧ (lim_safe lims (WordOp (WordTest v104 v105)) v26 ⇔ T) ∧
  (lim_safe lims (BlockOp (ElemAt v126)) v26 ⇔ T) ∧ (lim_safe lims (BlockOp (TagLenEq v127 v128)) v26 ⇔ T) ∧
  (lim_safe lims (BlockOp (LenEq v129)) v26 ⇔ T) ∧ (lim_safe lims (BlockOp (TagEq v130)) v26 ⇔ T) ∧
  (lim_safe lims (BlockOp LengthBlock) v26 ⇔ T) ∧ (lim_safe lims (BlockOp (BoolTest v131)) v26 ⇔ T) ∧
  (lim_safe lims (BlockOp BoolNot) v26 ⇔ T) ∧ (lim_safe lims (BlockOp BoundsCheckBlock) v26 ⇔ T) ∧
  (lim_safe lims (BlockOp (ConsExtend v132)) [] ⇔ T) ∧
  (lim_safe lims (BlockOp (ConsExtend v132)) (Number v153::v150) ⇔ T) ∧
  (lim_safe lims (BlockOp (ConsExtend v132)) (Word64 v154::v150) ⇔ T) ∧
  (lim_safe lims (BlockOp (ConsExtend v132)) [Block v155 v156 v157] ⇔ T) ∧
  (lim_safe lims (BlockOp (ConsExtend v132)) [Block v155 v156 v157; v169] ⇔ T) ∧
  (lim_safe lims (BlockOp (ConsExtend v132)) [Block v155 v156 v157; v169; v173] ⇔ T) ∧
  (lim_safe lims (BlockOp (ConsExtend v132)) (Block v155 v156 v157::Word64 v214::Number v197::Number v181::v178) ⇔ T) ∧
  (lim_safe lims (BlockOp (ConsExtend v132))
     (Block v155 v156 v157::Block v215 v216 v217::Number v197::Number v181::v178) ⇔ T) ∧
  (lim_safe lims (BlockOp (ConsExtend v132)) (Block v155 v156 v157::CodePtr v218::Number v197::Number v181::v178) ⇔ T) ∧
  (lim_safe lims (BlockOp (ConsExtend v132)) (Block v155 v156 v157::RefPtr v219 v220::Number v197::Number v181::v178) ⇔
   T) ∧ (lim_safe lims (BlockOp (ConsExtend v132)) (Block v155 v156 v157::v169::Word64 v198::Number v181::v178) ⇔ T) ∧
  (lim_safe lims (BlockOp (ConsExtend v132)) (Block v155 v156 v157::v169::Block v199 v200 v201::Number v181::v178) ⇔ T) ∧
  (lim_safe lims (BlockOp (ConsExtend v132)) (Block v155 v156 v157::v169::CodePtr v202::Number v181::v178) ⇔ T) ∧
  (lim_safe lims (BlockOp (ConsExtend v132)) (Block v155 v156 v157::v169::RefPtr v203 v204::Number v181::v178) ⇔ T) ∧
  (lim_safe lims (BlockOp (ConsExtend v132)) (Block v155 v156 v157::v169::v173::Word64 v182::v178) ⇔ T) ∧
  (lim_safe lims (BlockOp (ConsExtend v132)) (Block v155 v156 v157::v169::v173::Block v183 v184 v185::v178) ⇔ T) ∧
  (lim_safe lims (BlockOp (ConsExtend v132)) (Block v155 v156 v157::v169::v173::CodePtr v186::v178) ⇔ T) ∧
  (lim_safe lims (BlockOp (ConsExtend v132)) (Block v155 v156 v157::v169::v173::RefPtr v187 v188::v178) ⇔ T) ∧
  (lim_safe lims (BlockOp (ConsExtend v132)) (CodePtr v158::v150) ⇔ T) ∧
  (lim_safe lims (BlockOp (ConsExtend v132)) (RefPtr v159 v160::v150) ⇔ T) ∧
  (lim_safe lims (BlockOp ListAppend) [] ⇔ T) ∧ (lim_safe lims (BlockOp ListAppend) [v229] ⇔ T) ∧
  (lim_safe lims (BlockOp ListAppend) (v229::v233::v237::v238) ⇔ T) ∧
  (lim_safe lims (BlockOp (Constant v134)) v26 ⇔ T) ∧ (lim_safe lims (BlockOp Equal) v26 ⇔ T) ∧
  (lim_safe lims (BlockOp PolyCompare) v26 ⇔ T) ∧ (lim_safe lims (BlockOp PtrEqual) v26 ⇔ T) ∧
  (lim_safe lims (BlockOp (EqualConst v135)) v26 ⇔ T) ∧ (lim_safe lims (GlobOp v36) v26 ⇔ T) ∧
  (lim_safe lims (MemOp Update) v26 ⇔ T) ∧ (lim_safe lims (MemOp El) v26 ⇔ T) ∧ (lim_safe lims (MemOp Length) v26 ⇔ T) ∧
  (lim_safe lims (MemOp LengthByte) v26 ⇔ T) ∧ (lim_safe lims (MemOp (RefByte v241)) [] ⇔ T) ∧
  (lim_safe lims (MemOp (RefByte v241)) (Word64 v264::v260) ⇔ T) ∧
  (lim_safe lims (MemOp (RefByte v241)) (Block v265 v266 v267::v260) ⇔ T) ∧
  (lim_safe lims (MemOp (RefByte v241)) (CodePtr v268::v260) ⇔ T) ∧
  (lim_safe lims (MemOp (RefByte v241)) (RefPtr v269 v270::v260) ⇔ T) ∧ (lim_safe lims (MemOp RefArray) [] ⇔ T) ∧
  (lim_safe lims (MemOp RefArray) [v279] ⇔ T) ∧ (lim_safe lims (MemOp RefArray) (Number v287::v283::v303::v304) ⇔ T) ∧
  (lim_safe lims (MemOp RefArray) (Word64 v288::v283::v284) ⇔ T) ∧
  (lim_safe lims (MemOp RefArray) (Block v289 v290 v291::v283::v284) ⇔ T) ∧
  (lim_safe lims (MemOp RefArray) (CodePtr v292::v283::v284) ⇔ T) ∧
  (lim_safe lims (MemOp RefArray) (RefPtr v293 v294::v283::v284) ⇔ T) ∧
  (lim_safe lims (MemOp (ScanByte v242)) v26 ⇔ T) ∧ (lim_safe lims (MemOp DerefByte) v26 ⇔ T) ∧
  (lim_safe lims (MemOp UpdateByte) v26 ⇔ T) ∧ (lim_safe lims (MemOp DerefBit) v26 ⇔ T) ∧
  (lim_safe lims (MemOp UpdateBit) v26 ⇔ T) ∧ (lim_safe lims (MemOp ConcatByteVec) v26 ⇔ T) ∧
  (lim_safe lims (MemOp (CopyWord v243)) [] ⇔ T) ∧ (lim_safe lims (MemOp (CopyWord v243)) [v307] ⇔ T) ∧
  (lim_safe lims (MemOp (CopyWord v243)) [v307; v311] ⇔ T) ∧
  (lim_safe lims (MemOp (CopyWord F)) [v307; v311; Number v319] ⇔ T) ∧
  (lim_safe lims (MemOp (CopyWord v243)) (v307::v311::Number v319::v335::v336) ⇔ T) ∧
  (lim_safe lims (MemOp (CopyWord v243)) (v307::v311::Word64 v320::v316) ⇔ T) ∧
  (lim_safe lims (MemOp (CopyWord v243)) (v307::v311::Block v321 v322 v323::v316) ⇔ T) ∧
  (lim_safe lims (MemOp (CopyWord v243)) (v307::v311::CodePtr v324::v316) ⇔ T) ∧
  (lim_safe lims (MemOp (CopyWord v243)) (v307::v311::RefPtr v325 v326::v316) ⇔ T) ∧
  (lim_safe lims (MemOp (CopyByte v244)) [] ⇔ T) ∧ (lim_safe lims (MemOp (CopyByte v244)) [v339] ⇔ T) ∧
  (lim_safe lims (MemOp (CopyByte v244)) [v339; v343] ⇔ T) ∧
  (lim_safe lims (MemOp (CopyByte F)) [v339; v343; Number v351] ⇔ T) ∧
  (lim_safe lims (MemOp (CopyByte v244)) (v339::v343::Number v351::v367::v368) ⇔ T) ∧
  (lim_safe lims (MemOp (CopyByte v244)) (v339::v343::Word64 v352::v348) ⇔ T) ∧
  (lim_safe lims (MemOp (CopyByte v244)) (v339::v343::Block v353 v354 v355::v348) ⇔ T) ∧
  (lim_safe lims (MemOp (CopyByte v244)) (v339::v343::CodePtr v356::v348) ⇔ T) ∧
  (lim_safe lims (MemOp (CopyByte v244)) (v339::v343::RefPtr v357 v358::v348) ⇔ T) ∧
  (lim_safe lims (MemOp FromListByte) v26 ⇔ T) ∧ (lim_safe lims (MemOp ToListByte) v26 ⇔ T) ∧
  (lim_safe lims (MemOp LengthByteVec) v26 ⇔ T) ∧ (lim_safe lims (MemOp DerefByteVec) v26 ⇔ T) ∧
  (lim_safe lims (MemOp (StringCmp v245 v246)) v26 ⇔ T) ∧ (lim_safe lims (MemOp XorByte) v26 ⇔ T) ∧
  (lim_safe lims (MemOp BoundsCheckArray) v26 ⇔ T) ∧ (lim_safe lims (MemOp BoundsCheckBit) v26 ⇔ T) ∧
  (lim_safe lims (MemOp (BoundsCheckByte v247)) v26 ⇔ T) ∧ (lim_safe lims (MemOp UpdateCons) v26 ⇔ T) ∧
  (lim_safe lims (MemOp FinaliseCons) v26 ⇔ T) ∧ (lim_safe lims (MemOp ConfigGC) v26 ⇔ T) ∧
  (lim_safe lims Install v26 ⇔ T) ∧ (lim_safe lims (ThunkOp v38) v26 ⇔ T) -/
def lim_safe : limits → op → List dataSem.v → Prop
  | lims, BlockOp (Cons tag), xs =>
    if xs = [] ∧ ¬is_exn_tag tag then tag < 2 ^ arch_size lims / 16
    else
      LENGTH xs < 2 ^ limits.length_limit lims ∧
        LENGTH xs < 2 ^ (arch_size lims - 4) ∧
          4 * tag < 2 ^ arch_size lims / 16 ∧ 4 * tag < 2 ^ (arch_size lims - limits.length_limit lims - 2)
  | lims, MemOp (MutCons tag i'), xs =>
    LENGTH xs < 2 ^ limits.length_limit lims ∧
      LENGTH xs < 2 ^ (arch_size lims - 4) ∧
        4 * tag < 2 ^ arch_size lims / 16 ∧ 4 * tag < 2 ^ (arch_size lims - limits.length_limit lims - 2)
  | lims, BlockOp (FromList tag), xs =>
    match xs with
    | [] => True
    | len :: v3 =>
      match v3 with
      | [] => True
      | lv :: v7 =>
        match v7 with
        | [] =>
          (match v_to_list lv with
          | none => True
          | some n =>
            if len = dataSem.v.Number (int_of_num (LENGTH n)) then
              small_num (limits.arch_64_bit lims) (int_of_num (LENGTH n)) ∧
                LENGTH n < 2 ^ limits.length_limit lims ∧
                  LENGTH n < arch_size lims / 16 ∧
                    4 * tag < 2 ^ (arch_size lims - limits.length_limit lims - 2) ∧ 4 * tag < 2 ^ arch_size lims / 16
            else True)
        | _ :: _ => True
  | lims, BlockOp ListAppend, [x1, x2] =>
    match (v_to_list x1, v_to_list x2) with
    | (v2, v3) =>
      match v2 with
      | none => True
      | some xs =>
        match v3 with
        | none => True
        | some _ => 1 < limits.length_limit lims ∧ 3 * Nat.succ (LENGTH xs) < 2 ^ arch_size lims / 8
  | lims, BlockOp (ConsExtend tag), dataSem.v.Block v0 v1 xs' :: dataSem.v.Number lower :: dataSem.v.Number len :: dataSem.v.Number tot :: xs =>
    if
        lower < int_of_num 0 ∨
          len < int_of_num 0 ∨
            lower + len > int_of_num (LENGTH xs') ∨ tot = int_of_num 0 ∨ ¬tot = int_of_num (LENGTH xs) + len then
      True
    else
      LENGTH (APPEND xs (TAKE (Num len) (DROP (Num lower) xs'))) < 2 ^ limits.length_limit lims ∧
        LENGTH (APPEND xs (TAKE (Num len) (DROP (Num lower) xs'))) < 2 ^ arch_size lims / 16 ∧
          4 * tag < 2 ^ arch_size lims / 16 ∧ 4 * tag < 2 ^ (arch_size lims - limits.length_limit lims - 2)
  | lims, IntOp int_op.Add, [dataSem.v.Number i1, dataSem.v.Number i2] =>
    if
        small_num (limits.arch_64_bit lims) i1 ∧
          small_num (limits.arch_64_bit lims) i2 ∧ small_num (limits.arch_64_bit lims) (i1 + i2) then
      True
    else
      let il := bignum_size (limits.arch_64_bit lims) i1;
      let jl := bignum_size (limits.arch_64_bit lims) i2;
      il + jl ≤ 2 ^ limits.length_limit lims
  | lims, IntOp int_op.Sub, [dataSem.v.Number i1, dataSem.v.Number i2] =>
    if
        small_num (limits.arch_64_bit lims) i1 ∧
          small_num (limits.arch_64_bit lims) i2 ∧ small_num (limits.arch_64_bit lims) (i1 - i2) then
      True
    else
      let il := bignum_size (limits.arch_64_bit lims) i1;
      let jl := bignum_size (limits.arch_64_bit lims) i2;
      il + jl ≤ 2 ^ limits.length_limit lims
  | lims, IntOp Mult, [dataSem.v.Number i1, dataSem.v.Number i2] =>
    if
        small_num (limits.arch_64_bit lims) i1 ∧
          int_of_num 0 ≤ i1 ∧
            small_num (limits.arch_64_bit lims) i2 ∧
              int_of_num 0 ≤ i2 ∧ small_num (limits.arch_64_bit lims) (i1 * i2) then
      True
    else
      let il := bignum_size (limits.arch_64_bit lims) i1;
      let jl := bignum_size (limits.arch_64_bit lims) i2;
      il + jl ≤ 2 ^ limits.length_limit lims
  | lims, IntOp int_op.Div, [dataSem.v.Number i1, dataSem.v.Number i2] =>
    if
        small_num (limits.arch_64_bit lims) i1 ∧
          int_of_num 0 ≤ i1 ∧
            small_num (limits.arch_64_bit lims) i2 ∧
              int_of_num 0 ≤ i2 ∧ small_num (limits.arch_64_bit lims) (int_div i1 i2) then
      True
    else
      let il := bignum_size (limits.arch_64_bit lims) i1;
      let jl := bignum_size (limits.arch_64_bit lims) i2;
      il + jl ≤ 2 ^ limits.length_limit lims
  | lims, IntOp int_op.Mod, [dataSem.v.Number i1, dataSem.v.Number i2] =>
    if
        small_num (limits.arch_64_bit lims) i1 ∧
          int_of_num 0 ≤ i1 ∧
            small_num (limits.arch_64_bit lims) i2 ∧
              int_of_num 0 ≤ i2 ∧ small_num (limits.arch_64_bit lims) (int_mod i1 i2) then
      True
    else
      let il := bignum_size (limits.arch_64_bit lims) i1;
      let jl := bignum_size (limits.arch_64_bit lims) i2;
      il + jl ≤ 2 ^ limits.length_limit lims
  | lims, MemOp (CopyWord b), [src, off, dataSem.v.Number len] =>
    if b then (len = int_of_num 0 ∨ int_of_num 0 ≤ len ∧ Num len < 2 ^ arch_size lims / 16 ∧ Num len < 2 ^ limits.length_limit lims) else (True)
  | lims, MemOp RefArray, [dataSem.v.Number i, v] =>
    int_of_num 0 ≤ i ∧ Num i < 2 ^ arch_size lims / 16 ∧ Num i < 2 ^ limits.length_limit lims
  | lims, MemOp (RefByte v2), dataSem.v.Number i :: xs =>
    int_of_num 0 ≤ i ∧
      Num i / (arch_size lims / 8) < 2 ^ arch_size lims / arch_size lims ∧
        Num i / (arch_size lims / 8) + 1 < 2 ^ limits.length_limit lims ∧ small_num (limits.arch_64_bit lims) i
  | lims, MemOp (CopyByte b), [v3, v4, dataSem.v.Number i] =>
    if b then (int_of_num 0 ≤ i ∧
      Num i / (arch_size lims / 8) < 2 ^ arch_size lims / arch_size lims ∧
        Num i / (arch_size lims / 8) + 1 < 2 ^ limits.length_limit lims ∧ small_num (limits.arch_64_bit lims) i) else (True)
  | lims, MemOp Ref, xs => LENGTH xs < 2 ^ limits.length_limit lims ∧ LENGTH xs < 2 ^ arch_size lims / 16
  | lims, BlockOp (Build parts), v5 => EVERY (lim_safe_part lims) parts
  | lims, WordOp WordToInt, v6 => 1 < limits.length_limit lims
  | lims, WordOp WordFromInt, v7 => 1 < limits.length_limit lims
  | lims, WordOp (WordOpw ast.W64 v8), v9 => 1 < limits.length_limit lims
  | lims, WordOp (WordShift ast.W64 v10 v11), v12 => 1 < limits.length_limit lims
  | lims, WordOp (WordShiftVar ast.W64 v13), v14 => 1 < limits.length_limit lims
  | lims, WordOp (WordFromWord v15), v16 => 1 < limits.length_limit lims
  | lims, WordOp (FP_cmp v17), v18 => limits.has_fp_ops lims
  | lims, WordOp (FP_uop v19), v20 =>
    limits.has_fp_ops lims ∧ (limits.arch_64_bit lims ∨ 1 < limits.length_limit lims)
  | lims, WordOp (FP_bop v21), v22 =>
    limits.has_fp_ops lims ∧ (limits.arch_64_bit lims ∨ 1 < limits.length_limit lims)
  | lims, WordOp (FP_top v23), v24 =>
    limits.has_fp_ops lims ∧ limits.has_fp_tops lims ∧ (limits.arch_64_bit lims ∨ 1 < limits.length_limit lims)
  | lims, Label v31, v26 => True
  | lims, FFI v32, v26 => True
  | lims, IntOp v33, [] => True
  | lims, IntOp v33, [v47] => True
  | lims, IntOp (Const v91), [dataSem.v.Number v71, dataSem.v.Number v55] => True
  | lims, IntOp closLang.Less, [dataSem.v.Number v71, dataSem.v.Number v55] => True
  | lims, IntOp LessEq, [dataSem.v.Number v71, dataSem.v.Number v55] => True
  | lims, IntOp closLang.Greater, [dataSem.v.Number v71, dataSem.v.Number v55] => True
  | lims, IntOp GreaterEq, [dataSem.v.Number v71, dataSem.v.Number v55] => True
  | lims, IntOp (IsSmallnum v92), [dataSem.v.Number v71, dataSem.v.Number v55] => True
  | lims, IntOp (Smallnum v93), [dataSem.v.Number v71, dataSem.v.Number v55] => True
  | lims, IntOp v33, dataSem.v.Number v71 :: dataSem.v.Number v55 :: v87 :: v88 => True
  | lims, IntOp v33, dataSem.v.Word64 v72 :: dataSem.v.Number v55 :: v52 => True
  | lims, IntOp v33, dataSem.v.Block v73 v74 v75 :: dataSem.v.Number v55 :: v52 => True
  | lims, IntOp v33, dataSem.v.CodePtr v76 :: dataSem.v.Number v55 :: v52 => True
  | lims, IntOp v33, dataSem.v.RefPtr v77 v78 :: dataSem.v.Number v55 :: v52 => True
  | lims, IntOp v33, v47 :: dataSem.v.Word64 v56 :: v52 => True
  | lims, IntOp v33, v47 :: dataSem.v.Block v57 v58 v59 :: v52 => True
  | lims, IntOp v33, v47 :: dataSem.v.CodePtr v60 :: v52 => True
  | lims, IntOp v33, v47 :: dataSem.v.RefPtr v61 v62 :: v52 => True
  | lims, WordOp (WordOpw W8 v98), v26 => True
  | lims, WordOp (WordShift W8 v100 v101), v26 => True
  | lims, WordOp (WordShiftVar W8 v103), v26 => True
  | lims, WordOp (WordTest v104 v105), v26 => True
  | lims, BlockOp (ElemAt v126), v26 => True
  | lims, BlockOp (TagLenEq v127 v128), v26 => True
  | lims, BlockOp (LenEq v129), v26 => True
  | lims, BlockOp (TagEq v130), v26 => True
  | lims, BlockOp LengthBlock, v26 => True
  | lims, BlockOp (BoolTest v131), v26 => True
  | lims, BlockOp BoolNot, v26 => True
  | lims, BlockOp BoundsCheckBlock, v26 => True
  | lims, BlockOp (ConsExtend v132), [] => True
  | lims, BlockOp (ConsExtend v132), dataSem.v.Number v153 :: v150 => True
  | lims, BlockOp (ConsExtend v132), dataSem.v.Word64 v154 :: v150 => True
  | lims, BlockOp (ConsExtend v132), [dataSem.v.Block v155 v156 v157] => True
  | lims, BlockOp (ConsExtend v132), [dataSem.v.Block v155 v156 v157, v169] => True
  | lims, BlockOp (ConsExtend v132), [dataSem.v.Block v155 v156 v157, v169, v173] => True
  | lims, BlockOp (ConsExtend v132), dataSem.v.Block v155 v156 v157 :: dataSem.v.Word64 v214 :: dataSem.v.Number v197 :: dataSem.v.Number v181 :: v178 =>
    True
  | lims, BlockOp (ConsExtend v132), dataSem.v.Block v155 v156 v157 ::
  dataSem.v.Block v215 v216 v217 :: dataSem.v.Number v197 :: dataSem.v.Number v181 :: v178 =>
    True
  | lims, BlockOp (ConsExtend v132), dataSem.v.Block v155 v156 v157 :: dataSem.v.CodePtr v218 :: dataSem.v.Number v197 :: dataSem.v.Number v181 :: v178 =>
    True
  | lims, BlockOp (ConsExtend v132), dataSem.v.Block v155 v156 v157 :: dataSem.v.RefPtr v219 v220 :: dataSem.v.Number v197 :: dataSem.v.Number v181 :: v178 =>
    True
  | lims, BlockOp (ConsExtend v132), dataSem.v.Block v155 v156 v157 :: v169 :: dataSem.v.Word64 v198 :: dataSem.v.Number v181 :: v178 =>
    True
  | lims, BlockOp (ConsExtend v132), dataSem.v.Block v155 v156 v157 :: v169 :: dataSem.v.Block v199 v200 v201 :: dataSem.v.Number v181 :: v178 =>
    True
  | lims, BlockOp (ConsExtend v132), dataSem.v.Block v155 v156 v157 :: v169 :: dataSem.v.CodePtr v202 :: dataSem.v.Number v181 :: v178 =>
    True
  | lims, BlockOp (ConsExtend v132), dataSem.v.Block v155 v156 v157 :: v169 :: dataSem.v.RefPtr v203 v204 :: dataSem.v.Number v181 :: v178 =>
    True
  | lims, BlockOp (ConsExtend v132), dataSem.v.Block v155 v156 v157 :: v169 :: v173 :: dataSem.v.Word64 v182 :: v178 =>
    True
  | lims, BlockOp (ConsExtend v132), dataSem.v.Block v155 v156 v157 :: v169 :: v173 :: dataSem.v.Block v183 v184 v185 :: v178 =>
    True
  | lims, BlockOp (ConsExtend v132), dataSem.v.Block v155 v156 v157 :: v169 :: v173 :: dataSem.v.CodePtr v186 :: v178 =>
    True
  | lims, BlockOp (ConsExtend v132), dataSem.v.Block v155 v156 v157 :: v169 :: v173 :: dataSem.v.RefPtr v187 v188 :: v178 =>
    True
  | lims, BlockOp (ConsExtend v132), dataSem.v.CodePtr v158 :: v150 => True
  | lims, BlockOp (ConsExtend v132), dataSem.v.RefPtr v159 v160 :: v150 => True
  | lims, BlockOp ListAppend, [] => True
  | lims, BlockOp ListAppend, [v229] => True
  | lims, BlockOp ListAppend, v229 :: v233 :: v237 :: v238 => True
  | lims, BlockOp (Constant v134), v26 => True
  | lims, BlockOp closLang.Equal, v26 => True
  | lims, BlockOp PolyCompare, v26 => True
  | lims, BlockOp PtrEqual, v26 => True
  | lims, BlockOp (EqualConst v135), v26 => True
  | lims, GlobOp v36, v26 => True
  | lims, MemOp Update, v26 => True
  | lims, MemOp El, v26 => True
  | lims, MemOp Length, v26 => True
  | lims, MemOp LengthByte, v26 => True
  | lims, MemOp (RefByte v241), [] => True
  | lims, MemOp (RefByte v241), dataSem.v.Word64 v264 :: v260 => True
  | lims, MemOp (RefByte v241), dataSem.v.Block v265 v266 v267 :: v260 => True
  | lims, MemOp (RefByte v241), dataSem.v.CodePtr v268 :: v260 => True
  | lims, MemOp (RefByte v241), dataSem.v.RefPtr v269 v270 :: v260 => True
  | lims, MemOp RefArray, [] => True
  | lims, MemOp RefArray, [v279] => True
  | lims, MemOp RefArray, dataSem.v.Number v287 :: v283 :: v303 :: v304 => True
  | lims, MemOp RefArray, dataSem.v.Word64 v288 :: v283 :: v284 => True
  | lims, MemOp RefArray, dataSem.v.Block v289 v290 v291 :: v283 :: v284 => True
  | lims, MemOp RefArray, dataSem.v.CodePtr v292 :: v283 :: v284 => True
  | lims, MemOp RefArray, dataSem.v.RefPtr v293 v294 :: v283 :: v284 => True
  | lims, MemOp (ScanByte v242), v26 => True
  | lims, MemOp DerefByte, v26 => True
  | lims, MemOp UpdateByte, v26 => True
  | lims, MemOp DerefBit, v26 => True
  | lims, MemOp UpdateBit, v26 => True
  | lims, MemOp ConcatByteVec, v26 => True
  | lims, MemOp (CopyWord v243), [] => True
  | lims, MemOp (CopyWord v243), [v307] => True
  | lims, MemOp (CopyWord v243), [v307, v311] => True
  | lims, MemOp (CopyWord v243), v307 :: v311 :: dataSem.v.Number v319 :: v335 :: v336 => True
  | lims, MemOp (CopyWord v243), v307 :: v311 :: dataSem.v.Word64 v320 :: v316 => True
  | lims, MemOp (CopyWord v243), v307 :: v311 :: dataSem.v.Block v321 v322 v323 :: v316 => True
  | lims, MemOp (CopyWord v243), v307 :: v311 :: dataSem.v.CodePtr v324 :: v316 => True
  | lims, MemOp (CopyWord v243), v307 :: v311 :: dataSem.v.RefPtr v325 v326 :: v316 => True
  | lims, MemOp (CopyByte v244), [] => True
  | lims, MemOp (CopyByte v244), [v339] => True
  | lims, MemOp (CopyByte v244), [v339, v343] => True
  | lims, MemOp (CopyByte v244), v339 :: v343 :: dataSem.v.Number v351 :: v367 :: v368 => True
  | lims, MemOp (CopyByte v244), v339 :: v343 :: dataSem.v.Word64 v352 :: v348 => True
  | lims, MemOp (CopyByte v244), v339 :: v343 :: dataSem.v.Block v353 v354 v355 :: v348 => True
  | lims, MemOp (CopyByte v244), v339 :: v343 :: dataSem.v.CodePtr v356 :: v348 => True
  | lims, MemOp (CopyByte v244), v339 :: v343 :: dataSem.v.RefPtr v357 v358 :: v348 => True
  | lims, MemOp FromListByte, v26 => True
  | lims, MemOp ToListByte, v26 => True
  | lims, MemOp LengthByteVec, v26 => True
  | lims, MemOp DerefByteVec, v26 => True
  | lims, MemOp (StringCmp v245 v246), v26 => True
  | lims, MemOp XorByte, v26 => True
  | lims, MemOp BoundsCheckArray, v26 => True
  | lims, MemOp BoundsCheckBit, v26 => True
  | lims, MemOp (BoundsCheckByte v247), v26 => True
  | lims, MemOp UpdateCons, v26 => True
  | lims, MemOp FinaliseCons, v26 => True
  | lims, MemOp ConfigGC, v26 => True
  | lims, Install, v26 => True
  | lims, ThunkOp v38, v26 => True

/- HOL4: ∀s op vs. do_lim_safe s op vs = s with safe_for_space := (lim_safe s.limits op vs ∧ s.safe_for_space) -/
def do_lim_safe {γ ffi : Type} (s : state γ ffi) (op : closLang.op) (vs : List v) : state γ ffi :=
  { s with safe_for_space := lim_safe (state.limits s) op vs ∧ state.safe_for_space s }

/- HOL4: ∀s n. check_lim s n = s with safe_for_space := (n < 2 ** s.limits.length_limit ∧ s.safe_for_space) -/
def check_lim {γ ffi : Type} (s : state γ ffi) (n : Nat) : state γ ffi :=
  { s with safe_for_space := n < 2 ^ limits.length_limit (state.limits s) ∧ state.safe_for_space s }

/- HOL4: (∀m i s ts. do_part m (Int i) s ts = (Number i,s,ts)) ∧ (∀m w s ts. do_part m (W64 w) s ts = (Word64 w,s,ts)) ∧
  (∀m t ns s ts.
     do_part m (Con t ns) s ts =
     if ns = [] then (Block 0 t [],s,ts)
     else case ts of NONE => (Block 0 t (MAP m ns),s,ts) | SOME n => (Block n t (MAP m ns),s,SOME (n + 1))) ∧
  ∀m t s ts.
    do_part m (Str t) s ts =
    (let
       ptr = LEAST ptr. ptr ∉ domain s;
       bytes = MAP (n2w ∘ ORD) (explode t)
     in
       (RefPtr T ptr,insert ptr (ByteArray T bytes) s,ts)) -/
def do_part {α : Type} : (Nat → v) → const_part → spt (ref α) → Option Nat → v × spt (ref α) × Option Nat
  | m, const_part.Int i, s, ts => (v.Number i, s, ts)
  | m, closLang.W64 w, s, ts => (v.Word64 w, s, ts)
  | m, Con t ns, s, ts =>
    if ns = [] then (v.Block 0 t [], s, ts)
    else
      match ts with
      | none => (v.Block 0 t (MAP m ns), s, ts)
      | some n => (v.Block n t (MAP m ns), s, some (n + 1))
  | m, Str t, s, ts =>
    let ptr := LEAST fun ptr => ¬IN ptr (domain s);
    let bytes := MAP (n2w ∘ ORD) (explode t);
    (v.RefPtr True ptr, sptree.insert ptr (bvlSem.ByteArray True bytes) s, ts)

/- HOL4: (∀m i s ts. do_build m i [] s ts = (m (i − 1),s,ts)) ∧
  ∀m i p rest s ts.
    do_build m i (p::rest) s ts = (let (x,s1,ts1) = do_part m p s ts in do_build m⦇i ↦ x⦈ (i + 1) rest s1 ts1) -/
def do_build {α : Type} : (Nat → v) → Nat → List const_part → spt (ref α) → Option Nat → v × spt (ref α) × Option Nat
  | m, i, [], s, ts => (m (i - 1), s, ts)
  | m, i, p :: rest, s, ts =>
    let (x, (s1, ts1)) := do_part m p s ts;
    do_build (UPDATE i x m) (i + 1) rest s1 ts1

/- HOL4: ∀xs s ts. do_build_const xs s ts = do_build (λx. Number 0) 0 xs s ts -/
def do_build_const {α : Type} (xs : List const_part) (s : spt (ref α)) (ts : Option Nat) : v × spt (ref α) × Option Nat :=
  do_build (fun x => v.Number (int_of_num 0)) 0 xs s ts

/- HOL4: smallnum_witness_length refs (Block ts tag xs) =
  (if tag = 0 then
     SOME (MAX (256 * LENGTH xs) (case v_to_list (Block ts tag xs) of NONE => 0 | SOME vs => 3 * LENGTH vs))
   else NONE) ∧
  smallnum_witness_length refs (RefPtr v0 ptr) =
  (case lookup ptr refs of
     NONE => NONE
   | SOME (ValueArray xs) => SOME (256 * LENGTH xs)
   | SOME (ByteArray v13 xs') => SOME (32 * LENGTH xs')
   | SOME (Thunk v15 v16) => NONE
   | SOME (MutBlock v17 v18 v19 v20 v21) => NONE) ∧ smallnum_witness_length refs (Number v4) = NONE ∧
  smallnum_witness_length refs (Word64 v5) = NONE ∧ smallnum_witness_length refs (CodePtr v9) = NONE -/
def smallnum_witness_length {α : Type} : spt (ref α) → v → Option Nat
  | refs, v.Block ts tag xs =>
    if tag = 0 then
      some
        (MAX (256 * LENGTH xs)
          (match v_to_list (v.Block ts tag xs) with
          | none => 0
          | some vs => 3 * LENGTH vs))
    else none
  | refs, v.RefPtr v0 ptr =>
    match lookup ptr refs with
    | none => none
    | some v1 =>
      match v1 with
      | .ValueArray xs => some (256 * LENGTH xs)
      | .ByteArray _ xs' => some (32 * LENGTH xs')
      | _ => none
  | refs, v.Number v4 => none
  | refs, v.Word64 v5 => none
  | refs, v.CodePtr v9 => none

/- HOL4: do_int_app (Const n) [] = (if small_enough_int n then SOME (Number n) else NONE) ∧
  do_int_app Add [Number n1; Number n2] = SOME (Number (n1 + n2)) ∧
  do_int_app Sub [Number n1; Number n2] = SOME (Number (n1 − n2)) ∧
  do_int_app Mult [Number n1; Number n2] = SOME (Number (n1 * n2)) ∧
  do_int_app Div [Number n1; Number n2] = (if n2 = 0 then NONE else SOME (Number (n1 / n2))) ∧
  do_int_app Mod [Number n1; Number n2] = (if n2 = 0 then NONE else SOME (Number (n1 % n2))) ∧
  do_int_app Less [Number n1; Number n2] = SOME (Boolv (n1 < n2)) ∧
  do_int_app LessEq [Number n1; Number n2] = SOME (Boolv (n1 ≤ n2)) ∧
  do_int_app Greater [Number n1; Number n2] = SOME (Boolv (n1 > n2)) ∧
  do_int_app GreaterEq [Number n1; Number n2] = SOME (Boolv (n1 ≥ n2)) ∧ do_int_app Add [] = NONE ∧
  do_int_app Sub [] = NONE ∧ do_int_app Mult [] = NONE ∧ do_int_app Div [] = NONE ∧ do_int_app Mod [] = NONE ∧
  do_int_app Less [] = NONE ∧ do_int_app LessEq [] = NONE ∧ do_int_app Greater [] = NONE ∧
  do_int_app GreaterEq [] = NONE ∧ do_int_app (IsSmallnum v7) [] = NONE ∧ do_int_app (Smallnum v8) [] = NONE ∧
  do_int_app op [v2] = NONE ∧ do_int_app (Const v52) [Number v32; Number v16] = NONE ∧
  do_int_app (IsSmallnum v53) [Number v32; Number v16] = NONE ∧
  do_int_app (Smallnum v54) [Number v32; Number v16] = NONE ∧ do_int_app op (Number v32::Number v16::v48::v49) = NONE ∧
  do_int_app op (Word64 v33::Number v16::v13) = NONE ∧ do_int_app op (Block v34 v35 v36::Number v16::v13) = NONE ∧
  do_int_app op (CodePtr v37::Number v16::v13) = NONE ∧ do_int_app op (RefPtr v38 v39::Number v16::v13) = NONE ∧
  do_int_app op (v2::Word64 v17::v13) = NONE ∧ do_int_app op (v2::Block v18 v19 v20::v13) = NONE ∧
  do_int_app op (v2::CodePtr v21::v13) = NONE ∧ do_int_app op (v2::RefPtr v22 v23::v13) = NONE -/
def do_int_app : int_op → List v → Option v
  | Const n, [] => if small_enough_int n then some (v.Number n) else none
  | int_op.Add, [v.Number n1, v.Number n2] => some (v.Number (n1 + n2))
  | int_op.Sub, [v.Number n1, v.Number n2] => some (v.Number (n1 - n2))
  | Mult, [v.Number n1, v.Number n2] => some (v.Number (n1 * n2))
  | int_op.Div, [v.Number n1, v.Number n2] =>
    if n2 = int_of_num 0 then none else some (v.Number (int_div n1 n2))
  | int_op.Mod, [v.Number n1, v.Number n2] =>
    if n2 = int_of_num 0 then none else some (v.Number (int_mod n1 n2))
  | closLang.Less, [v.Number n1, v.Number n2] => some (Boolv (n1 < n2))
  | LessEq, [v.Number n1, v.Number n2] => some (Boolv (n1 ≤ n2))
  | closLang.Greater, [v.Number n1, v.Number n2] => some (Boolv (n1 > n2))
  | GreaterEq, [v.Number n1, v.Number n2] => some (Boolv (n1 ≥ n2))
  | int_op.Add, [] => none
  | int_op.Sub, [] => none
  | Mult, [] => none
  | int_op.Div, [] => none
  | int_op.Mod, [] => none
  | closLang.Less, [] => none
  | LessEq, [] => none
  | closLang.Greater, [] => none
  | GreaterEq, [] => none
  | IsSmallnum v7, [] => none
  | Smallnum v8, [] => none
  | op, [v2] => none
  | Const v52, [v.Number v32, v.Number v16] => none
  | IsSmallnum v53, [v.Number v32, v.Number v16] => none
  | Smallnum v54, [v.Number v32, v.Number v16] => none
  | op, v.Number v32 :: v.Number v16 :: v48 :: v49 => none
  | op, v.Word64 v33 :: v.Number v16 :: v13 => none
  | op, v.Block v34 v35 v36 :: v.Number v16 :: v13 => none
  | op, v.CodePtr v37 :: v.Number v16 :: v13 => none
  | op, v.RefPtr v38 v39 :: v.Number v16 :: v13 => none
  | op, v2 :: v.Word64 v17 :: v13 => none
  | op, v2 :: v.Block v18 v19 v20 :: v13 => none
  | op, v2 :: v.CodePtr v21 :: v13 => none
  | op, v2 :: v.RefPtr v22 v23 :: v13 => none

/- HOL4: do_word_app (WordOpw W8 opw) [Number n1; Number n2] =
  (case some(w1,w2). n1 = &w2n w1 ∧ n2 = &w2n w2 of
     NONE => NONE
   | SOME (w1,w2) => SOME (Number (&w2n (opw_lookup opw w1 w2)))) ∧
  do_word_app (WordOpw W64 opw) [Word64 w1; Word64 w2] = SOME (Word64 (opw_lookup opw w1 w2)) ∧
  do_word_app (WordTest W8 test) [Number n1; Number n2] =
  (if 0 ≤ n1 ∧ n1 < 256 ∧ 0 ≤ n2 ∧ n2 < 256 then
     case test of
       Equal => SOME (Boolv (n1 = n2))
     | Compare Lt => SOME (Boolv (n1 < n2))
     | Compare Gt => NONE
     | Compare Leq => SOME (Boolv (n1 ≤ n2))
     | Compare Geq => NONE
     | AltCompare v3 => NONE
   else NONE) ∧
  do_word_app (WordShift W8 sh n') [Number i] =
  (case some w. i = &w2n w of NONE => NONE | SOME w => SOME (Number (&w2n (shift_lookup sh w n')))) ∧
  do_word_app (WordShift W64 sh n') [Word64 w] = SOME (Word64 (shift_lookup sh w n')) ∧
  do_word_app (WordShiftVar W8 sh) [Number i; Number n] =
  (case some(w,count). i = &w2n w ∧ n = &w2n count of
     NONE => NONE
   | SOME (w,count') => SOME (Number (&w2n (shift_lookup sh w (w2n count'))))) ∧
  do_word_app (WordShiftVar W64 sh) [Word64 w; Word64 count'] = SOME (Word64 (shift_lookup sh w (w2n count'))) ∧
  do_word_app WordFromInt [Number i] = SOME (Word64 (i2w i)) ∧
  do_word_app WordToInt [Word64 w] = SOME (Number (&w2n w)) ∧
  do_word_app (WordFromWord T) [Word64 w] = SOME (Number (&w2n (w2w w))) ∧
  do_word_app (WordFromWord F) [Number n] = (case some w. n = &w2n w of NONE => NONE | SOME w => SOME (Word64 (w2w w))) ∧
  do_word_app (FP_top t_op) [] =
  (case [] of
     [] => NONE
   | Number v12::v3 => NONE
   | [Word64 w1] => NONE
   | Word64 w1::Number v32::v23 => NONE
   | [Word64 w1; Word64 w2] => NONE
   | Word64 w1::Word64 w2::Number v52::v43 => NONE
   | [Word64 w1; Word64 w2; Word64 w3] => SOME (Word64 (fp_top_comp t_op w1 w2 w3))
   | Word64 w1::Word64 w2::Word64 w3::v62::v63 => NONE
   | Word64 w1::Word64 w2::Block v54 v55 v56::v43 => NONE
   | Word64 w1::Word64 w2::CodePtr v57::v43 => NONE
   | Word64 w1::Word64 w2::RefPtr v58 v59::v43 => NONE
   | Word64 w1::Block v34 v35 v36::v23 => NONE
   | Word64 w1::CodePtr v37::v23 => NONE
   | Word64 w1::RefPtr v38 v39::v23 => NONE
   | Block v14 v15 v16::v3 => NONE
   | CodePtr v17::v3 => NONE
   | RefPtr v18 v19::v3 => NONE) ∧
  do_word_app (FP_top t_op) (v5::v6) =
  (case v5::v6 of
     [] => NONE
   | Number v12::v3 => NONE
   | [Word64 w1] => NONE
   | Word64 w1::Number v32::v23 => NONE
   | [Word64 w1; Word64 w2] => NONE
   | Word64 w1::Word64 w2::Number v52::v43 => NONE
   | [Word64 w1; Word64 w2; Word64 w3] => SOME (Word64 (fp_top_comp t_op w1 w2 w3))
   | Word64 w1::Word64 w2::Word64 w3::v62::v63 => NONE
   | Word64 w1::Word64 w2::Block v54 v55 v56::v43 => NONE
   | Word64 w1::Word64 w2::CodePtr v57::v43 => NONE
   | Word64 w1::Word64 w2::RefPtr v58 v59::v43 => NONE
   | Word64 w1::Block v34 v35 v36::v23 => NONE
   | Word64 w1::CodePtr v37::v23 => NONE
   | Word64 w1::RefPtr v38 v39::v23 => NONE
   | Block v14 v15 v16::v3 => NONE
   | CodePtr v17::v3 => NONE
   | RefPtr v18 v19::v3 => NONE) ∧
  do_word_app (FP_bop bop) [] =
  (case [] of
     [] => NONE
   | Number v12::v3 => NONE
   | [Word64 w1] => NONE
   | Word64 w1::Number v32::v23 => NONE
   | [Word64 w1; Word64 w2] => SOME (Word64 (fp_bop_comp bop w1 w2))
   | Word64 w1::Word64 w2::v42::v43 => NONE
   | Word64 w1::Block v34 v35 v36::v23 => NONE
   | Word64 w1::CodePtr v37::v23 => NONE
   | Word64 w1::RefPtr v38 v39::v23 => NONE
   | Block v14 v15 v16::v3 => NONE
   | CodePtr v17::v3 => NONE
   | RefPtr v18 v19::v3 => NONE) ∧
  do_word_app (FP_bop bop) (v7::v8) =
  (case v7::v8 of
     [] => NONE
   | Number v12::v3 => NONE
   | [Word64 w1] => NONE
   | Word64 w1::Number v32::v23 => NONE
   | [Word64 w1; Word64 w2] => SOME (Word64 (fp_bop_comp bop w1 w2))
   | Word64 w1::Word64 w2::v42::v43 => NONE
   | Word64 w1::Block v34 v35 v36::v23 => NONE
   | Word64 w1::CodePtr v37::v23 => NONE
   | Word64 w1::RefPtr v38 v39::v23 => NONE
   | Block v14 v15 v16::v3 => NONE
   | CodePtr v17::v3 => NONE
   | RefPtr v18 v19::v3 => NONE) ∧
  do_word_app (FP_uop uop) [] =
  (case [] of
     [] => NONE
   | Number v12::v3 => NONE
   | [Word64 w] => SOME (Word64 (fp_uop_comp uop w))
   | Word64 w::v22::v23 => NONE
   | Block v14 v15 v16::v3 => NONE
   | CodePtr v17::v3 => NONE
   | RefPtr v18 v19::v3 => NONE) ∧
  do_word_app (FP_uop uop) (v9::v10) =
  (case v9::v10 of
     [] => NONE
   | Number v12::v3 => NONE
   | [Word64 w] => SOME (Word64 (fp_uop_comp uop w))
   | Word64 w::v22::v23 => NONE
   | Block v14 v15 v16::v3 => NONE
   | CodePtr v17::v3 => NONE
   | RefPtr v18 v19::v3 => NONE) ∧
  do_word_app (FP_cmp cmp) [] =
  (case [] of
     [] => NONE
   | Number v12::v3 => NONE
   | [Word64 w1] => NONE
   | Word64 w1::Number v32::v23 => NONE
   | [Word64 w1; Word64 w2] => SOME (Boolv (fp_cmp_comp cmp w1 w2))
   | Word64 w1::Word64 w2::v42::v43 => NONE
   | Word64 w1::Block v34 v35 v36::v23 => NONE
   | Word64 w1::CodePtr v37::v23 => NONE
   | Word64 w1::RefPtr v38 v39::v23 => NONE
   | Block v14 v15 v16::v3 => NONE
   | CodePtr v17::v3 => NONE
   | RefPtr v18 v19::v3 => NONE) ∧
  do_word_app (FP_cmp cmp) (v11::v13) =
  (case v11::v13 of
     [] => NONE
   | Number v12::v3 => NONE
   | [Word64 w1] => NONE
   | Word64 w1::Number v32::v23 => NONE
   | [Word64 w1; Word64 w2] => SOME (Boolv (fp_cmp_comp cmp w1 w2))
   | Word64 w1::Word64 w2::v42::v43 => NONE
   | Word64 w1::Block v34 v35 v36::v23 => NONE
   | Word64 w1::CodePtr v37::v23 => NONE
   | Word64 w1::RefPtr v38 v39::v23 => NONE
   | Block v14 v15 v16::v3 => NONE
   | CodePtr v17::v3 => NONE
   | RefPtr v18 v19::v3 => NONE) ∧ do_word_app (WordOpw v26 v27) [] = NONE ∧
  do_word_app (WordShift v28 v29 v30) [] = NONE ∧ do_word_app (WordShiftVar v31 v33) [] = NONE ∧
  do_word_app (WordTest v40 v41) [] = NONE ∧ do_word_app WordFromInt [] = NONE ∧ do_word_app WordToInt [] = NONE ∧
  do_word_app (WordFromWord v44) [] = NONE ∧ do_word_app (WordOpw v72 v73) [v20] = NONE ∧
  do_word_app (WordOpw W8 v73) [Number v104; Word64 v125] = NONE ∧
  do_word_app (WordOpw W8 v73) [Number v104; Block v126 v127 v128] = NONE ∧
  do_word_app (WordOpw W8 v73) [Number v104; CodePtr v129] = NONE ∧
  do_word_app (WordOpw W8 v73) [Number v104; RefPtr v130 v131] = NONE ∧
  do_word_app (WordOpw W8 v73) (Number v104::v100::v120::v121) = NONE ∧
  do_word_app (WordOpw W64 v73) (Number v104::v100::v101) = NONE ∧
  do_word_app (WordOpw W8 v73) (Word64 v105::v100::v101) = NONE ∧
  do_word_app (WordOpw W64 v73) [Word64 v105; Number v144] = NONE ∧
  do_word_app (WordOpw W64 v73) [Word64 v105; Block v146 v147 v148] = NONE ∧
  do_word_app (WordOpw W64 v73) [Word64 v105; CodePtr v149] = NONE ∧
  do_word_app (WordOpw W64 v73) [Word64 v105; RefPtr v150 v151] = NONE ∧
  do_word_app (WordOpw W64 v73) (Word64 v105::v100::v140::v141) = NONE ∧
  do_word_app (WordOpw v72 v73) (Block v106 v107 v108::v100::v101) = NONE ∧
  do_word_app (WordOpw v72 v73) (CodePtr v109::v100::v101) = NONE ∧
  do_word_app (WordOpw v72 v73) (RefPtr v110 v111::v100::v101) = NONE ∧
  do_word_app (WordShift W64 v75 v76) [Number v164] = NONE ∧ do_word_app (WordShift W8 v75 v76) [Word64 v165] = NONE ∧
  do_word_app (WordShift v74 v75 v76) [Block v166 v167 v168] = NONE ∧
  do_word_app (WordShift v74 v75 v76) [CodePtr v169] = NONE ∧
  do_word_app (WordShift v74 v75 v76) [RefPtr v170 v171] = NONE ∧
  do_word_app (WordShift v74 v75 v76) (v20::v160::v161) = NONE ∧ do_word_app (WordShiftVar v77 v78) [v20] = NONE ∧
  do_word_app (WordShiftVar W8 v78) [Number v184; Word64 v205] = NONE ∧
  do_word_app (WordShiftVar W8 v78) [Number v184; Block v206 v207 v208] = NONE ∧
  do_word_app (WordShiftVar W8 v78) [Number v184; CodePtr v209] = NONE ∧
  do_word_app (WordShiftVar W8 v78) [Number v184; RefPtr v210 v211] = NONE ∧
  do_word_app (WordShiftVar W8 v78) (Number v184::v180::v200::v201) = NONE ∧
  do_word_app (WordShiftVar W64 v78) (Number v184::v180::v181) = NONE ∧
  do_word_app (WordShiftVar W8 v78) (Word64 v185::v180::v181) = NONE ∧
  do_word_app (WordShiftVar W64 v78) [Word64 v185; Number v224] = NONE ∧
  do_word_app (WordShiftVar W64 v78) [Word64 v185; Block v226 v227 v228] = NONE ∧
  do_word_app (WordShiftVar W64 v78) [Word64 v185; CodePtr v229] = NONE ∧
  do_word_app (WordShiftVar W64 v78) [Word64 v185; RefPtr v230 v231] = NONE ∧
  do_word_app (WordShiftVar W64 v78) (Word64 v185::v180::v220::v221) = NONE ∧
  do_word_app (WordShiftVar v77 v78) (Block v186 v187 v188::v180::v181) = NONE ∧
  do_word_app (WordShiftVar v77 v78) (CodePtr v189::v180::v181) = NONE ∧
  do_word_app (WordShiftVar v77 v78) (RefPtr v190 v191::v180::v181) = NONE ∧
  do_word_app (WordTest v79 v80) [v20] = NONE ∧ do_word_app (WordTest W8 v80) [Number v244; Word64 v265] = NONE ∧
  do_word_app (WordTest W8 v80) [Number v244; Block v266 v267 v268] = NONE ∧
  do_word_app (WordTest W8 v80) [Number v244; CodePtr v269] = NONE ∧
  do_word_app (WordTest W8 v80) [Number v244; RefPtr v270 v271] = NONE ∧
  do_word_app (WordTest W8 v80) (Number v244::v240::v260::v261) = NONE ∧
  do_word_app (WordTest W64 v80) (Number v244::v240::v241) = NONE ∧
  do_word_app (WordTest v79 v80) (Word64 v245::v240::v241) = NONE ∧
  do_word_app (WordTest v79 v80) (Block v246 v247 v248::v240::v241) = NONE ∧
  do_word_app (WordTest v79 v80) (CodePtr v249::v240::v241) = NONE ∧
  do_word_app (WordTest v79 v80) (RefPtr v250 v251::v240::v241) = NONE ∧ do_word_app WordFromInt [Word64 v285] = NONE ∧
  do_word_app WordFromInt [Block v286 v287 v288] = NONE ∧ do_word_app WordFromInt [CodePtr v289] = NONE ∧
  do_word_app WordFromInt [RefPtr v290 v291] = NONE ∧ do_word_app WordFromInt (v20::v280::v281) = NONE ∧
  do_word_app WordToInt [Number v304] = NONE ∧ do_word_app WordToInt [Block v306 v307 v308] = NONE ∧
  do_word_app WordToInt [CodePtr v309] = NONE ∧ do_word_app WordToInt [RefPtr v310 v311] = NONE ∧
  do_word_app WordToInt (v20::v300::v301) = NONE ∧ do_word_app (WordFromWord T) [Number v324] = NONE ∧
  do_word_app (WordFromWord F) [Word64 v325] = NONE ∧ do_word_app (WordFromWord v81) [Block v326 v327 v328] = NONE ∧
  do_word_app (WordFromWord v81) [CodePtr v329] = NONE ∧ do_word_app (WordFromWord v81) [RefPtr v330 v331] = NONE ∧
  do_word_app (WordFromWord v81) (v20::v320::v321) = NONE -/
def do_word_app : word_op → List v → Option v
  | WordOpw W8 opw, [v.Number n1, v.Number n2] =>
    match
      (option_some fun (w1, w2) => n1 = int_of_num (w2n w1) ∧ n2 = int_of_num (w2n w2) :
        Option (word (Fin 8) × word (Fin 8))) with
    | none => none
    | some v =>
      match v with
      | (w1, w2) => some (dataSem.v.Number (int_of_num (w2n (opw_lookup opw w1 w2))))
  | WordOpw ast.W64 opw, [v.Word64 w1, v.Word64 w2] => some (v.Word64 (opw_lookup opw w1 w2))
  | WordTest W8 test, [v.Number n1, v.Number n2] =>
    if int_of_num 0 ≤ n1 ∧ n1 < int_of_num 256 ∧ int_of_num 0 ≤ n2 ∧ n2 < int_of_num 256 then
      match test with
      | .Equal => some (Boolv (n1 = n2))
      | .Compare v2 =>
        (match v2 with
        | .Lt => some (Boolv (n1 < n2))
        | .Leq => some (Boolv (n1 ≤ n2))
        | _ => none)
      | .AltCompare _ => none
    else none
  | WordShift W8 sh n', [v.Number i] =>
    match (option_some fun w => i = int_of_num (w2n w) : Option (word (Fin 8))) with
    | none => none
    | some w => some (v.Number (int_of_num (w2n (shift_lookup sh w n'))))
  | WordShift ast.W64 sh n', [v.Word64 w] => some (v.Word64 (shift_lookup sh w n'))
  | WordShiftVar W8 sh, [v.Number i, v.Number n] =>
    match
      (option_some fun (w, count) => i = int_of_num (w2n w) ∧ n = int_of_num (w2n count) :
        Option (word (Fin 8) × word (Fin 8))) with
    | none => none
    | some v =>
      match v with
      | (w, count') => some (dataSem.v.Number (int_of_num (w2n (shift_lookup sh w (w2n count')))))
  | WordShiftVar ast.W64 sh, [v.Word64 w, v.Word64 count'] =>
    some (v.Word64 (shift_lookup sh w (w2n count')))
  | WordFromInt, [v.Number i] => some (v.Word64 (i2w i))
  | WordToInt, [v.Word64 w] => some (v.Number (int_of_num (w2n w)))
  | WordFromWord b, [v.Word64 w] =>
    if b then (some (v.Number (int_of_num (w2n (w2w w : word (Fin 8)))))) else (none)
  | WordFromWord b, [v.Number n] =>
    if b then (none) else (match (option_some fun w => n = int_of_num (w2n w) : Option (word (Fin 8))) with
    | none => none
    | some w => some (v.Word64 (w2w w)))
  | FP_top t_op, [] =>
    match ([] : List v) with
    | [] => none
    | v2 :: v3 =>
      match v2 with
      | .Word64 w1 =>
        (match v3 with
        | [] => none
        | v22 :: v23 =>
          match v22 with
          | .Word64 w2 =>
            (match v23 with
            | [] => none
            | v42 :: v43 =>
              match v42 with
              | .Word64 w3 =>
                (match v43 with
                | [] => some (v.Word64 (fp_top_comp t_op w1 w2 w3))
                | _ :: _ => none)
              | _ => none)
          | _ => none)
      | _ => none
  | FP_top t_op, v5 :: v6 =>
    match v5 :: v6 with
    | [] => none
    | v2 :: v3 =>
      match v2 with
      | .Word64 w1 =>
        (match v3 with
        | [] => none
        | v22 :: v23 =>
          match v22 with
          | .Word64 w2 =>
            (match v23 with
            | [] => none
            | v42 :: v43 =>
              match v42 with
              | .Word64 w3 =>
                (match v43 with
                | [] => some (v.Word64 (fp_top_comp t_op w1 w2 w3))
                | _ :: _ => none)
              | _ => none)
          | _ => none)
      | _ => none
  | FP_bop bop, [] =>
    match ([] : List v) with
    | [] => none
    | v2 :: v3 =>
      match v2 with
      | .Word64 w1 =>
        (match v3 with
        | [] => none
        | v22 :: v23 =>
          match v22 with
          | .Word64 w2 =>
            (match v23 with
            | [] => some (v.Word64 (fp_bop_comp bop w1 w2))
            | _ :: _ => none)
          | _ => none)
      | _ => none
  | FP_bop bop, v7 :: v8 =>
    match v7 :: v8 with
    | [] => none
    | v2 :: v3 =>
      match v2 with
      | .Word64 w1 =>
        (match v3 with
        | [] => none
        | v22 :: v23 =>
          match v22 with
          | .Word64 w2 =>
            (match v23 with
            | [] => some (v.Word64 (fp_bop_comp bop w1 w2))
            | _ :: _ => none)
          | _ => none)
      | _ => none
  | FP_uop uop, [] =>
    match ([] : List v) with
    | [] => none
    | v2 :: v3 =>
      match v2 with
      | .Word64 w =>
        (match v3 with
        | [] => some (v.Word64 (fp_uop_comp uop w))
        | _ :: _ => none)
      | _ => none
  | FP_uop uop, v9 :: v10 =>
    match v9 :: v10 with
    | [] => none
    | v2 :: v3 =>
      match v2 with
      | .Word64 w =>
        (match v3 with
        | [] => some (v.Word64 (fp_uop_comp uop w))
        | _ :: _ => none)
      | _ => none
  | FP_cmp cmp, [] =>
    match ([] : List v) with
    | [] => none
    | v2 :: v3 =>
      match v2 with
      | .Word64 w1 =>
        (match v3 with
        | [] => none
        | v22 :: v23 =>
          match v22 with
          | .Word64 w2 =>
            (match v23 with
            | [] => some (Boolv (fp_cmp_comp cmp w1 w2))
            | _ :: _ => none)
          | _ => none)
      | _ => none
  | FP_cmp cmp, v11 :: v13 =>
    match v11 :: v13 with
    | [] => none
    | v2 :: v3 =>
      match v2 with
      | .Word64 w1 =>
        (match v3 with
        | [] => none
        | v22 :: v23 =>
          match v22 with
          | .Word64 w2 =>
            (match v23 with
            | [] => some (Boolv (fp_cmp_comp cmp w1 w2))
            | _ :: _ => none)
          | _ => none)
      | _ => none
  | WordOpw v26 v27, [] => none
  | WordShift v28 v29 v30, [] => none
  | WordShiftVar v31 v33, [] => none
  | WordTest v40 v41, [] => none
  | WordFromInt, [] => none
  | WordToInt, [] => none
  | WordFromWord v44, [] => none
  | WordOpw v72 v73, [v20] => none
  | WordOpw W8 v73, [v.Number v104, v.Word64 v125] => none
  | WordOpw W8 v73, [v.Number v104, v.Block v126 v127 v128] => none
  | WordOpw W8 v73, [v.Number v104, v.CodePtr v129] => none
  | WordOpw W8 v73, [v.Number v104, v.RefPtr v130 v131] => none
  | WordOpw W8 v73, v.Number v104 :: v100 :: v120 :: v121 => none
  | WordOpw ast.W64 v73, v.Number v104 :: v100 :: v101 => none
  | WordOpw W8 v73, v.Word64 v105 :: v100 :: v101 => none
  | WordOpw ast.W64 v73, [v.Word64 v105, v.Number v144] => none
  | WordOpw ast.W64 v73, [v.Word64 v105, v.Block v146 v147 v148] => none
  | WordOpw ast.W64 v73, [v.Word64 v105, v.CodePtr v149] => none
  | WordOpw ast.W64 v73, [v.Word64 v105, v.RefPtr v150 v151] => none
  | WordOpw ast.W64 v73, v.Word64 v105 :: v100 :: v140 :: v141 => none
  | WordOpw v72 v73, v.Block v106 v107 v108 :: v100 :: v101 => none
  | WordOpw v72 v73, v.CodePtr v109 :: v100 :: v101 => none
  | WordOpw v72 v73, v.RefPtr v110 v111 :: v100 :: v101 => none
  | WordShift ast.W64 v75 v76, [v.Number v164] => none
  | WordShift W8 v75 v76, [v.Word64 v165] => none
  | WordShift v74 v75 v76, [v.Block v166 v167 v168] => none
  | WordShift v74 v75 v76, [v.CodePtr v169] => none
  | WordShift v74 v75 v76, [v.RefPtr v170 v171] => none
  | WordShift v74 v75 v76, v20 :: v160 :: v161 => none
  | WordShiftVar v77 v78, [v20] => none
  | WordShiftVar W8 v78, [v.Number v184, v.Word64 v205] => none
  | WordShiftVar W8 v78, [v.Number v184, v.Block v206 v207 v208] => none
  | WordShiftVar W8 v78, [v.Number v184, v.CodePtr v209] => none
  | WordShiftVar W8 v78, [v.Number v184, v.RefPtr v210 v211] => none
  | WordShiftVar W8 v78, v.Number v184 :: v180 :: v200 :: v201 => none
  | WordShiftVar ast.W64 v78, v.Number v184 :: v180 :: v181 => none
  | WordShiftVar W8 v78, v.Word64 v185 :: v180 :: v181 => none
  | WordShiftVar ast.W64 v78, [v.Word64 v185, v.Number v224] => none
  | WordShiftVar ast.W64 v78, [v.Word64 v185, v.Block v226 v227 v228] => none
  | WordShiftVar ast.W64 v78, [v.Word64 v185, v.CodePtr v229] => none
  | WordShiftVar ast.W64 v78, [v.Word64 v185, v.RefPtr v230 v231] => none
  | WordShiftVar ast.W64 v78, v.Word64 v185 :: v180 :: v220 :: v221 => none
  | WordShiftVar v77 v78, v.Block v186 v187 v188 :: v180 :: v181 => none
  | WordShiftVar v77 v78, v.CodePtr v189 :: v180 :: v181 => none
  | WordShiftVar v77 v78, v.RefPtr v190 v191 :: v180 :: v181 => none
  | WordTest v79 v80, [v20] => none
  | WordTest W8 v80, [v.Number v244, v.Word64 v265] => none
  | WordTest W8 v80, [v.Number v244, v.Block v266 v267 v268] => none
  | WordTest W8 v80, [v.Number v244, v.CodePtr v269] => none
  | WordTest W8 v80, [v.Number v244, v.RefPtr v270 v271] => none
  | WordTest W8 v80, v.Number v244 :: v240 :: v260 :: v261 => none
  | WordTest ast.W64 v80, v.Number v244 :: v240 :: v241 => none
  | WordTest v79 v80, v.Word64 v245 :: v240 :: v241 => none
  | WordTest v79 v80, v.Block v246 v247 v248 :: v240 :: v241 => none
  | WordTest v79 v80, v.CodePtr v249 :: v240 :: v241 => none
  | WordTest v79 v80, v.RefPtr v250 v251 :: v240 :: v241 => none
  | WordFromInt, [v.Word64 v285] => none
  | WordFromInt, [v.Block v286 v287 v288] => none
  | WordFromInt, [v.CodePtr v289] => none
  | WordFromInt, [v.RefPtr v290 v291] => none
  | WordFromInt, v20 :: v280 :: v281 => none
  | WordToInt, [v.Number v304] => none
  | WordToInt, [v.Block v306 v307 v308] => none
  | WordToInt, [v.CodePtr v309] => none
  | WordToInt, [v.RefPtr v310 v311] => none
  | WordToInt, v20 :: v300 :: v301 => none
  | WordFromWord v81, [v.Block v326 v327 v328] => none
  | WordFromWord v81, [v.CodePtr v329] => none
  | WordFromWord v81, [v.RefPtr v330 v331] => none
  | WordFromWord v81, v20 :: v320 :: v321 => none

/- HOL4: dest_Boolv (Block v0 tag xs) = (if xs = [] ∧ tag < 2 then SOME (tag = 1) else NONE) ∧ dest_Boolv (Number v) = NONE ∧
  dest_Boolv (Word64 v2) = NONE ∧ dest_Boolv (CodePtr v6) = NONE ∧ dest_Boolv (RefPtr v7 v8) = NONE -/
def dest_Boolv : dataSem.v → Option Prop
  | dataSem.v.Block v0 tag xs => if xs = [] ∧ tag < 2 then some (tag = 1) else none
  | dataSem.v.Number v => none
  | dataSem.v.Word64 v2 => none
  | dataSem.v.CodePtr v6 => none
  | dataSem.v.RefPtr v7 v8 => none

inductive dest_thunk_ret where
  | BadRef
  | NotThunk
  | IsThunk (_ : thunk_mode) (_ : v)
  deriving Inhabited

/- HOL4: dest_thunk (RefPtr b ptr) refs =
  (case lookup ptr refs of
     NONE => BadRef
   | SOME (ValueArray v12) => NotThunk
   | SOME (ByteArray v13 v14) => NotThunk
   | SOME (Thunk Evaluated v) => if b then BadRef else IsThunk Evaluated v
   | SOME (Thunk NotEvaluated v) => if b then BadRef else IsThunk NotEvaluated v
   | SOME (MutBlock v17 v18 v19 v20 v21) => NotThunk) ∧ dest_thunk (Number v4) refs = NotThunk ∧
  dest_thunk (Word64 v5) refs = NotThunk ∧ dest_thunk (Block v6 v7 v8) refs = NotThunk ∧
  dest_thunk (CodePtr v9) refs = NotThunk -/
def dest_thunk : v → spt (ref v) → dest_thunk_ret
  | v.RefPtr b ptr, refs =>
    match lookup ptr refs with
    | none => dest_thunk_ret.BadRef
    | some v1 =>
      match v1 with
      | .Thunk v15 v =>
        (match v15 with
        | .Evaluated => if b then dest_thunk_ret.BadRef else dest_thunk_ret.IsThunk Evaluated v
        | .NotEvaluated => if b then dest_thunk_ret.BadRef else dest_thunk_ret.IsThunk NotEvaluated v)
      | _ => dest_thunk_ret.NotThunk
  | v.Number v4, refs => dest_thunk_ret.NotThunk
  | v.Word64 v5, refs => dest_thunk_ret.NotThunk
  | v.Block v6 v7 v8, refs => dest_thunk_ret.NotThunk
  | v.CodePtr v9, refs => dest_thunk_ret.NotThunk

/- HOL4: ∀m v refs. bad_thunk_update m v refs ⇔ m = Evaluated ∧ dest_thunk v refs ≠ NotThunk -/
def bad_thunk_update (m : thunk_mode) (v : dataSem.v) (refs : spt (ref dataSem.v)) : Prop :=
  m = Evaluated ∧ ¬dest_thunk v refs = dest_thunk_ret.NotThunk




/- HOL4: ∀v. get_var v = lookup v -/
def get_var {α : Type} (v : Nat) : spt α → Option α := lookup v

/- HOL4: (∀s. get_vars [] s = SOME []) ∧
  ∀v vs s.
    get_vars (v::vs) s =
    case get_var v s of NONE => NONE | SOME x => case get_vars vs s of NONE => NONE | SOME xs => SOME (x::xs) -/
def get_vars {α : Type} : List Nat → spt α → Option (List α)
  | [], s => some []
  | v :: vs, s =>
    match get_var v s with
    | none => none
    | some x =>
      match get_vars vs s with
      | none => none
      | some xs => some (x :: xs)

/- HOL4: ∀v x s. set_var v x s = s with locals := insert v x s.locals -/
def set_var {α β : Type} (v : Nat) (x : dataSem.v) (s : state α β) : state α β :=
  { s with locals := sptree.insert v x (state.locals s) }

/- HOL4: ∀s. dec_clock s = s with clock := s.clock − 1 -/
def dec_clock {α β : Type} (s : state α β) : state α β := { s with clock := state.clock s - 1 }

/- HOL4: ∀s res s1. fix_clock s (res,s1) = (res,s1 with clock := MIN s.clock s1.clock) -/
def fix_clock {α β γ δ ε : Type} : state δ ε → α × state β γ → α × state β γ
  | s, (res, s1) => (res, { s1 with clock := MIN (state.clock s) (state.clock s1) })

/- HOL4: (∀s. flush_state T s = s with <|locals := LN; stack := []; locals_size := SOME 0|>) ∧
  ∀s. flush_state F s = s with <|locals := LN; locals_size := SOME 0|> -/
def flush_state {γ ffi : Type} (b : Prop) (s : state γ ffi) : state γ ffi :=
  if b then ({ s with locals := LN, locals_size := some 0, stack := [] }) else ({ s with locals := LN, locals_size := some 0 })

/- HOL4: ∀args size s.
    call_env args size s =
    (let
       new_stack_max = OPTION_MAP2 MAX s.stack_max (OPTION_MAP2 $+ (size_of_stack s.stack) size);
       stack_safe = the F (OPTION_MAP ($> s.limits.stack_limit) new_stack_max)
     in
       s with
       <|locals := fromList args; locals_size := size; stack_max := new_stack_max;
         safe_for_space := (s.safe_for_space ∧ stack_safe)|>) -/
def call_env {γ ffi : Type} (args : List v) (size : Option Nat) (s : state γ ffi) : state γ ffi :=
  let new_stack_max := OPTION_MAP2 MAX (state.stack_max s) (OPTION_MAP2 HAdd.hAdd (size_of_stack (state.stack s)) size);
  let stack_safe := the False (OPTION_MAP (GT.gt (limits.stack_limit (state.limits s))) new_stack_max);
  { s with
    locals := fromList args, locals_size := size, stack_max := new_stack_max,
    safe_for_space := state.safe_for_space s ∧ stack_safe }

/- HOL4: (∀env s.
     push_env env F s =
     (let
        stack = Env s.locals_size env::s.stack;
        stack_max = OPTION_MAP2 MAX s.stack_max (size_of_stack stack);
        stack_safe = the F (OPTION_MAP ($> s.limits.stack_limit) stack_max)
      in
        s with <|stack := stack; stack_max := stack_max; safe_for_space := (s.safe_for_space ∧ stack_safe)|>)) ∧
  ∀env s.
    push_env env T s =
    (let
       stack = Exc s.locals_size env s.handler::s.stack;
       stack_max = OPTION_MAP2 MAX s.stack_max (size_of_stack stack);
       stack_safe = the F (OPTION_MAP ($> s.limits.stack_limit) stack_max)
     in
       s with
       <|stack := stack; stack_max := stack_max; handler := LENGTH s.stack;
         safe_for_space := (s.safe_for_space ∧ stack_safe)|>) -/
def push_env {γ ffi : Type} (env : spt v) (b : Prop) (s : state γ ffi) : state γ ffi :=
  if b then (let stack := stack.Exc (state.locals_size s) env (state.handler s) :: state.stack s;
  let stack_max := OPTION_MAP2 MAX (state.stack_max s) (size_of_stack stack);
  let stack_safe := the False (OPTION_MAP (GT.gt (limits.stack_limit (state.limits s))) stack_max);
  { s with
    stack := stack, stack_max := stack_max, handler := LENGTH (state.stack s),
    safe_for_space := state.safe_for_space s ∧ stack_safe }) else (let stack := stack.Env (state.locals_size s) env :: state.stack s;
  let stack_max := OPTION_MAP2 MAX (state.stack_max s) (size_of_stack stack);
  let stack_safe := the False (OPTION_MAP (GT.gt (limits.stack_limit (state.limits s))) stack_max);
  { s with stack := stack, stack_max := stack_max, safe_for_space := state.safe_for_space s ∧ stack_safe })

/- HOL4: ∀s. pop_env s =
      case s.stack of
        [] => NONE
      | Env ss e::xs => SOME (s with <|locals := e; stack := xs; locals_size := ss|>)
      | Exc ss' e' n::xs => SOME (s with <|locals := e'; stack := xs; locals_size := ss'; handler := n|>) -/
def pop_env {γ ffi : Type} (s : state γ ffi) : Option (state γ ffi) :=
  match state.stack s with
  | [] => none
  | v2 :: xs =>
    match v2 with
    | .Env ss e => some { s with locals := e, locals_size := ss, stack := xs }
    | .Exc ss' e' n => some { s with locals := e', locals_size := ss', stack := xs, handler := n }

/- HOL4: ∀s. jump_exc s =
      if s.handler < LENGTH s.stack then
        case LASTN (s.handler + 1) s.stack of
          [] => NONE
        | Env v9 v10::xs => NONE
        | Exc ss e n::xs => SOME (s with <|handler := n; locals := e; stack := xs; locals_size := ss|>)
      else NONE -/
def jump_exc {γ ffi : Type} (s : state γ ffi) : Option (state γ ffi) :=
  if state.handler s < LENGTH (state.stack s) then
    match LASTN (state.handler s + 1) (state.stack s) with
    | [] => none
    | v2 :: xs =>
      match v2 with
      | .Env _ _ => none
      | .Exc ss e n => some { s with locals := e, locals_size := ss, stack := xs, handler := n }
  else none

/- HOL4: ∀name_set env. cut_env name_set env = if domain name_set ⊆ domain env then SOME (mk_wf (inter env name_set)) else NONE -/
def cut_env {α : Type} (name_set : spt _root_.Unit) (env : spt α) : Option (spt α) :=
  if SUBSET (domain name_set) (domain env) then some (mk_wf (inter env name_set)) else none

/- HOL4: ∀names s. cut_state names s = case cut_env names s.locals of NONE => NONE | SOME env => SOME (s with locals := env) -/
def cut_state {γ ffi : Type} (names : spt _root_.Unit) (s : state γ ffi) : Option (state γ ffi) :=
  match cut_env names (state.locals s) with
  | none => none
  | some env => some { s with locals := env }

/- HOL4: ∀names s. cut_state_opt names s = case names of NONE => SOME s | SOME names => cut_state names s -/
def cut_state_opt {α β : Type} (names : Option (spt _root_.Unit)) (s : state α β) : Option (state α β) :=
  match names with
  | none => some s
  | some names => cut_state names s

/- HOL4: (∀p args code ssize.
     find_code (SOME p) args code ssize =
     case lookup p code of
       NONE => NONE
     | SOME (arity,exp,md) => if LENGTH args = arity then SOME (args,exp,lookup p ssize) else NONE) ∧
  ∀args code ssize.
    find_code NONE args code ssize =
    if args = [] then NONE
    else
      case LAST args of
        Number v10 => NONE
      | Word64 v11 => NONE
      | Block v12 v13 v14 => NONE
      | CodePtr loc =>
        (case lookup loc code of
           NONE => NONE
         | SOME (arity,exp,md) => if LENGTH args = arity + 1 then SOME (FRONT args,exp,lookup loc ssize) else NONE)
      | RefPtr v16 v17 => NONE -/
def find_code {α β γ : Type} : Option Nat → List v → spt (Nat × α × γ) → spt β → Option (List v × α × Option β)
  | some p, args, code, ssize =>
    match lookup p code with
    | none => none
    | some v =>
      match v with
      | (arity, v2) =>
        match v2 with
        | (exp, _) => if LENGTH args = arity then some (args, exp, lookup p ssize) else none
  | none, args, code, ssize =>
    if args = [] then none
    else
      match LAST args with
      | .CodePtr loc =>
        (match lookup loc code with
        | none => none
        | some v =>
          match v with
          | (arity, v2) =>
            match v2 with
            | (exp, _) => if LENGTH args = arity + 1 then some (FRONT args, exp, lookup loc ssize) else none)
      | _ => none

/- HOL4: (isBool b (Block v0 tag []) ⇔ bool_to_tag b = tag) ∧ (isBool v1 (Number v4) ⇔ F) ∧ (isBool v1 (Word64 v5) ⇔ F) ∧
  (isBool v1 (Block v6 v7 (v20::v21)) ⇔ F) ∧ (isBool v1 (CodePtr v9) ⇔ F) ∧ (isBool v1 (RefPtr v10 v11) ⇔ F) -/
def isBool : Prop → v → Prop
  | b, v.Block v0 tag [] => bool_to_tag b = tag
  | v1, v.Number v4 => False
  | v1, v.Word64 v5 => False
  | v1, v.Block v6 v7 (v20 :: v21) => False
  | v1, v.CodePtr v9 => False
  | v1, v.RefPtr v10 v11 => False

/- HOL4: ∀op s. install_sfs op s = s with safe_for_space := (op ≠ Install ∧ s.safe_for_space) -/
def install_sfs {γ ffi : Type} (op : closLang.op) (s : state γ ffi) : state γ ffi :=
  { s with safe_for_space := ¬op = Install ∧ state.safe_for_space s }

/- HOL4: ∀ns vs s. set_vars ns vs s = s with locals := union (fromAList (ZIP (ns,vs))) s.locals -/
def set_vars {α β : Type} (ns : List Nat) (vs : List v) (s : state α β) : state α β :=
  { s with locals := union (fromAList (ZIP (ns, vs))) (state.locals s) }




/- HOL4: ∀ffi code coracle cc pe aw stamps lims ss k.
    initial_state ffi code coracle cc pe aw stamps lims ss k =
    <|locals := LN; locals_size := SOME 0; stack := []; stack_max := SOME 1; global := NONE; handler := 0; refs := LN;
      clock := k; arch_width := aw; code := code; compile := cc; compile_oracle := coracle; ptr_eq_oracle := pe;
      ffi := ffi; space := 0; tstamps := if stamps then SOME 0 else NONE; safe_for_space := if stamps then T else F;
      peak_heap_length := 0; stack_frame_sizes := ss; limits := lims|> -/
def initial_state {α β : Type} [Nonempty α] [Nonempty β] (ffi : ffi_state β) (code : spt (Nat × prog × metadata)) (coracle : Nat → α × List (Nat × Nat × prog × metadata)) (cc : α → List (Nat × Nat × prog × metadata) → Option (mlstring × List (word (Fin 64)) × α)) (pe : Nat → Nat → Prop) (aw : asm.arch_width) (stamps : Prop) (lims : limits) (ss : spt Nat) (k : Nat) : state α β :=
  {
    locals := LN, locals_size := some 0, stack := [], stack_max := some 1, stack_frame_sizes := ss, global := none,
    handler := 0, refs := LN, compile := cc, clock := k, arch_width := aw, code := code, ffi := ffi, space := 0,
    tstamps := if stamps then some 0 else none, limits := lims, safe_for_space := if stamps then True else False,
    peak_heap_length := 0, compile_oracle := coracle, ptr_eq_oracle := pe : state α β }



/- HOL4: ∀len_bits a64 fpops fptops stack_heap_limit.
    compute_limits len_bits a64 fpops fptops stack_heap_limit =
    <|stack_limit := FST stack_heap_limit; heap_limit := SND stack_heap_limit; length_limit := len_bits;
      arch_64_bit := a64; has_fp_ops := fpops; has_fp_tops := fptops|> -/
def compute_limits (len_bits : Nat) (a64 : Prop) (fpops : Prop) (fptops : Prop) (stack_heap_limit : Nat × Nat) : limits :=
  {
    heap_limit := Prod.snd stack_heap_limit, length_limit := len_bits, stack_limit := Prod.fst stack_heap_limit,
    arch_64_bit := a64, has_fp_ops := fpops, has_fp_tops := fptops : limits }

end dataSem

namespace dataSem
open HOL
open asm (Arch32 Arch64 arch_width)
open ast (opb test thunk_mode thunk_op)
open backendProps (arch_smallnum_app bounded_smallnum_app)
open backend_common (is_smallnum metadata smallnum_op)
open bvlSem (MutBlock ValueArray ref)
open closLang (Const GreaterEq Install IntOp IsSmallnum LessEq Mult Smallnum block_op const const_part glob_op int_op mem_op op word_op)
open dataLang (Assign Call Force If MakeSpace Move Raise Return Skip Tick op_requires_names prog)
open ffi (Diverge ExtCall FFI_outcome Fail Success Terminate behaviour call_FFI ffi_result ffi_state ffiname final_event io_event outcome)
open misc (shift_seq)
open mlstring (explode implode mlstring)
open multiword (b2n)
open semanticPrimitives (Rabort Rerr Rffi_error Rraise Rtimeout_error Rtype_error Rval abort cmp_result copy_array error_result result str_cmp xor_bytes)
open sptree (delete domain insert lookup)

/- HOL4: (∀ts refs ptr b.
     finalise_cons (RefPtr b ptr) refs ts =
     case lookup ptr refs of
       NONE => NONE
     | SOME (ValueArray v13) => SOME (RefPtr b ptr,refs,ts)
     | SOME (ByteArray v14 v15) => SOME (RefPtr b ptr,refs,ts)
     | SOME (Thunk v16 v17) => SOME (RefPtr b ptr,refs,ts)
     | SOME (MutBlock tag finalised l c r) =>
       if ¬finalised then
         case finalise_cons c (delete ptr refs) ts of
           NONE => NONE
         | SOME (c',refs',ts') =>
           SOME
             (Block (case ts' of NONE => 0 | SOME n => n) tag (l ++ [c'] ++ r),insert ptr (MutBlock tag T l c r) refs',
              OPTION_MAP SUC ts')
       else NONE) ∧ (∀v7 ts refs. finalise_cons (Number v7) refs ts = SOME (Number v7,refs,ts)) ∧
  (∀v8 ts refs. finalise_cons (Word64 v8) refs ts = SOME (Word64 v8,refs,ts)) ∧
  (∀v9 v11 v10 ts refs. finalise_cons (Block v9 v10 v11) refs ts = SOME (Block v9 v10 v11,refs,ts)) ∧
  ∀v12 ts refs. finalise_cons (CodePtr v12) refs ts = SOME (CodePtr v12,refs,ts) -/
def finalise_cons : v → spt (ref v) → Option Nat → Option (v × spt (ref v) × Option Nat)
  | .RefPtr b ptr, refs, ts =>
    match _h : lookup ptr refs with
    | none => none
    | some (.MutBlock tag finalised l c r) =>
      if ¬finalised then
        match finalise_cons c (delete ptr refs) ts with
        | none => none
        | some (c', refs', ts') =>
          some
            (v.Block (match ts' with | none => 0 | some n => n) tag (APPEND (APPEND l [c']) r),
              sptree.insert ptr (ref.MutBlock tag True l c r) refs', OPTION_MAP Nat.succ ts')
      else none
    | some _ => some (.RefPtr b ptr, refs, ts)
  | x, refs, ts => some (x, refs, ts)
  termination_by _ refs _ => sptree.size refs
  decreasing_by exact (word_depth.Aux.size_delete_bounds _ _).2 _ (by assumption)

/- HOL4: ∀op vs s.
    do_app_aux op vs s =
    case (op,vs) of
      (Label v64,[]) => if v64 ∈ domain s.code then Rval (CodePtr v64,s) else Rerr (Rabort Rtype_error)
    | (Label v64,v2::v3) => Rerr (Rabort Rtype_error)
    | (FFI n'³',[]) => Rerr (Rabort Rtype_error)
    | (FFI n'³',Number v84::v75) => Rerr (Rabort Rtype_error)
    | (FFI n'³',Word64 v85::v75) => Rerr (Rabort Rtype_error)
    | (FFI n'³',Block v86 v87 v88::v75) => Rerr (Rabort Rtype_error)
    | (FFI n'³',CodePtr v89::v75) => Rerr (Rabort Rtype_error)
    | (FFI n'³',[RefPtr v90 cptr]) => Rerr (Rabort Rtype_error)
    | (FFI n'³',RefPtr v90 cptr::Number v104::v95) => Rerr (Rabort Rtype_error)
    | (FFI n'³',RefPtr v90 cptr::Word64 v105::v95) => Rerr (Rabort Rtype_error)
    | (FFI n'³',RefPtr v90 cptr::Block v106 v107 v108::v95) => Rerr (Rabort Rtype_error)
    | (FFI n'³',RefPtr v90 cptr::CodePtr v109::v95) => Rerr (Rabort Rtype_error)
    | (FFI n'³',[RefPtr v90 cptr; RefPtr v110 ptr'¹¹']) =>
      (case (lookup cptr s.refs,lookup ptr'¹¹' s.refs) of
         (NONE,v3) => Rerr (Rabort Rtype_error)
       | (SOME (ValueArray v16),v3) => Rerr (Rabort Rtype_error)
       | (SOME (ByteArray v17 cws),NONE) => Rerr (Rabort Rtype_error)
       | (SOME (ByteArray v17 cws),SOME (ValueArray v38)) => Rerr (Rabort Rtype_error)
       | (SOME (ByteArray v17 cws),SOME (ByteArray T ws)) => Rerr (Rabort Rtype_error)
       | (SOME (ByteArray T cws),SOME (ByteArray F ws)) =>
         (case call_FFI s.ffi (ExtCall n'³') cws ws of
            FFI_return ffi' ws' => Rval (Unit,s with <|refs := insert ptr'¹¹' (ByteArray F ws') s.refs; ffi := ffi'|>)
          | FFI_final outcome => Rerr (Rabort (Rffi_error outcome)))
       | (SOME (ByteArray F cws),SOME (ByteArray F ws)) => Rerr (Rabort Rtype_error)
       | (SOME (ByteArray v17 cws),SOME (Thunk v41 v42)) => Rerr (Rabort Rtype_error)
       | (SOME (ByteArray v17 cws),SOME (MutBlock v43 v44 v45 v46 v47)) => Rerr (Rabort Rtype_error)
       | (SOME (Thunk v19 v20),v3) => Rerr (Rabort Rtype_error)
       | (SOME (MutBlock v21 v22 v23 v24 v25),v3) => Rerr (Rabort Rtype_error))
    | (FFI n'³',RefPtr v90 cptr::RefPtr v110 ptr'¹¹'::v114::v115) => Rerr (Rabort Rtype_error)
    | (IntOp v66,[]) => (case do_int_app v66 [] of NONE => Rerr (Rabort Rtype_error) | SOME res => Rval (res,s))
    | (IntOp (Const v158),[Number i'¹¹']) =>
      (case do_int_app (Const v158) [Number i'¹¹'] of NONE => Rerr (Rabort Rtype_error) | SOME res => Rval (res,s))
    | (IntOp Add,[Number i'¹¹']) =>
      (case do_int_app Add [Number i'¹¹'] of NONE => Rerr (Rabort Rtype_error) | SOME res => Rval (res,s))
    | (IntOp Sub,[Number i'¹¹']) =>
      (case do_int_app Sub [Number i'¹¹'] of NONE => Rerr (Rabort Rtype_error) | SOME res => Rval (res,s))
    | (IntOp Mult,[Number i'¹¹']) =>
      (case do_int_app Mult [Number i'¹¹'] of NONE => Rerr (Rabort Rtype_error) | SOME res => Rval (res,s))
    | (IntOp Div,[Number i'¹¹']) =>
      (case do_int_app Div [Number i'¹¹'] of NONE => Rerr (Rabort Rtype_error) | SOME res => Rval (res,s))
    | (IntOp Mod,[Number i'¹¹']) =>
      (case do_int_app Mod [Number i'¹¹'] of NONE => Rerr (Rabort Rtype_error) | SOME res => Rval (res,s))
    | (IntOp Less,[Number i'¹¹']) =>
      (case do_int_app Less [Number i'¹¹'] of NONE => Rerr (Rabort Rtype_error) | SOME res => Rval (res,s))
    | (IntOp LessEq,[Number i'¹¹']) =>
      (case do_int_app LessEq [Number i'¹¹'] of NONE => Rerr (Rabort Rtype_error) | SOME res => Rval (res,s))
    | (IntOp Greater,[Number i'¹¹']) =>
      (case do_int_app Greater [Number i'¹¹'] of NONE => Rerr (Rabort Rtype_error) | SOME res => Rval (res,s))
    | (IntOp GreaterEq,[Number i'¹¹']) =>
      (case do_int_app GreaterEq [Number i'¹¹'] of NONE => Rerr (Rabort Rtype_error) | SOME res => Rval (res,s))
    | (IntOp (IsSmallnum allow_neg),[Number i'¹¹']) =>
      Rval (Boolv (is_smallnum s.arch_width i'¹¹' ∧ (allow_neg ∨ 0 ≤ i'¹¹')),s)
    | (IntOp (Smallnum v160),[Number i'¹¹']) =>
      (case do_int_app (Smallnum v160) [Number i'¹¹'] of NONE => Rerr (Rabort Rtype_error) | SOME res => Rval (res,s))
    | (IntOp v66,[Word64 v145]) =>
      (case do_int_app v66 [Word64 v145] of NONE => Rerr (Rabort Rtype_error) | SOME res => Rval (res,s))
    | (IntOp v66,[Block v146 v147 v148]) =>
      (case do_int_app v66 [Block v146 v147 v148] of NONE => Rerr (Rabort Rtype_error) | SOME res => Rval (res,s))
    | (IntOp v66,[CodePtr v149]) =>
      (case do_int_app v66 [CodePtr v149] of NONE => Rerr (Rabort Rtype_error) | SOME res => Rval (res,s))
    | (IntOp v66,[RefPtr v150 v151]) =>
      (case do_int_app v66 [RefPtr v150 v151] of NONE => Rerr (Rabort Rtype_error) | SOME res => Rval (res,s))
    | (IntOp (Const v221),[Number i'⁹'; Number j]) =>
      (case do_int_app (Const v221) [Number i'⁹'; Number j] of
         NONE => Rerr (Rabort Rtype_error)
       | SOME res => Rval (res,s))
    | (IntOp Add,[Number i'⁹'; Number j]) =>
      (case do_int_app Add [Number i'⁹'; Number j] of NONE => Rerr (Rabort Rtype_error) | SOME res => Rval (res,s))
    | (IntOp Sub,[Number i'⁹'; Number j]) =>
      (case do_int_app Sub [Number i'⁹'; Number j] of NONE => Rerr (Rabort Rtype_error) | SOME res => Rval (res,s))
    | (IntOp Mult,[Number i'⁹'; Number j]) =>
      (case do_int_app Mult [Number i'⁹'; Number j] of NONE => Rerr (Rabort Rtype_error) | SOME res => Rval (res,s))
    | (IntOp Div,[Number i'⁹'; Number j]) =>
      (case do_int_app Div [Number i'⁹'; Number j] of NONE => Rerr (Rabort Rtype_error) | SOME res => Rval (res,s))
    | (IntOp Mod,[Number i'⁹'; Number j]) =>
      (case do_int_app Mod [Number i'⁹'; Number j] of NONE => Rerr (Rabort Rtype_error) | SOME res => Rval (res,s))
    | (IntOp Less,[Number i'⁹'; Number j]) =>
      (case do_int_app Less [Number i'⁹'; Number j] of NONE => Rerr (Rabort Rtype_error) | SOME res => Rval (res,s))
    | (IntOp LessEq,[Number i'⁹'; Number j]) =>
      (case do_int_app LessEq [Number i'⁹'; Number j] of NONE => Rerr (Rabort Rtype_error) | SOME res => Rval (res,s))
    | (IntOp Greater,[Number i'⁹'; Number j]) =>
      (case do_int_app Greater [Number i'⁹'; Number j] of NONE => Rerr (Rabort Rtype_error) | SOME res => Rval (res,s))
    | (IntOp GreaterEq,[Number i'⁹'; Number j]) =>
      (case do_int_app GreaterEq [Number i'⁹'; Number j] of
         NONE => Rerr (Rabort Rtype_error)
       | SOME res => Rval (res,s))
    | (IntOp (IsSmallnum v222),[Number i'⁹'; Number j]) =>
      (case do_int_app (IsSmallnum v222) [Number i'⁹'; Number j] of
         NONE => Rerr (Rabort Rtype_error)
       | SOME res => Rval (res,s))
    | (IntOp (Smallnum smallop),[Number i'⁹'; Number j]) =>
      (case arch_smallnum_app s.arch_width smallop i'⁹' j of
         NONE => Rerr (Rabort Rtype_error)
       | SOME (INL n) => Rval (Number n,s)
       | SOME (INR b) => Rval (Boolv b,s))
    | (IntOp v66,[Word64 v208; Number j]) =>
      (case do_int_app v66 [Word64 v208; Number j] of NONE => Rerr (Rabort Rtype_error) | SOME res => Rval (res,s))
    | (IntOp v66,[Block v209 v210 v211; Number j]) =>
      (case do_int_app v66 [Block v209 v210 v211; Number j] of
         NONE => Rerr (Rabort Rtype_error)
       | SOME res => Rval (res,s))
    | (IntOp v66,[CodePtr v212; Number j]) =>
      (case do_int_app v66 [CodePtr v212; Number j] of NONE => Rerr (Rabort Rtype_error) | SOME res => Rval (res,s))
    | (IntOp v66,[RefPtr v213 v214; Number j]) =>
      (case do_int_app v66 [RefPtr v213 v214; Number j] of NONE => Rerr (Rabort Rtype_error) | SOME res => Rval (res,s))
    | (IntOp v66,[v120; Word64 v184]) =>
      (case do_int_app v66 [v120; Word64 v184] of NONE => Rerr (Rabort Rtype_error) | SOME res => Rval (res,s))
    | (IntOp v66,[v120; Block v185 v186 v187]) =>
      (case do_int_app v66 [v120; Block v185 v186 v187] of NONE => Rerr (Rabort Rtype_error) | SOME res => Rval (res,s))
    | (IntOp v66,[v120; CodePtr v188]) =>
      (case do_int_app v66 [v120; CodePtr v188] of NONE => Rerr (Rabort Rtype_error) | SOME res => Rval (res,s))
    | (IntOp v66,[v120; RefPtr v189 v190]) =>
      (case do_int_app v66 [v120; RefPtr v189 v190] of NONE => Rerr (Rabort Rtype_error) | SOME res => Rval (res,s))
    | (IntOp (Const v278),Number i'¹⁰'::Number j'::witness::v166) =>
      (case do_int_app (Const v278) (Number i'¹⁰'::Number j'::witness::v166) of
         NONE => Rerr (Rabort Rtype_error)
       | SOME res => Rval (res,s))
    | (IntOp Add,Number i'¹⁰'::Number j'::witness::v166) =>
      (case do_int_app Add (Number i'¹⁰'::Number j'::witness::v166) of
         NONE => Rerr (Rabort Rtype_error)
       | SOME res => Rval (res,s))
    | (IntOp Sub,Number i'¹⁰'::Number j'::witness::v166) =>
      (case do_int_app Sub (Number i'¹⁰'::Number j'::witness::v166) of
         NONE => Rerr (Rabort Rtype_error)
       | SOME res => Rval (res,s))
    | (IntOp Mult,Number i'¹⁰'::Number j'::witness::v166) =>
      (case do_int_app Mult (Number i'¹⁰'::Number j'::witness::v166) of
         NONE => Rerr (Rabort Rtype_error)
       | SOME res => Rval (res,s))
    | (IntOp Div,Number i'¹⁰'::Number j'::witness::v166) =>
      (case do_int_app Div (Number i'¹⁰'::Number j'::witness::v166) of
         NONE => Rerr (Rabort Rtype_error)
       | SOME res => Rval (res,s))
    | (IntOp Mod,Number i'¹⁰'::Number j'::witness::v166) =>
      (case do_int_app Mod (Number i'¹⁰'::Number j'::witness::v166) of
         NONE => Rerr (Rabort Rtype_error)
       | SOME res => Rval (res,s))
    | (IntOp Less,Number i'¹⁰'::Number j'::witness::v166) =>
      (case do_int_app Less (Number i'¹⁰'::Number j'::witness::v166) of
         NONE => Rerr (Rabort Rtype_error)
       | SOME res => Rval (res,s))
    | (IntOp LessEq,Number i'¹⁰'::Number j'::witness::v166) =>
      (case do_int_app LessEq (Number i'¹⁰'::Number j'::witness::v166) of
         NONE => Rerr (Rabort Rtype_error)
       | SOME res => Rval (res,s))
    | (IntOp Greater,Number i'¹⁰'::Number j'::witness::v166) =>
      (case do_int_app Greater (Number i'¹⁰'::Number j'::witness::v166) of
         NONE => Rerr (Rabort Rtype_error)
       | SOME res => Rval (res,s))
    | (IntOp GreaterEq,Number i'¹⁰'::Number j'::witness::v166) =>
      (case do_int_app GreaterEq (Number i'¹⁰'::Number j'::witness::v166) of
         NONE => Rerr (Rabort Rtype_error)
       | SOME res => Rval (res,s))
    | (IntOp (IsSmallnum v279),Number i'¹⁰'::Number j'::witness::v166) =>
      (case do_int_app (IsSmallnum v279) (Number i'¹⁰'::Number j'::witness::v166) of
         NONE => Rerr (Rabort Rtype_error)
       | SOME res => Rval (res,s))
    | (IntOp (Smallnum smallop'),[Number i'¹⁰'; Number j'; witness]) =>
      (case smallnum_witness_length s.refs witness of
         NONE => Rerr (Rabort Rtype_error)
       | SOME len =>
         case bounded_smallnum_app (SOME len) smallop' i'¹⁰' j' of
           NONE => Rerr (Rabort Rtype_error)
         | SOME (INL n) => Rval (Number n,s)
         | SOME (INR b) => Rval (Boolv b,s))
    | (IntOp (Smallnum smallop'),Number i'¹⁰'::Number j'::witness::v285::v286) =>
      (case do_int_app (Smallnum smallop') (Number i'¹⁰'::Number j'::witness::v285::v286) of
         NONE => Rerr (Rabort Rtype_error)
       | SOME res => Rval (res,s))
    | (IntOp v66,Word64 v265::Number j'::witness::v166) =>
      (case do_int_app v66 (Word64 v265::Number j'::witness::v166) of
         NONE => Rerr (Rabort Rtype_error)
       | SOME res => Rval (res,s))
    | (IntOp v66,Block v266 v267 v268::Number j'::witness::v166) =>
      (case do_int_app v66 (Block v266 v267 v268::Number j'::witness::v166) of
         NONE => Rerr (Rabort Rtype_error)
       | SOME res => Rval (res,s))
    | (IntOp v66,CodePtr v269::Number j'::witness::v166) =>
      (case do_int_app v66 (CodePtr v269::Number j'::witness::v166) of
         NONE => Rerr (Rabort Rtype_error)
       | SOME res => Rval (res,s))
    | (IntOp v66,RefPtr v270 v271::Number j'::witness::v166) =>
      (case do_int_app v66 (RefPtr v270 v271::Number j'::witness::v166) of
         NONE => Rerr (Rabort Rtype_error)
       | SOME res => Rval (res,s))
    | (IntOp v66,v120::Word64 v241::witness::v166) =>
      (case do_int_app v66 (v120::Word64 v241::witness::v166) of
         NONE => Rerr (Rabort Rtype_error)
       | SOME res => Rval (res,s))
    | (IntOp v66,v120::Block v242 v243 v244::witness::v166) =>
      (case do_int_app v66 (v120::Block v242 v243 v244::witness::v166) of
         NONE => Rerr (Rabort Rtype_error)
       | SOME res => Rval (res,s))
    | (IntOp v66,v120::CodePtr v245::witness::v166) =>
      (case do_int_app v66 (v120::CodePtr v245::witness::v166) of
         NONE => Rerr (Rabort Rtype_error)
       | SOME res => Rval (res,s))
    | (IntOp v66,v120::RefPtr v246 v247::witness::v166) =>
      (case do_int_app v66 (v120::RefPtr v246 v247::witness::v166) of
         NONE => Rerr (Rabort Rtype_error)
       | SOME res => Rval (res,s))
    | (WordOp wordop,xs) => (case do_word_app wordop xs of NONE => Rerr (Rabort Rtype_error) | SOME res => Rval (res,s))
    | (BlockOp (Cons tag),[]) => Rval (Block 0 tag [],s)
    | (BlockOp (Cons tag),xs) => with_fresh_ts s 1 (λts s'. Rval (Block ts tag xs,check_lim s' (LENGTH xs)))
    | (BlockOp (ElemAt n),[]) => Rerr (Rabort Rtype_error)
    | (BlockOp (ElemAt n),[Number v327]) => Rerr (Rabort Rtype_error)
    | (BlockOp (ElemAt n),[Word64 v328]) => Rerr (Rabort Rtype_error)
    | (BlockOp (ElemAt n),[Block v329 tag'³' xs'⁴']) =>
      if n < LENGTH xs'⁴' then Rval (xs'⁴'❲n❳,s) else Rerr (Rabort Rtype_error)
    | (BlockOp (ElemAt n),[CodePtr v332]) => Rerr (Rabort Rtype_error)
    | (BlockOp (ElemAt n),[RefPtr v333 ptr']) =>
      (case lookup ptr' s.refs of
         NONE => Rerr (Rabort Rtype_error)
       | SOME (ValueArray xs) => if n < LENGTH xs then Rval (xs❲n❳,s) else Rerr (Rabort Rtype_error)
       | SOME (ByteArray v13 v14) => Rerr (Rabort Rtype_error)
       | SOME (Thunk v15 v16) => Rerr (Rabort Rtype_error)
       | SOME (MutBlock v17 v18 v19 v20 v21) => Rerr (Rabort Rtype_error))
    | (BlockOp (ElemAt n),v313::v317::v318) => Rerr (Rabort Rtype_error)
    | (BlockOp (TagLenEq n'' l'),[]) => Rerr (Rabort Rtype_error)
    | (BlockOp (TagLenEq n'' l'),Number v347::v338) => Rerr (Rabort Rtype_error)
    | (BlockOp (TagLenEq n'' l'),Word64 v348::v338) => Rerr (Rabort Rtype_error)
    | (BlockOp (TagLenEq n'' l'),[Block v349 tag'⁹' xs'⁸']) => Rval (Boolv (tag'⁹' = n'' ∧ LENGTH xs'⁸' = l'),s)
    | (BlockOp (TagLenEq n'' l'),Block v349 tag'⁹' xs'⁸'::v357::v358) => Rerr (Rabort Rtype_error)
    | (BlockOp (TagLenEq n'' l'),CodePtr v352::v338) => Rerr (Rabort Rtype_error)
    | (BlockOp (TagLenEq n'' l'),RefPtr v353 v354::v338) => Rerr (Rabort Rtype_error)
    | (BlockOp (LenEq l),[]) => Rerr (Rabort Rtype_error)
    | (BlockOp (LenEq l),Number v371::v362) => Rerr (Rabort Rtype_error)
    | (BlockOp (LenEq l),Word64 v372::v362) => Rerr (Rabort Rtype_error)
    | (BlockOp (LenEq l),[Block v373 tag'⁸' xs'⁷']) => Rval (Boolv (LENGTH xs'⁷' = l),s)
    | (BlockOp (LenEq l),Block v373 tag'⁸' xs'⁷'::v381::v382) => Rerr (Rabort Rtype_error)
    | (BlockOp (LenEq l),CodePtr v376::v362) => Rerr (Rabort Rtype_error)
    | (BlockOp (LenEq l),RefPtr v377 v378::v362) => Rerr (Rabort Rtype_error)
    | (BlockOp (TagEq n'),[]) => Rerr (Rabort Rtype_error)
    | (BlockOp (TagEq n'),Number v395::v386) => Rerr (Rabort Rtype_error)
    | (BlockOp (TagEq n'),Word64 v396::v386) => Rerr (Rabort Rtype_error)
    | (BlockOp (TagEq n'),[Block v397 tag'⁷' xs'⁶']) => Rval (Boolv (tag'⁷' = n'),s)
    | (BlockOp (TagEq n'),Block v397 tag'⁷' xs'⁶'::v405::v406) => Rerr (Rabort Rtype_error)
    | (BlockOp (TagEq n'),CodePtr v400::v386) => Rerr (Rabort Rtype_error)
    | (BlockOp (TagEq n'),RefPtr v401 v402::v386) => Rerr (Rabort Rtype_error)
    | (BlockOp LengthBlock,[]) => Rerr (Rabort Rtype_error)
    | (BlockOp LengthBlock,Number v419::v410) => Rerr (Rabort Rtype_error)
    | (BlockOp LengthBlock,Word64 v420::v410) => Rerr (Rabort Rtype_error)
    | (BlockOp LengthBlock,[Block v421 tag'⁴' xs'⁵']) => Rval (Number (&LENGTH xs'⁵'),s)
    | (BlockOp LengthBlock,Block v421 tag'⁴' xs'⁵'::v429::v430) => Rerr (Rabort Rtype_error)
    | (BlockOp LengthBlock,CodePtr v424::v410) => Rerr (Rabort Rtype_error)
    | (BlockOp LengthBlock,RefPtr v425 v426::v410) => Rerr (Rabort Rtype_error)
    | (BlockOp (BoolTest test),[]) => Rerr (Rabort Rtype_error)
    | (BlockOp (BoolTest test),[v1]) => Rerr (Rabort Rtype_error)
    | (BlockOp (BoolTest test),[v1; v2]) =>
      (case (dest_Boolv v1,dest_Boolv v2) of
         (NONE,v3) => Rerr (Rabort Rtype_error)
       | (SOME b1,NONE) => Rerr (Rabort Rtype_error)
       | (SOME b1,SOME b2) => Rval (Boolv (b1 ⇔ b2),s))
    | (BlockOp (BoolTest test),v1::v2::v441::v442) => Rerr (Rabort Rtype_error)
    | (BlockOp BoolNot,[]) => Rerr (Rabort Rtype_error)
    | (BlockOp BoolNot,[v1']) =>
      (case dest_Boolv v1' of NONE => Rerr (Rabort Rtype_error) | SOME b1 => Rval (Boolv (¬b1),s))
    | (BlockOp BoolNot,v1'::v449::v450) => Rerr (Rabort Rtype_error)
    | (BlockOp BoundsCheckBlock,[]) => Rerr (Rabort Rtype_error)
    | (BlockOp BoundsCheckBlock,Number v12::v3) => Rerr (Rabort Rtype_error)
    | (BlockOp BoundsCheckBlock,Word64 v13::v3) => Rerr (Rabort Rtype_error)
    | (BlockOp BoundsCheckBlock,[Block v14 tag ys]) => Rerr (Rabort Rtype_error)
    | (BlockOp BoundsCheckBlock,[Block v14 tag ys; Number i]) => Rval (Boolv (0 ≤ i ∧ i < &LENGTH ys),s)
    | (BlockOp BoundsCheckBlock,Block v14 tag ys::Number i::v42::v43) => Rerr (Rabort Rtype_error)
    | (BlockOp BoundsCheckBlock,Block v14 tag ys::Word64 v33::v23) => Rerr (Rabort Rtype_error)
    | (BlockOp BoundsCheckBlock,Block v14 tag ys::Block v34 v35 v36::v23) => Rerr (Rabort Rtype_error)
    | (BlockOp BoundsCheckBlock,Block v14 tag ys::CodePtr v37::v23) => Rerr (Rabort Rtype_error)
    | (BlockOp BoundsCheckBlock,Block v14 tag ys::RefPtr v38 v39::v23) => Rerr (Rabort Rtype_error)
    | (BlockOp BoundsCheckBlock,CodePtr v17::v3) => Rerr (Rabort Rtype_error)
    | (BlockOp BoundsCheckBlock,RefPtr v18 v19::v3) => Rerr (Rabort Rtype_error)
    | (BlockOp (ConsExtend tag'),[]) => Rerr (Rabort Rtype_error)
    | (BlockOp (ConsExtend tag'),Number v473::v456) => Rerr (Rabort Rtype_error)
    | (BlockOp (ConsExtend tag'),Word64 v474::v456) => Rerr (Rabort Rtype_error)
    | (BlockOp (ConsExtend tag'),[Block x y xs']) => Rerr (Rabort Rtype_error)
    | (BlockOp (ConsExtend tag'),[Block x y xs'; v485]) => Rerr (Rabort Rtype_error)
    | (BlockOp (ConsExtend tag'),[Block x y xs'; v485; v491]) => Rerr (Rabort Rtype_error)
    | (BlockOp (ConsExtend tag'),Block x y xs'::Number lower::Number len::Number tot::xs'') =>
      if lower < 0 ∨ len < 0 ∨ lower + len > &LENGTH xs' ∨ tot = 0 ∨ tot ≠ &LENGTH xs'' + len then
        Rerr (Rabort Rtype_error)
      else
        with_fresh_ts s 1
          (λts s'.
             (let l = xs'' ++ TAKE (Num len) (DROP (Num lower) xs') in Rval (Block ts tag' l,check_lim s' (LENGTH l))))
    | (BlockOp (ConsExtend tag'),Block x y xs'::Word64 v564::Number len::Number tot::xs'') => Rerr (Rabort Rtype_error)
    | (BlockOp (ConsExtend tag'),Block x y xs'::Block v565 v566 v567::Number len::Number tot::xs'') =>
      Rerr (Rabort Rtype_error)
    | (BlockOp (ConsExtend tag'),Block x y xs'::CodePtr v568::Number len::Number tot::xs'') => Rerr (Rabort Rtype_error)
    | (BlockOp (ConsExtend tag'),Block x y xs'::RefPtr v569 v570::Number len::Number tot::xs'') =>
      Rerr (Rabort Rtype_error)
    | (BlockOp (ConsExtend tag'),Block x y xs'::v485::Word64 v540::Number tot::xs'') => Rerr (Rabort Rtype_error)
    | (BlockOp (ConsExtend tag'),Block x y xs'::v485::Block v541 v542 v543::Number tot::xs'') =>
      Rerr (Rabort Rtype_error)
    | (BlockOp (ConsExtend tag'),Block x y xs'::v485::CodePtr v544::Number tot::xs'') => Rerr (Rabort Rtype_error)
    | (BlockOp (ConsExtend tag'),Block x y xs'::v485::RefPtr v545 v546::Number tot::xs'') => Rerr (Rabort Rtype_error)
    | (BlockOp (ConsExtend tag'),Block x y xs'::v485::v491::Word64 v516::xs'') => Rerr (Rabort Rtype_error)
    | (BlockOp (ConsExtend tag'),Block x y xs'::v485::v491::Block v517 v518 v519::xs'') => Rerr (Rabort Rtype_error)
    | (BlockOp (ConsExtend tag'),Block x y xs'::v485::v491::CodePtr v520::xs'') => Rerr (Rabort Rtype_error)
    | (BlockOp (ConsExtend tag'),Block x y xs'::v485::v491::RefPtr v521 v522::xs'') => Rerr (Rabort Rtype_error)
    | (BlockOp (ConsExtend tag'),CodePtr v478::v456) => Rerr (Rabort Rtype_error)
    | (BlockOp (ConsExtend tag'),RefPtr v479 v480::v456) => Rerr (Rabort Rtype_error)
    | (BlockOp (FromList v307),[]) => Rerr (Rabort Rtype_error)
    | (BlockOp (FromList v307),[len]) => Rerr (Rabort Rtype_error)
    | (BlockOp (FromList v307),[len; lv]) =>
      (case v_to_list lv of
         NONE => Rerr (Rabort Rtype_error)
       | SOME [] => if len = Number 0 then Rval (Block 0 v307 [],s) else Rerr (Rabort Rtype_error)
       | SOME (v6::v7) =>
         if len = Number (&LENGTH (v6::v7)) then
           with_fresh_ts s 1 (λts s'. Rval (Block ts v307 (v6::v7),check_lim s' (LENGTH (v6::v7))))
         else Rerr (Rabort Rtype_error))
    | (BlockOp (FromList v307),len::lv::v13::v14) => Rerr (Rabort Rtype_error)
    | (BlockOp ListAppend,[]) => Rerr (Rabort Rtype_error)
    | (BlockOp ListAppend,[x1]) => Rerr (Rabort Rtype_error)
    | (BlockOp ListAppend,[x1; x2]) =>
      (case (v_to_list x1,v_to_list x2) of
         (NONE,v3) => Rerr (Rabort Rtype_error)
       | (SOME xs,NONE) => Rerr (Rabort Rtype_error)
       | (SOME xs,SOME ys) => with_fresh_ts s (LENGTH xs) (λts s'. Rval (list_to_v ts x2 xs,check_lim s' 2)))
    | (BlockOp ListAppend,x1::x2::v581::v582) => Rerr (Rabort Rtype_error)
    | (BlockOp (Constant v308),xs) => Rerr (Rabort Rtype_error)
    | (BlockOp Equal,[]) => Rerr (Rabort Rtype_error)
    | (BlockOp Equal,[x1'']) => Rerr (Rabort Rtype_error)
    | (BlockOp Equal,[x1''; x2'']) =>
      (case do_cmp s.refs x1'' x2'' of
         Cmp_val n => Rval (Boolv (n = 0),s)
       | Cmp_type_error => Rerr (Rabort Rtype_error))
    | (BlockOp Equal,x1''::x2''::v593::v594) => Rerr (Rabort Rtype_error)
    | (BlockOp PolyCompare,[]) => Rerr (Rabort Rtype_error)
    | (BlockOp PolyCompare,[x1']) => Rerr (Rabort Rtype_error)
    | (BlockOp PolyCompare,[x1'; x2']) =>
      (case do_cmp s.refs x1' x2' of Cmp_val n => Rval (Number n,s) | Cmp_type_error => Rerr (Rabort Rtype_error))
    | (BlockOp PolyCompare,x1'::x2'::v605::v606) => Rerr (Rabort Rtype_error)
    | (BlockOp PtrEqual,[]) => Rerr (Rabort Rtype_error)
    | (BlockOp PtrEqual,[x1'³']) => Rerr (Rabort Rtype_error)
    | (BlockOp PtrEqual,[x1'³'; x2'³']) =>
      (case do_cmp s.refs x1'³' x2'³' of
         Cmp_val n =>
           Rval
             (Boolv (n = 0 ∧ s.ptr_eq_oracle 0 0),
              s with ptr_eq_oracle := s.ptr_eq_oracle⦇0 ↦ shift_seq 1 (s.ptr_eq_oracle 0)⦈)
       | Cmp_type_error => Rerr (Rabort Rtype_error))
    | (BlockOp PtrEqual,x1'³'::x2'³'::v617::v618) => Rerr (Rabort Rtype_error)
    | (BlockOp (EqualConst v309),[]) => Rerr (Rabort Rtype_error)
    | (BlockOp (EqualConst (Con v6 v7)),[v621]) => Rerr (Rabort Rtype_error)
    | (BlockOp (EqualConst (Int i)),[Number j]) => Rval (Boolv (i = j),s)
    | (BlockOp (EqualConst (Int i)),[Word64 v9]) => Rerr (Rabort Rtype_error)
    | (BlockOp (EqualConst (Int i)),[Block v10 v11 v12]) => Rerr (Rabort Rtype_error)
    | (BlockOp (EqualConst (Int i)),[CodePtr v13]) => Rerr (Rabort Rtype_error)
    | (BlockOp (EqualConst (Int i)),[RefPtr v14 v15]) => Rerr (Rabort Rtype_error)
    | (BlockOp (EqualConst (Str i'')),[Number v9]) => Rerr (Rabort Rtype_error)
    | (BlockOp (EqualConst (Str i'')),[Word64 v10]) => Rerr (Rabort Rtype_error)
    | (BlockOp (EqualConst (Str i'')),[Block v11 v14 v22]) => Rerr (Rabort Rtype_error)
    | (BlockOp (EqualConst (Str i'')),[CodePtr v23]) => Rerr (Rabort Rtype_error)
    | (BlockOp (EqualConst (Str i'')),[RefPtr v24 p]) =>
      (case lookup p s.refs of
         NONE => Rerr (Rabort Rtype_error)
       | SOME (ValueArray v12) => Rerr (Rabort Rtype_error)
       | SOME (ByteArray T j) => Rval (Boolv (j = MAP (n2w ∘ ORD) (explode i'')),s)
       | SOME (ByteArray F j) => Rerr (Rabort Rtype_error)
       | SOME (Thunk v15 v16) => Rerr (Rabort Rtype_error)
       | SOME (MutBlock v17 v18 v19 v20 v21) => Rerr (Rabort Rtype_error))
    | (BlockOp (EqualConst (W64 i')),[Number v8]) => Rerr (Rabort Rtype_error)
    | (BlockOp (EqualConst (W64 i')),[Word64 j]) => Rval (Boolv (i' = j),s)
    | (BlockOp (EqualConst (W64 i')),[Block v10 v11 v12]) => Rerr (Rabort Rtype_error)
    | (BlockOp (EqualConst (W64 i')),[CodePtr v13]) => Rerr (Rabort Rtype_error)
    | (BlockOp (EqualConst (W64 i')),[RefPtr v14 v15]) => Rerr (Rabort Rtype_error)
    | (BlockOp (EqualConst v309),v621::v625::v626) => Rerr (Rabort Rtype_error)
    | (BlockOp (Build parts),[]) =>
      (case do_build_const parts s.refs s.tstamps of (v,s1,ts1) => Rval (v,s with <|refs := s1; tstamps := ts1|>))
    | (BlockOp (Build parts),v629::v630) => Rerr (Rabort Rtype_error)
    | (GlobOp (Global v633),[]) =>
      (case s.global of
         NONE => Rerr (Rabort Rtype_error)
       | SOME ptr =>
         case lookup ptr s.refs of
           NONE => Rerr (Rabort Rtype_error)
         | SOME (ValueArray xs) => if v633 < LENGTH xs then Rval (xs❲v633❳,s) else Rerr (Rabort Rtype_error)
         | SOME (ByteArray v13 v14) => Rerr (Rabort Rtype_error)
         | SOME (Thunk v15 v16) => Rerr (Rabort Rtype_error)
         | SOME (MutBlock v17 v18 v19 v20 v21) => Rerr (Rabort Rtype_error))
    | (GlobOp (Global v633),v3::v4) => Rerr (Rabort Rtype_error)
    | (GlobOp (SetGlobal v634),[]) => Rerr (Rabort Rtype_error)
    | (GlobOp (SetGlobal v634),[x]) =>
      (case s.global of
         NONE => Rerr (Rabort Rtype_error)
       | SOME ptr =>
         case lookup ptr s.refs of
           NONE => Rerr (Rabort Rtype_error)
         | SOME (ValueArray xs) =>
           if v634 < LENGTH xs then Rval (Unit,s with refs := insert ptr (ValueArray xs❲v634 ↦ x❳) s.refs)
           else Rerr (Rabort Rtype_error)
         | SOME (ByteArray v13 v14) => Rerr (Rabort Rtype_error)
         | SOME (Thunk v15 v16) => Rerr (Rabort Rtype_error)
         | SOME (MutBlock v17 v18 v19 v20 v21) => Rerr (Rabort Rtype_error))
    | (GlobOp (SetGlobal v634),x::v7::v8) => Rerr (Rabort Rtype_error)
    | (GlobOp AllocGlobal,xs) => Rerr (Rabort Rtype_error)
    | (GlobOp GlobalsPtr,[]) => (case s.global of NONE => Rerr (Rabort Rtype_error) | SOME p => Rval (RefPtr T p,s))
    | (GlobOp GlobalsPtr,v2::v3) => Rerr (Rabort Rtype_error)
    | (GlobOp SetGlobalsPtr,[]) => Rerr (Rabort Rtype_error)
    | (GlobOp SetGlobalsPtr,Number v12::v3) => Rerr (Rabort Rtype_error)
    | (GlobOp SetGlobalsPtr,Word64 v13::v3) => Rerr (Rabort Rtype_error)
    | (GlobOp SetGlobalsPtr,Block v14 v15 v16::v3) => Rerr (Rabort Rtype_error)
    | (GlobOp SetGlobalsPtr,CodePtr v17::v3) => Rerr (Rabort Rtype_error)
    | (GlobOp SetGlobalsPtr,[RefPtr T p]) => Rval (Unit,s with global := SOME p)
    | (GlobOp SetGlobalsPtr,RefPtr T p::v22::v23) => Rerr (Rabort Rtype_error)
    | (GlobOp SetGlobalsPtr,RefPtr F p::v3) => Rerr (Rabort Rtype_error)
    | (MemOp Ref,xs) =>
      (let ptr = LEAST ptr. ptr ∉ domain s.refs in Rval (RefPtr T ptr,s with refs := insert ptr (ValueArray xs) s.refs))
    | (MemOp Update,[]) => Rerr (Rabort Rtype_error)
    | (MemOp Update,Number v665::v656) => Rerr (Rabort Rtype_error)
    | (MemOp Update,Word64 v666::v656) => Rerr (Rabort Rtype_error)
    | (MemOp Update,Block v667 v668 v669::v656) => Rerr (Rabort Rtype_error)
    | (MemOp Update,CodePtr v670::v656) => Rerr (Rabort Rtype_error)
    | (MemOp Update,[RefPtr v671 ptr'⁹']) => Rerr (Rabort Rtype_error)
    | (MemOp Update,[RefPtr v671 ptr'⁹'; v675]) => Rerr (Rabort Rtype_error)
    | (MemOp Update,[RefPtr v671 ptr'⁹'; Number i'⁶'; x']) =>
      (case lookup ptr'⁹' s.refs of
         NONE => Rerr (Rabort Rtype_error)
       | SOME (ValueArray xs) =>
         if 0 ≤ i'⁶' ∧ i'⁶' < &LENGTH xs then
           Rval (Unit,s with refs := insert ptr'⁹' (ValueArray xs❲Num i'⁶' ↦ x'❳) s.refs)
         else Rerr (Rabort Rtype_error)
       | SOME (ByteArray v13 v14) => Rerr (Rabort Rtype_error)
       | SOME (Thunk v15 v16) => Rerr (Rabort Rtype_error)
       | SOME (MutBlock v17 v18 v19 v20 v21) => Rerr (Rabort Rtype_error))
    | (MemOp Update,RefPtr v671 ptr'⁹'::Number i'⁶'::x'::v699::v700) => Rerr (Rabort Rtype_error)
    | (MemOp Update,RefPtr v671 ptr'⁹'::Word64 v690::x'::v680) => Rerr (Rabort Rtype_error)
    | (MemOp Update,RefPtr v671 ptr'⁹'::Block v691 v692 v693::x'::v680) => Rerr (Rabort Rtype_error)
    | (MemOp Update,RefPtr v671 ptr'⁹'::CodePtr v694::x'::v680) => Rerr (Rabort Rtype_error)
    | (MemOp Update,RefPtr v671 ptr'⁹'::RefPtr v695 v696::x'::v680) => Rerr (Rabort Rtype_error)
    | (MemOp El,[]) => Rerr (Rabort Rtype_error)
    | (MemOp El,[v703]) => Rerr (Rabort Rtype_error)
    | (MemOp El,[Number v737; Number i]) => Rerr (Rabort Rtype_error)
    | (MemOp El,[Word64 v738; Number i]) => Rerr (Rabort Rtype_error)
    | (MemOp El,[Block v739 tag'' xs'³'; Number i]) =>
      if 0 ≤ i ∧ Num i < LENGTH xs'³' then Rval (xs'³'❲Num i❳,s) else Rerr (Rabort Rtype_error)
    | (MemOp El,[CodePtr v742; Number i]) => Rerr (Rabort Rtype_error)
    | (MemOp El,[RefPtr v743 ptr; Number i]) =>
      (case lookup ptr s.refs of
         NONE => Rerr (Rabort Rtype_error)
       | SOME (ValueArray xs) => if 0 ≤ i ∧ i < &LENGTH xs then Rval (xs❲Num i❳,s) else Rerr (Rabort Rtype_error)
       | SOME (ByteArray v13 v14) => Rerr (Rabort Rtype_error)
       | SOME (Thunk v15 v16) => Rerr (Rabort Rtype_error)
       | SOME (MutBlock v17 v18 v19 v20 v21) => Rerr (Rabort Rtype_error))
    | (MemOp El,v703::Number i::v727::v728) => Rerr (Rabort Rtype_error)
    | (MemOp El,v703::Word64 v718::v708) => Rerr (Rabort Rtype_error)
    | (MemOp El,v703::Block v719 v720 v721::v708) => Rerr (Rabort Rtype_error)
    | (MemOp El,v703::CodePtr v722::v708) => Rerr (Rabort Rtype_error)
    | (MemOp El,v703::RefPtr v723 v724::v708) => Rerr (Rabort Rtype_error)
    | (MemOp Length,[]) => Rerr (Rabort Rtype_error)
    | (MemOp Length,Number v757::v748) => Rerr (Rabort Rtype_error)
    | (MemOp Length,Word64 v758::v748) => Rerr (Rabort Rtype_error)
    | (MemOp Length,Block v759 v760 v761::v748) => Rerr (Rabort Rtype_error)
    | (MemOp Length,CodePtr v762::v748) => Rerr (Rabort Rtype_error)
    | (MemOp Length,[RefPtr v763 ptr'']) =>
      (case lookup ptr'' s.refs of
         NONE => Rerr (Rabort Rtype_error)
       | SOME (ValueArray xs) => Rval (Number (&LENGTH xs),s)
       | SOME (ByteArray v13 v14) => Rerr (Rabort Rtype_error)
       | SOME (Thunk v15 v16) => Rerr (Rabort Rtype_error)
       | SOME (MutBlock v17 v18 v19 v20 v21) => Rerr (Rabort Rtype_error))
    | (MemOp Length,RefPtr v763 ptr''::v767::v768) => Rerr (Rabort Rtype_error)
    | (MemOp LengthByte,[]) => Rerr (Rabort Rtype_error)
    | (MemOp LengthByte,Number v781::v772) => Rerr (Rabort Rtype_error)
    | (MemOp LengthByte,Word64 v782::v772) => Rerr (Rabort Rtype_error)
    | (MemOp LengthByte,Block v783 v784 v785::v772) => Rerr (Rabort Rtype_error)
    | (MemOp LengthByte,CodePtr v786::v772) => Rerr (Rabort Rtype_error)
    | (MemOp LengthByte,[RefPtr v787 ptr'³']) =>
      (case lookup ptr'³' s.refs of
         NONE => Rerr (Rabort Rtype_error)
       | SOME (ValueArray v12) => Rerr (Rabort Rtype_error)
       | SOME (ByteArray v13 xs) => Rval (Number (&LENGTH xs),s)
       | SOME (Thunk v15 v16) => Rerr (Rabort Rtype_error)
       | SOME (MutBlock v17 v18 v19 v20 v21) => Rerr (Rabort Rtype_error))
    | (MemOp LengthByte,RefPtr v787 ptr'³'::v791::v792) => Rerr (Rabort Rtype_error)
    | (MemOp (RefByte v644),[]) => Rerr (Rabort Rtype_error)
    | (MemOp (RefByte v644),[Number i]) => Rerr (Rabort Rtype_error)
    | (MemOp (RefByte v644),[Number i; Number b]) =>
      if 0 ≤ i ∧ ∃w. b = &w2n w then
        (let
           ptr = LEAST ptr. ptr ∉ domain s.refs
         in
           Rval (RefPtr T ptr,s with refs := insert ptr (ByteArray v644 (REPLICATE (Num i) (i2w b))) s.refs))
      else Rerr (Rabort Rtype_error)
    | (MemOp (RefByte v644),Number i::Number b::v42::v43) => Rerr (Rabort Rtype_error)
    | (MemOp (RefByte v644),Number i::Word64 v33::v23) => Rerr (Rabort Rtype_error)
    | (MemOp (RefByte v644),Number i::Block v34 v35 v36::v23) => Rerr (Rabort Rtype_error)
    | (MemOp (RefByte v644),Number i::CodePtr v37::v23) => Rerr (Rabort Rtype_error)
    | (MemOp (RefByte v644),Number i::RefPtr v38 v39::v23) => Rerr (Rabort Rtype_error)
    | (MemOp (RefByte v644),Word64 v13::v3) => Rerr (Rabort Rtype_error)
    | (MemOp (RefByte v644),Block v14 v15 v16::v3) => Rerr (Rabort Rtype_error)
    | (MemOp (RefByte v644),CodePtr v17::v3) => Rerr (Rabort Rtype_error)
    | (MemOp (RefByte v644),RefPtr v18 v19::v3) => Rerr (Rabort Rtype_error)
    | (MemOp RefArray,[]) => Rerr (Rabort Rtype_error)
    | (MemOp RefArray,[v795]) => Rerr (Rabort Rtype_error)
    | (MemOp RefArray,[Number i'; v]) =>
      if 0 ≤ i' then
        (let
           ptr = LEAST ptr. ptr ∉ domain s.refs
         in
           Rval (RefPtr T ptr,s with refs := insert ptr (ValueArray (REPLICATE (Num i') v)) s.refs))
      else Rerr (Rabort Rtype_error)
    | (MemOp RefArray,Number i'::v::v819::v820) => Rerr (Rabort Rtype_error)
    | (MemOp RefArray,Word64 v810::v::v800) => Rerr (Rabort Rtype_error)
    | (MemOp RefArray,Block v811 v812 v813::v::v800) => Rerr (Rabort Rtype_error)
    | (MemOp RefArray,CodePtr v814::v::v800) => Rerr (Rabort Rtype_error)
    | (MemOp RefArray,RefPtr v815 v816::v::v800) => Rerr (Rabort Rtype_error)
    | (MemOp (ScanByte neq),[]) => Rerr (Rabort Rtype_error)
    | (MemOp (ScanByte neq),[v823]) => Rerr (Rabort Rtype_error)
    | (MemOp (ScanByte neq),[v823; v827]) => Rerr (Rabort Rtype_error)
    | (MemOp (ScanByte neq),[v823; v827; v831]) => Rerr (Rabort Rtype_error)
    | (MemOp (ScanByte neq),v823::v827::v831::Number v845::v836) => Rerr (Rabort Rtype_error)
    | (MemOp (ScanByte neq),v823::v827::v831::Word64 v846::v836) => Rerr (Rabort Rtype_error)
    | (MemOp (ScanByte neq),v823::v827::v831::Block v847 v848 v849::v836) => Rerr (Rabort Rtype_error)
    | (MemOp (ScanByte neq),v823::v827::v831::CodePtr v850::v836) => Rerr (Rabort Rtype_error)
    | (MemOp (ScanByte neq),[Number start; Number end; Number b; RefPtr v851 ptr'⁴']) =>
      (case lookup ptr'⁴' s.refs of
         NONE => Rerr (Rabort Rtype_error)
       | SOME (ValueArray v12) => Rerr (Rabort Rtype_error)
       | SOME (ByteArray v13 ws) =>
         if 0 ≤ start ∧ start ≤ &LENGTH ws ∧ 0 ≤ end ∧ end ≤ &LENGTH ws ∧ 0 ≤ b ∧ b < 256 then
           Rval
             (Number
                (&if Num end ≤ Num start then Num end
                 else Num start + LENGTH (FST (SPLITP (λw. w = i2w b ⇔ ¬neq) (DROP (Num start) (TAKE (Num end) ws))))),s)
         else Rerr (Rabort Rtype_error)
       | SOME (Thunk v15 v16) => Rerr (Rabort Rtype_error)
       | SOME (MutBlock v17 v18 v19 v20 v21) => Rerr (Rabort Rtype_error))
    | (MemOp (ScanByte neq),Number start::Number end::Number b::RefPtr v851 ptr'⁴'::v903::v904) =>
      Rerr (Rabort Rtype_error)
    | (MemOp (ScanByte neq),Word64 v894::Number end::Number b::RefPtr v851 ptr'⁴'::v836) => Rerr (Rabort Rtype_error)
    | (MemOp (ScanByte neq),Block v895 v896 v897::Number end::Number b::RefPtr v851 ptr'⁴'::v836) =>
      Rerr (Rabort Rtype_error)
    | (MemOp (ScanByte neq),CodePtr v898::Number end::Number b::RefPtr v851 ptr'⁴'::v836) => Rerr (Rabort Rtype_error)
    | (MemOp (ScanByte neq),RefPtr v899 v900::Number end::Number b::RefPtr v851 ptr'⁴'::v836) =>
      Rerr (Rabort Rtype_error)
    | (MemOp (ScanByte neq),v823::Word64 v878::Number b::RefPtr v851 ptr'⁴'::v836) => Rerr (Rabort Rtype_error)
    | (MemOp (ScanByte neq),v823::Block v879 v880 v881::Number b::RefPtr v851 ptr'⁴'::v836) => Rerr (Rabort Rtype_error)
    | (MemOp (ScanByte neq),v823::CodePtr v882::Number b::RefPtr v851 ptr'⁴'::v836) => Rerr (Rabort Rtype_error)
    | (MemOp (ScanByte neq),v823::RefPtr v883 v884::Number b::RefPtr v851 ptr'⁴'::v836) => Rerr (Rabort Rtype_error)
    | (MemOp (ScanByte neq),v823::v827::Word64 v862::RefPtr v851 ptr'⁴'::v836) => Rerr (Rabort Rtype_error)
    | (MemOp (ScanByte neq),v823::v827::Block v863 v864 v865::RefPtr v851 ptr'⁴'::v836) => Rerr (Rabort Rtype_error)
    | (MemOp (ScanByte neq),v823::v827::CodePtr v866::RefPtr v851 ptr'⁴'::v836) => Rerr (Rabort Rtype_error)
    | (MemOp (ScanByte neq),v823::v827::RefPtr v867 v868::RefPtr v851 ptr'⁴'::v836) => Rerr (Rabort Rtype_error)
    | (MemOp DerefByte,[]) => Rerr (Rabort Rtype_error)
    | (MemOp DerefByte,Number v917::v908) => Rerr (Rabort Rtype_error)
    | (MemOp DerefByte,Word64 v918::v908) => Rerr (Rabort Rtype_error)
    | (MemOp DerefByte,Block v919 v920 v921::v908) => Rerr (Rabort Rtype_error)
    | (MemOp DerefByte,CodePtr v922::v908) => Rerr (Rabort Rtype_error)
    | (MemOp DerefByte,[RefPtr v923 ptr'⁵']) => Rerr (Rabort Rtype_error)
    | (MemOp DerefByte,[RefPtr v923 ptr'⁵'; Number i'']) =>
      (case lookup ptr'⁵' s.refs of
         NONE => Rerr (Rabort Rtype_error)
       | SOME (ValueArray v12) => Rerr (Rabort Rtype_error)
       | SOME (ByteArray v13 ws) =>
         if 0 ≤ i'' ∧ i'' < &LENGTH ws then Rval (Number (&w2n ws❲Num i''❳),s) else Rerr (Rabort Rtype_error)
       | SOME (Thunk v15 v16) => Rerr (Rabort Rtype_error)
       | SOME (MutBlock v17 v18 v19 v20 v21) => Rerr (Rabort Rtype_error))
    | (MemOp DerefByte,RefPtr v923 ptr'⁵'::Number i''::v947::v948) => Rerr (Rabort Rtype_error)
    | (MemOp DerefByte,RefPtr v923 ptr'⁵'::Word64 v938::v928) => Rerr (Rabort Rtype_error)
    | (MemOp DerefByte,RefPtr v923 ptr'⁵'::Block v939 v940 v941::v928) => Rerr (Rabort Rtype_error)
    | (MemOp DerefByte,RefPtr v923 ptr'⁵'::CodePtr v942::v928) => Rerr (Rabort Rtype_error)
    | (MemOp DerefByte,RefPtr v923 ptr'⁵'::RefPtr v943 v944::v928) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateByte,[]) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateByte,Number v961::v952) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateByte,Word64 v962::v952) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateByte,Block v963 v964 v965::v952) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateByte,CodePtr v966::v952) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateByte,[RefPtr v967 ptr'⁷']) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateByte,[RefPtr v967 ptr'⁷'; v971]) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateByte,[RefPtr v967 ptr'⁷'; Number i'⁴'; Number b']) =>
      (case lookup ptr'⁷' s.refs of
         NONE => Rerr (Rabort Rtype_error)
       | SOME (ValueArray v12) => Rerr (Rabort Rtype_error)
       | SOME (ByteArray f bs) =>
         if 0 ≤ i'⁴' ∧ i'⁴' < &LENGTH bs ∧ ∃w. b' = &w2n w then
           Rval (Unit,s with refs := insert ptr'⁷' (ByteArray f bs❲Num i'⁴' ↦ i2w b'❳) s.refs)
         else Rerr (Rabort Rtype_error)
       | SOME (Thunk v15 v16) => Rerr (Rabort Rtype_error)
       | SOME (MutBlock v17 v18 v19 v20 v21) => Rerr (Rabort Rtype_error))
    | (MemOp UpdateByte,RefPtr v967 ptr'⁷'::Number i'⁴'::Number b'::v1011::v1012) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateByte,RefPtr v967 ptr'⁷'::Word64 v1002::Number b'::v976) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateByte,RefPtr v967 ptr'⁷'::Block v1003 v1004 v1005::Number b'::v976) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateByte,RefPtr v967 ptr'⁷'::CodePtr v1006::Number b'::v976) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateByte,RefPtr v967 ptr'⁷'::RefPtr v1007 v1008::Number b'::v976) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateByte,RefPtr v967 ptr'⁷'::v971::Word64 v986::v976) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateByte,RefPtr v967 ptr'⁷'::v971::Block v987 v988 v989::v976) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateByte,RefPtr v967 ptr'⁷'::v971::CodePtr v990::v976) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateByte,RefPtr v967 ptr'⁷'::v971::RefPtr v991 v992::v976) => Rerr (Rabort Rtype_error)
    | (MemOp DerefBit,[]) => Rerr (Rabort Rtype_error)
    | (MemOp DerefBit,Number v1025::v1016) => Rerr (Rabort Rtype_error)
    | (MemOp DerefBit,Word64 v1026::v1016) => Rerr (Rabort Rtype_error)
    | (MemOp DerefBit,Block v1027 v1028 v1029::v1016) => Rerr (Rabort Rtype_error)
    | (MemOp DerefBit,CodePtr v1030::v1016) => Rerr (Rabort Rtype_error)
    | (MemOp DerefBit,[RefPtr v1031 ptr'⁶']) => Rerr (Rabort Rtype_error)
    | (MemOp DerefBit,[RefPtr v1031 ptr'⁶'; Number i'³']) =>
      (case lookup ptr'⁶' s.refs of
         NONE => Rerr (Rabort Rtype_error)
       | SOME (ValueArray v12) => Rerr (Rabort Rtype_error)
       | SOME (ByteArray v13 ws) =>
         if 0 ≤ i'³' ∧ i'³' < 8 * &LENGTH ws then Rval (Block 0 (b2n (ws❲Num i'³' DIV 8❳ ' (Num i'³' MOD 8))) [],s)
         else Rerr (Rabort Rtype_error)
       | SOME (Thunk v15 v16) => Rerr (Rabort Rtype_error)
       | SOME (MutBlock v17 v18 v19 v20 v21) => Rerr (Rabort Rtype_error))
    | (MemOp DerefBit,RefPtr v1031 ptr'⁶'::Number i'³'::v1055::v1056) => Rerr (Rabort Rtype_error)
    | (MemOp DerefBit,RefPtr v1031 ptr'⁶'::Word64 v1046::v1036) => Rerr (Rabort Rtype_error)
    | (MemOp DerefBit,RefPtr v1031 ptr'⁶'::Block v1047 v1048 v1049::v1036) => Rerr (Rabort Rtype_error)
    | (MemOp DerefBit,RefPtr v1031 ptr'⁶'::CodePtr v1050::v1036) => Rerr (Rabort Rtype_error)
    | (MemOp DerefBit,RefPtr v1031 ptr'⁶'::RefPtr v1051 v1052::v1036) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateBit,[]) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateBit,Number v1069::v1060) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateBit,Word64 v1070::v1060) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateBit,Block v1071 v1072 v1073::v1060) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateBit,CodePtr v1074::v1060) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateBit,[RefPtr v1075 ptr'⁸']) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateBit,[RefPtr v1075 ptr'⁸'; v1079]) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateBit,[RefPtr v1075 ptr'⁸'; Number i'⁵'; v']) =>
      (case (lookup ptr'⁸' s.refs,dest_Boolv v') of
         (NONE,v3) => Rerr (Rabort Rtype_error)
       | (SOME (ValueArray v16),v3) => Rerr (Rabort Rtype_error)
       | (SOME (ByteArray f bs),NONE) => Rerr (Rabort Rtype_error)
       | (SOME (ByteArray f bs),SOME b) =>
         if 0 ≤ i'⁵' ∧ i'⁵' < 8 * &LENGTH bs then
           Rval
             (Unit,
              s with
              refs := insert ptr'⁸' (ByteArray f bs❲Num i'⁵' DIV 8 ↦ (Num i'⁵' MOD 8 :+ b) bs❲Num i'⁵' DIV 8❳❳) s.refs)
         else Rerr (Rabort Rtype_error)
       | (SOME (Thunk v19 v20),v3) => Rerr (Rabort Rtype_error)
       | (SOME (MutBlock v21 v22 v23 v24 v25),v3) => Rerr (Rabort Rtype_error))
    | (MemOp UpdateBit,RefPtr v1075 ptr'⁸'::Number i'⁵'::v'::v1103::v1104) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateBit,RefPtr v1075 ptr'⁸'::Word64 v1094::v'::v1084) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateBit,RefPtr v1075 ptr'⁸'::Block v1095 v1096 v1097::v'::v1084) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateBit,RefPtr v1075 ptr'⁸'::CodePtr v1098::v'::v1084) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateBit,RefPtr v1075 ptr'⁸'::RefPtr v1099 v1100::v'::v1084) => Rerr (Rabort Rtype_error)
    | (MemOp ConcatByteVec,xs) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord v646),[]) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord v646),[v1107]) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord v646),[v1107; v1111]) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord T),[Number v1161; Number srcoff''; Number len'³']) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord T),[Word64 v1162; Number srcoff''; Number len'³']) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord T),[Block ts' tag'⁶' ws'; Number srcoff''; Number len'³']) =>
      (case copy_array (ws',srcoff'') len'³' NONE of
         NONE => Rerr (Rabort Rtype_error)
       | SOME [] => Rval (Block 0 0 [],s)
       | SOME ds => with_fresh_ts s 1 (λts next. Rval (Block ts 0 ds,next)))
    | (MemOp (CopyWord T),[CodePtr v1166; Number srcoff''; Number len'³']) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord T),[RefPtr v1167 src'³'; Number srcoff''; Number len'³']) =>
      (case lookup src'³' s.refs of
         NONE => Rerr (Rabort Rtype_error)
       | SOME (ValueArray ws) =>
         (case copy_array (ws,srcoff'') len'³' NONE of
            NONE => Rerr (Rabort Rtype_error)
          | SOME [] => Rval (Block 0 0 [],s)
          | SOME ds => with_fresh_ts s 1 (λts next. Rval (Block ts 0 ds,next)))
       | SOME (ByteArray v13 v14) => Rerr (Rabort Rtype_error)
       | SOME (Thunk v15 v16) => Rerr (Rabort Rtype_error)
       | SOME (MutBlock v17 v18 v19 v20 v21) => Rerr (Rabort Rtype_error))
    | (MemOp (CopyWord F),[v1107; Number srcoff''; Number len'³']) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord v646),[v1107; Word64 v1146; Number len'³']) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord v646),[v1107; Block v1147 v1148 v1149; Number len'³']) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord v646),[v1107; CodePtr v1150; Number len'³']) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord v646),[v1107; RefPtr v1151 v1152; Number len'³']) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord v646),[v1107; v1111; Word64 v1130]) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord v646),[v1107; v1111; Block v1131 v1132 v1133]) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord v646),[v1107; v1111; CodePtr v1134]) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord v646),[v1107; v1111; RefPtr v1135 v1136]) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord v646),v1107::v1111::v1115::Number v1177::v1120) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord v646),v1107::v1111::v1115::Word64 v1178::v1120) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord v646),v1107::v1111::v1115::Block v1179 v1180 v1181::v1120) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord v646),v1107::v1111::v1115::CodePtr v1182::v1120) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord v646),[v1107; v1111; v1115; RefPtr v1183 dst']) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord T),[v1107; Number srcoff'; Number len''; RefPtr v1183 dst'; Number dstoff]) =>
      Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord F),[Number v1249; Number srcoff'; Number len''; RefPtr v1183 dst'; Number dstoff]) =>
      Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord F),[Word64 v1250; Number srcoff'; Number len''; RefPtr v1183 dst'; Number dstoff]) =>
      Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord F),[Block ts tag'⁵' ws; Number srcoff'; Number len''; RefPtr v1183 dst'; Number dstoff]) =>
      (case lookup dst' s.refs of
         NONE => Rerr (Rabort Rtype_error)
       | SOME (ValueArray ds) =>
         (case copy_array (ws,srcoff') len'' (SOME (ds,dstoff)) of
            NONE => Rerr (Rabort Rtype_error)
          | SOME ds => Rval (Unit,s with refs := insert dst' (ValueArray ds) s.refs))
       | SOME (ByteArray v13 v14) => Rerr (Rabort Rtype_error)
       | SOME (Thunk v15 v16) => Rerr (Rabort Rtype_error)
       | SOME (MutBlock v17 v18 v19 v20 v21) => Rerr (Rabort Rtype_error))
    | (MemOp (CopyWord F),[CodePtr v1254; Number srcoff'; Number len''; RefPtr v1183 dst'; Number dstoff]) =>
      Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord F),[RefPtr v1255 src''; Number srcoff'; Number len''; RefPtr v1183 dst'; Number dstoff]) =>
      (case (lookup src'' s.refs,lookup dst' s.refs) of
         (NONE,v3) => Rerr (Rabort Rtype_error)
       | (SOME (ValueArray ws),NONE) => Rerr (Rabort Rtype_error)
       | (SOME (ValueArray ws),SOME (ValueArray ds)) =>
         (case copy_array (ws,srcoff') len'' (SOME (ds,dstoff)) of
            NONE => Rerr (Rabort Rtype_error)
          | SOME ds => Rval (Unit,s with refs := insert dst' (ValueArray ds) s.refs))
       | (SOME (ValueArray ws),SOME (ByteArray v39 v40)) => Rerr (Rabort Rtype_error)
       | (SOME (ValueArray ws),SOME (Thunk v41 v42)) => Rerr (Rabort Rtype_error)
       | (SOME (ValueArray ws),SOME (MutBlock v43 v44 v45 v46 v47)) => Rerr (Rabort Rtype_error)
       | (SOME (ByteArray v17 v18),v3) => Rerr (Rabort Rtype_error)
       | (SOME (Thunk v19 v20),v3) => Rerr (Rabort Rtype_error)
       | (SOME (MutBlock v21 v22 v23 v24 v25),v3) => Rerr (Rabort Rtype_error))
    | (MemOp (CopyWord v646),v1107::Number srcoff'::Number len''::RefPtr v1183 dst'::Number dstoff::v1239::v1240) =>
      Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord v646),v1107::Word64 v1230::Number len''::RefPtr v1183 dst'::Number dstoff::v1188) =>
      Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord v646),v1107::Block v1231 v1232 v1233::Number len''::RefPtr v1183 dst'::Number dstoff::v1188) =>
      Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord v646),v1107::CodePtr v1234::Number len''::RefPtr v1183 dst'::Number dstoff::v1188) =>
      Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord v646),v1107::RefPtr v1235 v1236::Number len''::RefPtr v1183 dst'::Number dstoff::v1188) =>
      Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord v646),v1107::v1111::Word64 v1214::RefPtr v1183 dst'::Number dstoff::v1188) =>
      Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord v646),v1107::v1111::Block v1215 v1216 v1217::RefPtr v1183 dst'::Number dstoff::v1188) =>
      Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord v646),v1107::v1111::CodePtr v1218::RefPtr v1183 dst'::Number dstoff::v1188) =>
      Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord v646),v1107::v1111::RefPtr v1219 v1220::RefPtr v1183 dst'::Number dstoff::v1188) =>
      Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord v646),v1107::v1111::v1115::RefPtr v1183 dst'::Word64 v1198::v1188) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord v646),v1107::v1111::v1115::RefPtr v1183 dst'::Block v1199 v1200 v1201::v1188) =>
      Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord v646),v1107::v1111::v1115::RefPtr v1183 dst'::CodePtr v1202::v1188) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyWord v646),v1107::v1111::v1115::RefPtr v1183 dst'::RefPtr v1203 v1204::v1188) =>
      Rerr (Rabort Rtype_error)
    | (MemOp (CopyByte v647),[]) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyByte v647),Number v1269::v1260) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyByte v647),Word64 v1270::v1260) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyByte v647),Block v1271 v1272 v1273::v1260) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyByte v647),CodePtr v1274::v1260) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyByte v647),[RefPtr v1275 src']) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyByte v647),[RefPtr v1275 src'; v1279]) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyByte T),[RefPtr v1275 src'; Number srcoff; Number len']) =>
      (case lookup src' s.refs of
         NONE => Rerr (Rabort Rtype_error)
       | SOME (ValueArray v12) => Rerr (Rabort Rtype_error)
       | SOME (ByteArray v13 ws) =>
         (case copy_array (ws,srcoff) len' NONE of
            NONE => Rerr (Rabort Rtype_error)
          | SOME ds =>
            (let
               ptr = LEAST ptr. ptr ∉ domain s.refs
             in
               Rval (RefPtr T ptr,s with refs := insert ptr (ByteArray T ds) s.refs)))
       | SOME (Thunk v15 v16) => Rerr (Rabort Rtype_error)
       | SOME (MutBlock v17 v18 v19 v20 v21) => Rerr (Rabort Rtype_error))
    | (MemOp (CopyByte F),[RefPtr v1275 src'; Number srcoff; Number len']) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyByte v647),[RefPtr v1275 src'; Word64 v1314; Number len']) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyByte v647),[RefPtr v1275 src'; Block v1315 v1316 v1317; Number len']) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyByte v647),[RefPtr v1275 src'; CodePtr v1318; Number len']) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyByte v647),[RefPtr v1275 src'; RefPtr v1319 v1320; Number len']) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyByte v647),[RefPtr v1275 src'; v1279; Word64 v1298]) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyByte v647),[RefPtr v1275 src'; v1279; Block v1299 v1300 v1301]) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyByte v647),[RefPtr v1275 src'; v1279; CodePtr v1302]) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyByte v647),[RefPtr v1275 src'; v1279; RefPtr v1303 v1304]) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyByte v647),RefPtr v1275 src'::v1279::v1283::Number v1329::v1288) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyByte v647),RefPtr v1275 src'::v1279::v1283::Word64 v1330::v1288) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyByte v647),RefPtr v1275 src'::v1279::v1283::Block v1331 v1332 v1333::v1288) =>
      Rerr (Rabort Rtype_error)
    | (MemOp (CopyByte v647),RefPtr v1275 src'::v1279::v1283::CodePtr v1334::v1288) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyByte v647),[RefPtr v1275 src'; v1279; v1283; RefPtr v1335 dst'']) => Rerr (Rabort Rtype_error)
    | (MemOp (CopyByte T),[RefPtr v1275 src'; Number srcoff'³'; Number len'⁴'; RefPtr v1335 dst''; Number dstoff']) =>
      Rerr (Rabort Rtype_error)
    | (MemOp (CopyByte F),[RefPtr v1275 src'; Number srcoff'³'; Number len'⁴'; RefPtr v1335 dst''; Number dstoff']) =>
      (case (lookup src' s.refs,lookup dst'' s.refs) of
         (NONE,v3) => Rerr (Rabort Rtype_error)
       | (SOME (ValueArray v16),v3) => Rerr (Rabort Rtype_error)
       | (SOME (ByteArray v17 ws),NONE) => Rerr (Rabort Rtype_error)
       | (SOME (ByteArray v17 ws),SOME (ValueArray v38)) => Rerr (Rabort Rtype_error)
       | (SOME (ByteArray v17 ws),SOME (ByteArray fl ds)) =>
         (case copy_array (ws,srcoff'³') len'⁴' (SOME (ds,dstoff')) of
            NONE => Rerr (Rabort Rtype_error)
          | SOME ds => Rval (Unit,s with refs := insert dst'' (ByteArray fl ds) s.refs))
       | (SOME (ByteArray v17 ws),SOME (Thunk v41 v42)) => Rerr (Rabort Rtype_error)
       | (SOME (ByteArray v17 ws),SOME (MutBlock v43 v44 v45 v46 v47)) => Rerr (Rabort Rtype_error)
       | (SOME (Thunk v19 v20),v3) => Rerr (Rabort Rtype_error)
       | (SOME (MutBlock v21 v22 v23 v24 v25),v3) => Rerr (Rabort Rtype_error))
    | (MemOp (CopyByte v647),
     RefPtr v1275 src'::Number srcoff'³'::Number len'⁴'::RefPtr v1335 dst''::Number dstoff'::v1391::v1392) =>
      Rerr (Rabort Rtype_error)
    | (MemOp (CopyByte v647),RefPtr v1275 src'::Word64 v1382::Number len'⁴'::RefPtr v1335 dst''::Number dstoff'::v1340) =>
      Rerr (Rabort Rtype_error)
    | (MemOp (CopyByte v647),
     RefPtr v1275 src'::Block v1383 v1384 v1385::Number len'⁴'::RefPtr v1335 dst''::Number dstoff'::v1340) =>
      Rerr (Rabort Rtype_error)
    | (MemOp (CopyByte v647),RefPtr v1275 src'::CodePtr v1386::Number len'⁴'::RefPtr v1335 dst''::Number dstoff'::v1340) =>
      Rerr (Rabort Rtype_error)
    | (MemOp (CopyByte v647),
     RefPtr v1275 src'::RefPtr v1387 v1388::Number len'⁴'::RefPtr v1335 dst''::Number dstoff'::v1340) =>
      Rerr (Rabort Rtype_error)
    | (MemOp (CopyByte v647),RefPtr v1275 src'::v1279::Word64 v1366::RefPtr v1335 dst''::Number dstoff'::v1340) =>
      Rerr (Rabort Rtype_error)
    | (MemOp (CopyByte v647),
     RefPtr v1275 src'::v1279::Block v1367 v1368 v1369::RefPtr v1335 dst''::Number dstoff'::v1340) =>
      Rerr (Rabort Rtype_error)
    | (MemOp (CopyByte v647),RefPtr v1275 src'::v1279::CodePtr v1370::RefPtr v1335 dst''::Number dstoff'::v1340) =>
      Rerr (Rabort Rtype_error)
    | (MemOp (CopyByte v647),RefPtr v1275 src'::v1279::RefPtr v1371 v1372::RefPtr v1335 dst''::Number dstoff'::v1340) =>
      Rerr (Rabort Rtype_error)
    | (MemOp (CopyByte v647),RefPtr v1275 src'::v1279::v1283::RefPtr v1335 dst''::Word64 v1350::v1340) =>
      Rerr (Rabort Rtype_error)
    | (MemOp (CopyByte v647),RefPtr v1275 src'::v1279::v1283::RefPtr v1335 dst''::Block v1351 v1352 v1353::v1340) =>
      Rerr (Rabort Rtype_error)
    | (MemOp (CopyByte v647),RefPtr v1275 src'::v1279::v1283::RefPtr v1335 dst''::CodePtr v1354::v1340) =>
      Rerr (Rabort Rtype_error)
    | (MemOp (CopyByte v647),RefPtr v1275 src'::v1279::v1283::RefPtr v1335 dst''::RefPtr v1355 v1356::v1340) =>
      Rerr (Rabort Rtype_error)
    | (MemOp FromListByte,xs) => Rerr (Rabort Rtype_error)
    | (MemOp ToListByte,xs) => Rerr (Rabort Rtype_error)
    | (MemOp LengthByteVec,xs) => Rerr (Rabort Rtype_error)
    | (MemOp DerefByteVec,xs) => Rerr (Rabort Rtype_error)
    | (MemOp (StringCmp b'' cmp),[]) => Rerr (Rabort Rtype_error)
    | (MemOp (StringCmp b'' cmp),Number v1405::v1396) => Rerr (Rabort Rtype_error)
    | (MemOp (StringCmp b'' cmp),Word64 v1406::v1396) => Rerr (Rabort Rtype_error)
    | (MemOp (StringCmp b'' cmp),Block v1407 v1408 v1409::v1396) => Rerr (Rabort Rtype_error)
    | (MemOp (StringCmp b'' cmp),CodePtr v1410::v1396) => Rerr (Rabort Rtype_error)
    | (MemOp (StringCmp b'' cmp),[RefPtr v1411 s1]) => Rerr (Rabort Rtype_error)
    | (MemOp (StringCmp b'' cmp),RefPtr v1411 s1::Number v1425::v1416) => Rerr (Rabort Rtype_error)
    | (MemOp (StringCmp b'' cmp),RefPtr v1411 s1::Word64 v1426::v1416) => Rerr (Rabort Rtype_error)
    | (MemOp (StringCmp b'' cmp),RefPtr v1411 s1::Block v1427 v1428 v1429::v1416) => Rerr (Rabort Rtype_error)
    | (MemOp (StringCmp b'' cmp),RefPtr v1411 s1::CodePtr v1430::v1416) => Rerr (Rabort Rtype_error)
    | (MemOp (StringCmp b'' cmp),[RefPtr v1411 s1; RefPtr v1431 s2]) =>
      (case (lookup s1 s.refs,lookup s2 s.refs) of
         (NONE,v3) => Rerr (Rabort Rtype_error)
       | (SOME (ValueArray v16),v3) => Rerr (Rabort Rtype_error)
       | (SOME (ByteArray v17 ws1),NONE) => Rerr (Rabort Rtype_error)
       | (SOME (ByteArray v17 ws1),SOME (ValueArray v38)) => Rerr (Rabort Rtype_error)
       | (SOME (ByteArray v17 ws1),SOME (ByteArray v39 ws2)) =>
         (let
            s1 = implode (MAP (CHR ∘ w2n) ws1);
            s2 = implode (MAP (CHR ∘ w2n) ws2)
          in
            Rval (Boolv (str_cmp b'' cmp s1 s2),s))
       | (SOME (ByteArray v17 ws1),SOME (Thunk v41 v42)) => Rerr (Rabort Rtype_error)
       | (SOME (ByteArray v17 ws1),SOME (MutBlock v43 v44 v45 v46 v47)) => Rerr (Rabort Rtype_error)
       | (SOME (Thunk v19 v20),v3) => Rerr (Rabort Rtype_error)
       | (SOME (MutBlock v21 v22 v23 v24 v25),v3) => Rerr (Rabort Rtype_error))
    | (MemOp (StringCmp b'' cmp),RefPtr v1411 s1::RefPtr v1431 s2::v1435::v1436) => Rerr (Rabort Rtype_error)
    | (MemOp XorByte,[]) => Rerr (Rabort Rtype_error)
    | (MemOp XorByte,Number v1449::v1440) => Rerr (Rabort Rtype_error)
    | (MemOp XorByte,Word64 v1450::v1440) => Rerr (Rabort Rtype_error)
    | (MemOp XorByte,Block v1451 v1452 v1453::v1440) => Rerr (Rabort Rtype_error)
    | (MemOp XorByte,CodePtr v1454::v1440) => Rerr (Rabort Rtype_error)
    | (MemOp XorByte,[RefPtr v1455 dst]) => Rerr (Rabort Rtype_error)
    | (MemOp XorByte,RefPtr v1455 dst::Number v1469::v1460) => Rerr (Rabort Rtype_error)
    | (MemOp XorByte,RefPtr v1455 dst::Word64 v1470::v1460) => Rerr (Rabort Rtype_error)
    | (MemOp XorByte,RefPtr v1455 dst::Block v1471 v1472 v1473::v1460) => Rerr (Rabort Rtype_error)
    | (MemOp XorByte,RefPtr v1455 dst::CodePtr v1474::v1460) => Rerr (Rabort Rtype_error)
    | (MemOp XorByte,[RefPtr v1455 dst; RefPtr v1475 src]) =>
      (case (lookup src s.refs,lookup dst s.refs) of
         (NONE,v3) => Rerr (Rabort Rtype_error)
       | (SOME (ValueArray v16),v3) => Rerr (Rabort Rtype_error)
       | (SOME (ByteArray v17 ws),NONE) => Rerr (Rabort Rtype_error)
       | (SOME (ByteArray v17 ws),SOME (ValueArray v38)) => Rerr (Rabort Rtype_error)
       | (SOME (ByteArray v17 ws),SOME (ByteArray f ds)) =>
         (case xor_bytes ws ds of
            NONE => Rerr (Rabort Rtype_error)
          | SOME ds1 => Rval (Unit,s with refs := insert dst (ByteArray f ds1) s.refs))
       | (SOME (ByteArray v17 ws),SOME (Thunk v41 v42)) => Rerr (Rabort Rtype_error)
       | (SOME (ByteArray v17 ws),SOME (MutBlock v43 v44 v45 v46 v47)) => Rerr (Rabort Rtype_error)
       | (SOME (Thunk v19 v20),v3) => Rerr (Rabort Rtype_error)
       | (SOME (MutBlock v21 v22 v23 v24 v25),v3) => Rerr (Rabort Rtype_error))
    | (MemOp XorByte,RefPtr v1455 dst::RefPtr v1475 src::v1479::v1480) => Rerr (Rabort Rtype_error)
    | (MemOp BoundsCheckArray,[]) => Rerr (Rabort Rtype_error)
    | (MemOp BoundsCheckArray,Number v22::v4) => Rerr (Rabort Rtype_error)
    | (MemOp BoundsCheckArray,Word64 v23::v4) => Rerr (Rabort Rtype_error)
    | (MemOp BoundsCheckArray,Block v24 v25 v26::v4) => Rerr (Rabort Rtype_error)
    | (MemOp BoundsCheckArray,CodePtr v27::v4) => Rerr (Rabort Rtype_error)
    | (MemOp BoundsCheckArray,[RefPtr v28 ptr]) => Rerr (Rabort Rtype_error)
    | (MemOp BoundsCheckArray,[RefPtr v28 ptr; Number i]) =>
      (case lookup ptr s.refs of
         NONE => Rerr (Rabort Rtype_error)
       | SOME (ValueArray ws) => Rval (Boolv (0 ≤ i ∧ i < &LENGTH ws),s)
       | SOME (ByteArray v13 v14) => Rerr (Rabort Rtype_error)
       | SOME (Thunk v15 v16) => Rerr (Rabort Rtype_error)
       | SOME (MutBlock v17 v18 v19 v20 v21) => Rerr (Rabort Rtype_error))
    | (MemOp BoundsCheckArray,RefPtr v28 ptr::Number i::v52::v53) => Rerr (Rabort Rtype_error)
    | (MemOp BoundsCheckArray,RefPtr v28 ptr::Word64 v43::v33) => Rerr (Rabort Rtype_error)
    | (MemOp BoundsCheckArray,RefPtr v28 ptr::Block v44 v45 v46::v33) => Rerr (Rabort Rtype_error)
    | (MemOp BoundsCheckArray,RefPtr v28 ptr::CodePtr v47::v33) => Rerr (Rabort Rtype_error)
    | (MemOp BoundsCheckArray,RefPtr v28 ptr::RefPtr v48 v49::v33) => Rerr (Rabort Rtype_error)
    | (MemOp BoundsCheckBit,[]) => Rerr (Rabort Rtype_error)
    | (MemOp BoundsCheckBit,Number v22::v4) => Rerr (Rabort Rtype_error)
    | (MemOp BoundsCheckBit,Word64 v23::v4) => Rerr (Rabort Rtype_error)
    | (MemOp BoundsCheckBit,Block v24 v25 v26::v4) => Rerr (Rabort Rtype_error)
    | (MemOp BoundsCheckBit,CodePtr v27::v4) => Rerr (Rabort Rtype_error)
    | (MemOp BoundsCheckBit,[RefPtr v28 ptr]) => Rerr (Rabort Rtype_error)
    | (MemOp BoundsCheckBit,[RefPtr v28 ptr; Number i]) =>
      (case lookup ptr s.refs of
         NONE => Rerr (Rabort Rtype_error)
       | SOME (ValueArray v12) => Rerr (Rabort Rtype_error)
       | SOME (ByteArray v13 ws) => Rval (Boolv (0 ≤ i ∧ i < 8 * &LENGTH ws),s)
       | SOME (Thunk v15 v16) => Rerr (Rabort Rtype_error)
       | SOME (MutBlock v17 v18 v19 v20 v21) => Rerr (Rabort Rtype_error))
    | (MemOp BoundsCheckBit,RefPtr v28 ptr::Number i::v52::v53) => Rerr (Rabort Rtype_error)
    | (MemOp BoundsCheckBit,RefPtr v28 ptr::Word64 v43::v33) => Rerr (Rabort Rtype_error)
    | (MemOp BoundsCheckBit,RefPtr v28 ptr::Block v44 v45 v46::v33) => Rerr (Rabort Rtype_error)
    | (MemOp BoundsCheckBit,RefPtr v28 ptr::CodePtr v47::v33) => Rerr (Rabort Rtype_error)
    | (MemOp BoundsCheckBit,RefPtr v28 ptr::RefPtr v48 v49::v33) => Rerr (Rabort Rtype_error)
    | (MemOp (BoundsCheckByte v650),[]) => Rerr (Rabort Rtype_error)
    | (MemOp (BoundsCheckByte v650),Number v22::v4) => Rerr (Rabort Rtype_error)
    | (MemOp (BoundsCheckByte v650),Word64 v23::v4) => Rerr (Rabort Rtype_error)
    | (MemOp (BoundsCheckByte v650),Block v24 v25 v26::v4) => Rerr (Rabort Rtype_error)
    | (MemOp (BoundsCheckByte v650),CodePtr v27::v4) => Rerr (Rabort Rtype_error)
    | (MemOp (BoundsCheckByte v650),[RefPtr v28 ptr]) => Rerr (Rabort Rtype_error)
    | (MemOp (BoundsCheckByte v650),[RefPtr v28 ptr; Number i]) =>
      (case lookup ptr s.refs of
         NONE => Rerr (Rabort Rtype_error)
       | SOME (ValueArray v12) => Rerr (Rabort Rtype_error)
       | SOME (ByteArray v13 ws) => Rval (Boolv (0 ≤ i ∧ (if v650 then $<= else $<) i (&LENGTH ws)),s)
       | SOME (Thunk v15 v16) => Rerr (Rabort Rtype_error)
       | SOME (MutBlock v17 v18 v19 v20 v21) => Rerr (Rabort Rtype_error))
    | (MemOp (BoundsCheckByte v650),RefPtr v28 ptr::Number i::v52::v53) => Rerr (Rabort Rtype_error)
    | (MemOp (BoundsCheckByte v650),RefPtr v28 ptr::Word64 v43::v33) => Rerr (Rabort Rtype_error)
    | (MemOp (BoundsCheckByte v650),RefPtr v28 ptr::Block v44 v45 v46::v33) => Rerr (Rabort Rtype_error)
    | (MemOp (BoundsCheckByte v650),RefPtr v28 ptr::CodePtr v47::v33) => Rerr (Rabort Rtype_error)
    | (MemOp (BoundsCheckByte v650),RefPtr v28 ptr::RefPtr v48 v49::v33) => Rerr (Rabort Rtype_error)
    | (MemOp (MutCons tag'¹⁰' i'⁷'),xs) =>
      (let
         ptr = LEAST ptr. ptr ∉ domain s.refs
       in
         if i'⁷' ≥ LENGTH xs then Rerr (Rabort Rtype_error)
         else
           (let
              l = TAKE i'⁷' xs;
              c = xs❲i'⁷'❳;
              r = DROP (i'⁷' + 1) xs
            in
              Rval (RefPtr F ptr,s with refs := insert ptr (MutBlock tag'¹⁰' F l c r) s.refs)))
    | (MemOp UpdateCons,[]) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateCons,Number v1493::v1484) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateCons,Word64 v1494::v1484) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateCons,Block v1495 v1496 v1497::v1484) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateCons,CodePtr v1498::v1484) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateCons,[RefPtr v1499 ptr'¹⁰']) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateCons,[RefPtr v1499 ptr'¹⁰'; v1503]) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateCons,[RefPtr v1499 ptr'¹⁰'; Number i'⁸'; x'']) =>
      (case lookup ptr'¹⁰' s.refs of
         NONE => Rerr (Rabort Rtype_error)
       | SOME (ValueArray v12) => Rerr (Rabort Rtype_error)
       | SOME (ByteArray v13 v14) => Rerr (Rabort Rtype_error)
       | SOME (Thunk v15 v16) => Rerr (Rabort Rtype_error)
       | SOME (MutBlock tag finalised l c r) =>
         if i'⁸' ≠ &LENGTH l ∨ finalised then Rerr (Rabort Rtype_error)
         else Rval (Unit,s with refs := insert ptr'¹⁰' (MutBlock tag F l x'' r) s.refs))
    | (MemOp UpdateCons,RefPtr v1499 ptr'¹⁰'::Number i'⁸'::x''::v1527::v1528) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateCons,RefPtr v1499 ptr'¹⁰'::Word64 v1518::x''::v1508) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateCons,RefPtr v1499 ptr'¹⁰'::Block v1519 v1520 v1521::x''::v1508) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateCons,RefPtr v1499 ptr'¹⁰'::CodePtr v1522::x''::v1508) => Rerr (Rabort Rtype_error)
    | (MemOp UpdateCons,RefPtr v1499 ptr'¹⁰'::RefPtr v1523 v1524::x''::v1508) => Rerr (Rabort Rtype_error)
    | (MemOp FinaliseCons,[]) => Rerr (Rabort Rtype_error)
    | (MemOp FinaliseCons,[x'³']) =>
      (case finalise_cons x'³' s.refs s.tstamps of
         NONE => Rerr (Rabort Rtype_error)
       | SOME (v,refs',ts') => Rval (v,s with <|refs := refs'; tstamps := ts'|>))
    | (MemOp FinaliseCons,x'³'::v1535::v1536) => Rerr (Rabort Rtype_error)
    | (MemOp ConfigGC,[]) => Rerr (Rabort Rtype_error)
    | (MemOp ConfigGC,[v1539]) => Rerr (Rabort Rtype_error)
    | (MemOp ConfigGC,[Number v1569; Number v1553]) => Rval (Unit,s)
    | (MemOp ConfigGC,Number v1569::Number v1553::v1579::v1580) => Rerr (Rabort Rtype_error)
    | (MemOp ConfigGC,Word64 v1570::Number v1553::v1544) => Rerr (Rabort Rtype_error)
    | (MemOp ConfigGC,Block v1571 v1572 v1573::Number v1553::v1544) => Rerr (Rabort Rtype_error)
    | (MemOp ConfigGC,CodePtr v1574::Number v1553::v1544) => Rerr (Rabort Rtype_error)
    | (MemOp ConfigGC,RefPtr v1575 v1576::Number v1553::v1544) => Rerr (Rabort Rtype_error)
    | (MemOp ConfigGC,v1539::Word64 v1554::v1544) => Rerr (Rabort Rtype_error)
    | (MemOp ConfigGC,v1539::Block v1555 v1556 v1557::v1544) => Rerr (Rabort Rtype_error)
    | (MemOp ConfigGC,v1539::CodePtr v1558::v1544) => Rerr (Rabort Rtype_error)
    | (MemOp ConfigGC,v1539::RefPtr v1559 v1560::v1544) => Rerr (Rabort Rtype_error)
    | (Install,xs) => Rerr (Rabort Rtype_error)
    | (ThunkOp v4,[]) => Rerr (Rabort Rtype_error)
    | (ThunkOp (AllocThunk m),[v]) =>
      if bad_thunk_update m v s.refs then Rerr (Rabort Rtype_error)
      else
        (let ptr = LEAST ptr. ptr ∉ domain s.refs in Rval (RefPtr F ptr,s with refs := insert ptr (Thunk m v) s.refs))
    | (ThunkOp (AllocThunk m),v::v26::v27) => Rerr (Rabort Rtype_error)
    | (ThunkOp (UpdateThunk m'),[v]) => Rerr (Rabort Rtype_error)
    | (ThunkOp (UpdateThunk m'),Number v40::v'::v31) => Rerr (Rabort Rtype_error)
    | (ThunkOp (UpdateThunk m'),Word64 v41::v'::v31) => Rerr (Rabort Rtype_error)
    | (ThunkOp (UpdateThunk m'),Block v42 v43 v44::v'::v31) => Rerr (Rabort Rtype_error)
    | (ThunkOp (UpdateThunk m'),CodePtr v45::v'::v31) => Rerr (Rabort Rtype_error)
    | (ThunkOp (UpdateThunk m'),[RefPtr T ptr; v']) => Rerr (Rabort Rtype_error)
    | (ThunkOp (UpdateThunk m'),[RefPtr F ptr; v']) =>
      if bad_thunk_update m' v' s.refs then Rerr (Rabort Rtype_error)
      else
        (case lookup ptr s.refs of
           NONE => Rerr (Rabort Rtype_error)
         | SOME (ValueArray v13) => Rerr (Rabort Rtype_error)
         | SOME (ByteArray v14 v15) => Rerr (Rabort Rtype_error)
         | SOME (Thunk Evaluated v17) => Rerr (Rabort Rtype_error)
         | SOME (Thunk NotEvaluated v17) => Rval (Unit,s with refs := insert ptr (Thunk m' v') s.refs)
         | SOME (MutBlock v18 v19 v20 v21 v22) => Rerr (Rabort Rtype_error))
    | (ThunkOp (UpdateThunk m'),RefPtr v46 ptr::v'::v50::v51) => Rerr (Rabort Rtype_error)
    | (ThunkOp ForceThunk,v::v9) => Rerr (Rabort Rtype_error) -/
def do_app_aux {γ ffi : Type} (op : closLang.op) (vs : List v) (s : state γ ffi) : result (v × state γ ffi) v :=
  match (op, vs) with
  | (v54, xs) =>
    match v54 with
    | .Label v64 =>
      (match xs with
      | [] => if IN v64 (domain (state.code s)) then Rval (v.CodePtr v64, s) else Rerr (Rabort Rtype_error)
      | _ :: _ => Rerr (Rabort Rtype_error))
    | .FFI n''' =>
      (match xs with
      | [] => Rerr (Rabort Rtype_error)
      | v74 :: v75 =>
        match v74 with
        | .RefPtr _ cptr =>
          (match v75 with
          | [] => Rerr (Rabort Rtype_error)
          | v94 :: v95 =>
            match v94 with
            | .RefPtr _ ptr''''''''''' =>
              (match v95 with
              | [] =>
                (match (lookup cptr (state.refs s), lookup ptr''''''''''' (state.refs s)) with
                | (v2, v3) =>
                  match v2 with
                  | none => Rerr (Rabort Rtype_error)
                  | some v5 =>
                    match v5 with
                    | .ByteArray v17 cws =>
                      (match v3 with
                      | none => Rerr (Rabort Rtype_error)
                      | some v27 =>
                        match v27 with
                        | .ByteArray v39 ws =>
                          (if v39 then Rerr (Rabort Rtype_error)
                          else
                            if v17 then
                              match call_FFI (state.ffi s) (ExtCall n''') cws ws with
                              | .FFI_return ffi' ws' =>
                                Rval
                                  (Unit,
                                    { s with
                                      refs := sptree.insert ptr''''''''''' (bvlSem.ByteArray False ws') (state.refs s),
                                      ffi := ffi' })
                              | .FFI_final outcome => Rerr (Rabort (Rffi_error outcome))
                            else Rerr (Rabort Rtype_error))
                        | _ => Rerr (Rabort Rtype_error))
                    | _ => Rerr (Rabort Rtype_error))
              | _ :: _ => Rerr (Rabort Rtype_error))
            | _ => Rerr (Rabort Rtype_error))
        | _ => Rerr (Rabort Rtype_error))
    | .IntOp v66 =>
      (match xs with
      | [] =>
        (match do_int_app v66 [] with
        | none => Rerr (Rabort Rtype_error)
        | some res => Rval (res, s))
      | v120 :: v121 =>
        match v121 with
        | [] =>
          (match v120 with
          | .Number i''''''''''' =>
            (match v66 with
            | .Const v158 =>
              (match do_int_app (Const v158) [v.Number i'''''''''''] with
              | none => Rerr (Rabort Rtype_error)
              | some res => Rval (res, s))
            | .Add =>
              (match do_int_app int_op.Add [v.Number i'''''''''''] with
              | none => Rerr (Rabort Rtype_error)
              | some res => Rval (res, s))
            | .Sub =>
              (match do_int_app int_op.Sub [v.Number i'''''''''''] with
              | none => Rerr (Rabort Rtype_error)
              | some res => Rval (res, s))
            | .Mult =>
              (match do_int_app Mult [v.Number i'''''''''''] with
              | none => Rerr (Rabort Rtype_error)
              | some res => Rval (res, s))
            | .Div =>
              (match do_int_app int_op.Div [v.Number i'''''''''''] with
              | none => Rerr (Rabort Rtype_error)
              | some res => Rval (res, s))
            | .Mod =>
              (match do_int_app int_op.Mod [v.Number i'''''''''''] with
              | none => Rerr (Rabort Rtype_error)
              | some res => Rval (res, s))
            | .Less =>
              (match do_int_app closLang.Less [v.Number i'''''''''''] with
              | none => Rerr (Rabort Rtype_error)
              | some res => Rval (res, s))
            | .LessEq =>
              (match do_int_app LessEq [v.Number i'''''''''''] with
              | none => Rerr (Rabort Rtype_error)
              | some res => Rval (res, s))
            | .Greater =>
              (match do_int_app closLang.Greater [v.Number i'''''''''''] with
              | none => Rerr (Rabort Rtype_error)
              | some res => Rval (res, s))
            | .GreaterEq =>
              (match do_int_app GreaterEq [v.Number i'''''''''''] with
              | none => Rerr (Rabort Rtype_error)
              | some res => Rval (res, s))
            | .IsSmallnum allow_neg =>
              Rval
                (Boolv
                    (is_smallnum (state.arch_width s) i''''''''''' ∧ (allow_neg ∨ int_of_num (0 : Nat) ≤ i''''''''''')),
                  s)
            | .Smallnum v160 =>
              match do_int_app (Smallnum v160) [v.Number i'''''''''''] with
              | none => Rerr (Rabort Rtype_error)
              | some res => Rval (res, s))
          | .Word64 v145 =>
            (match do_int_app v66 [v.Word64 v145] with
            | none => Rerr (Rabort Rtype_error)
            | some res => Rval (res, s))
          | .Block v146 v147 v148 =>
            (match do_int_app v66 [v.Block v146 v147 v148] with
            | none => Rerr (Rabort Rtype_error)
            | some res => Rval (res, s))
          | .CodePtr v149 =>
            (match do_int_app v66 [v.CodePtr v149] with
            | none => Rerr (Rabort Rtype_error)
            | some res => Rval (res, s))
          | .RefPtr v150 v151 =>
            match do_int_app v66 [v.RefPtr v150 v151] with
            | none => Rerr (Rabort Rtype_error)
            | some res => Rval (res, s))
        | v126 :: v127 =>
          match v127 with
          | [] =>
            (match v126 with
            | .Number j =>
              (match v120 with
              | .Number i''''''''' =>
                (match v66 with
                | .Const v221 =>
                  (match do_int_app (Const v221) [v.Number i''''''''', v.Number j] with
                  | none => Rerr (Rabort Rtype_error)
                  | some res => Rval (res, s))
                | .Add =>
                  (match do_int_app int_op.Add [v.Number i''''''''', v.Number j] with
                  | none => Rerr (Rabort Rtype_error)
                  | some res => Rval (res, s))
                | .Sub =>
                  (match do_int_app int_op.Sub [v.Number i''''''''', v.Number j] with
                  | none => Rerr (Rabort Rtype_error)
                  | some res => Rval (res, s))
                | .Mult =>
                  (match do_int_app Mult [v.Number i''''''''', v.Number j] with
                  | none => Rerr (Rabort Rtype_error)
                  | some res => Rval (res, s))
                | .Div =>
                  (match do_int_app int_op.Div [v.Number i''''''''', v.Number j] with
                  | none => Rerr (Rabort Rtype_error)
                  | some res => Rval (res, s))
                | .Mod =>
                  (match do_int_app int_op.Mod [v.Number i''''''''', v.Number j] with
                  | none => Rerr (Rabort Rtype_error)
                  | some res => Rval (res, s))
                | .Less =>
                  (match do_int_app closLang.Less [v.Number i''''''''', v.Number j] with
                  | none => Rerr (Rabort Rtype_error)
                  | some res => Rval (res, s))
                | .LessEq =>
                  (match do_int_app LessEq [v.Number i''''''''', v.Number j] with
                  | none => Rerr (Rabort Rtype_error)
                  | some res => Rval (res, s))
                | .Greater =>
                  (match do_int_app closLang.Greater [v.Number i''''''''', v.Number j] with
                  | none => Rerr (Rabort Rtype_error)
                  | some res => Rval (res, s))
                | .GreaterEq =>
                  (match do_int_app GreaterEq [v.Number i''''''''', v.Number j] with
                  | none => Rerr (Rabort Rtype_error)
                  | some res => Rval (res, s))
                | .IsSmallnum v222 =>
                  (match do_int_app (IsSmallnum v222) [v.Number i''''''''', v.Number j] with
                  | none => Rerr (Rabort Rtype_error)
                  | some res => Rval (res, s))
                | .Smallnum smallop =>
                  match arch_smallnum_app (state.arch_width s) smallop i''''''''' j with
                  | none => Rerr (Rabort Rtype_error)
                  | some v =>
                    match v with
                    | .inl n => Rval (dataSem.v.Number n, s)
                    | .inr b => Rval (Boolv b, s))
              | .Word64 v208 =>
                (match do_int_app v66 [v.Word64 v208, v.Number j] with
                | none => Rerr (Rabort Rtype_error)
                | some res => Rval (res, s))
              | .Block v209 v210 v211 =>
                (match do_int_app v66 [v.Block v209 v210 v211, v.Number j] with
                | none => Rerr (Rabort Rtype_error)
                | some res => Rval (res, s))
              | .CodePtr v212 =>
                (match do_int_app v66 [v.CodePtr v212, v.Number j] with
                | none => Rerr (Rabort Rtype_error)
                | some res => Rval (res, s))
              | .RefPtr v213 v214 =>
                match do_int_app v66 [v.RefPtr v213 v214, v.Number j] with
                | none => Rerr (Rabort Rtype_error)
                | some res => Rval (res, s))
            | .Word64 v184 =>
              (match do_int_app v66 [v120, v.Word64 v184] with
              | none => Rerr (Rabort Rtype_error)
              | some res => Rval (res, s))
            | .Block v185 v186 v187 =>
              (match do_int_app v66 [v120, v.Block v185 v186 v187] with
              | none => Rerr (Rabort Rtype_error)
              | some res => Rval (res, s))
            | .CodePtr v188 =>
              (match do_int_app v66 [v120, v.CodePtr v188] with
              | none => Rerr (Rabort Rtype_error)
              | some res => Rval (res, s))
            | .RefPtr v189 v190 =>
              match do_int_app v66 [v120, v.RefPtr v189 v190] with
              | none => Rerr (Rabort Rtype_error)
              | some res => Rval (res, s))
          | witness :: v166 =>
            match v126 with
            | .Number j' =>
              (match v120 with
              | .Number i'''''''''' =>
                (match v66 with
                | .Const v278 =>
                  (match do_int_app (Const v278) (v.Number i'''''''''' :: v.Number j' :: witness :: v166) with
                  | none => Rerr (Rabort Rtype_error)
                  | some res => Rval (res, s))
                | .Add =>
                  (match do_int_app int_op.Add (v.Number i'''''''''' :: v.Number j' :: witness :: v166) with
                  | none => Rerr (Rabort Rtype_error)
                  | some res => Rval (res, s))
                | .Sub =>
                  (match do_int_app int_op.Sub (v.Number i'''''''''' :: v.Number j' :: witness :: v166) with
                  | none => Rerr (Rabort Rtype_error)
                  | some res => Rval (res, s))
                | .Mult =>
                  (match do_int_app Mult (v.Number i'''''''''' :: v.Number j' :: witness :: v166) with
                  | none => Rerr (Rabort Rtype_error)
                  | some res => Rval (res, s))
                | .Div =>
                  (match do_int_app int_op.Div (v.Number i'''''''''' :: v.Number j' :: witness :: v166) with
                  | none => Rerr (Rabort Rtype_error)
                  | some res => Rval (res, s))
                | .Mod =>
                  (match do_int_app int_op.Mod (v.Number i'''''''''' :: v.Number j' :: witness :: v166) with
                  | none => Rerr (Rabort Rtype_error)
                  | some res => Rval (res, s))
                | .Less =>
                  (match do_int_app closLang.Less (v.Number i'''''''''' :: v.Number j' :: witness :: v166) with
                  | none => Rerr (Rabort Rtype_error)
                  | some res => Rval (res, s))
                | .LessEq =>
                  (match do_int_app LessEq (v.Number i'''''''''' :: v.Number j' :: witness :: v166) with
                  | none => Rerr (Rabort Rtype_error)
                  | some res => Rval (res, s))
                | .Greater =>
                  (match do_int_app closLang.Greater (v.Number i'''''''''' :: v.Number j' :: witness :: v166) with
                  | none => Rerr (Rabort Rtype_error)
                  | some res => Rval (res, s))
                | .GreaterEq =>
                  (match do_int_app GreaterEq (v.Number i'''''''''' :: v.Number j' :: witness :: v166) with
                  | none => Rerr (Rabort Rtype_error)
                  | some res => Rval (res, s))
                | .IsSmallnum v279 =>
                  (match do_int_app (IsSmallnum v279) (v.Number i'''''''''' :: v.Number j' :: witness :: v166) with
                  | none => Rerr (Rabort Rtype_error)
                  | some res => Rval (res, s))
                | .Smallnum smallop' =>
                  match v166 with
                  | [] =>
                    (match smallnum_witness_length (state.refs s) witness with
                    | none => Rerr (Rabort Rtype_error)
                    | some len =>
                      match bounded_smallnum_app (some len) smallop' i'''''''''' j' with
                      | none => Rerr (Rabort Rtype_error)
                      | some v =>
                        match v with
                        | .inl n => Rval (dataSem.v.Number n, s)
                        | .inr b => Rval (Boolv b, s))
                  | v285 :: v286 =>
                    match
                      do_int_app (Smallnum smallop')
                        (v.Number i'''''''''' :: v.Number j' :: witness :: v285 :: v286) with
                    | none => Rerr (Rabort Rtype_error)
                    | some res => Rval (res, s))
              | .Word64 v265 =>
                (match do_int_app v66 (v.Word64 v265 :: v.Number j' :: witness :: v166) with
                | none => Rerr (Rabort Rtype_error)
                | some res => Rval (res, s))
              | .Block v266 v267 v268 =>
                (match do_int_app v66 (v.Block v266 v267 v268 :: v.Number j' :: witness :: v166) with
                | none => Rerr (Rabort Rtype_error)
                | some res => Rval (res, s))
              | .CodePtr v269 =>
                (match do_int_app v66 (v.CodePtr v269 :: v.Number j' :: witness :: v166) with
                | none => Rerr (Rabort Rtype_error)
                | some res => Rval (res, s))
              | .RefPtr v270 v271 =>
                match do_int_app v66 (v.RefPtr v270 v271 :: v.Number j' :: witness :: v166) with
                | none => Rerr (Rabort Rtype_error)
                | some res => Rval (res, s))
            | .Word64 v241 =>
              (match do_int_app v66 (v120 :: v.Word64 v241 :: witness :: v166) with
              | none => Rerr (Rabort Rtype_error)
              | some res => Rval (res, s))
            | .Block v242 v243 v244 =>
              (match do_int_app v66 (v120 :: v.Block v242 v243 v244 :: witness :: v166) with
              | none => Rerr (Rabort Rtype_error)
              | some res => Rval (res, s))
            | .CodePtr v245 =>
              (match do_int_app v66 (v120 :: v.CodePtr v245 :: witness :: v166) with
              | none => Rerr (Rabort Rtype_error)
              | some res => Rval (res, s))
            | .RefPtr v246 v247 =>
              match do_int_app v66 (v120 :: v.RefPtr v246 v247 :: witness :: v166) with
              | none => Rerr (Rabort Rtype_error)
              | some res => Rval (res, s))
    | .WordOp wordop =>
      (match do_word_app wordop xs with
      | none => Rerr (Rabort Rtype_error)
      | some res => Rval (res, s))
    | .BlockOp v68 =>
      (match v68 with
      | .Cons tag =>
        if xs = [] then Rval (v.Block (0 : Nat) tag [], s)
        else
          with_fresh_ts s (1 : Nat) fun (ts : Nat) (s' : state γ ffi) =>
            Rval (v.Block ts tag xs, check_lim s' (LENGTH xs))
      | .ElemAt n =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | v313 :: v314 =>
          match v314 with
          | [] =>
            (match v313 with
            | .Block _ _ xs'''' => if n < LENGTH xs'''' then Rval (EL n xs'''', s) else Rerr (Rabort Rtype_error)
            | .RefPtr _ ptr' =>
              (match lookup ptr' (state.refs s) with
              | none => Rerr (Rabort Rtype_error)
              | some v1 =>
                match v1 with
                | .ValueArray xs => if n < LENGTH xs then Rval (EL n xs, s) else Rerr (Rabort Rtype_error)
                | _ => Rerr (Rabort Rtype_error))
            | _ => Rerr (Rabort Rtype_error))
          | _ :: _ => Rerr (Rabort Rtype_error))
      | .TagLenEq n'' l' =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | v337 :: v338 =>
          match v337 with
          | .Block _ tag''''''''' xs'''''''' =>
            (match v338 with
            | [] => Rval (Boolv (tag''''''''' = n'' ∧ LENGTH xs'''''''' = l'), s)
            | _ :: _ => Rerr (Rabort Rtype_error))
          | _ => Rerr (Rabort Rtype_error))
      | .LenEq l =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | v361 :: v362 =>
          match v361 with
          | .Block _ _ xs''''''' =>
            (match v362 with
            | [] => Rval (Boolv (LENGTH xs''''''' = l), s)
            | _ :: _ => Rerr (Rabort Rtype_error))
          | _ => Rerr (Rabort Rtype_error))
      | .TagEq n' =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | v385 :: v386 =>
          match v385 with
          | .Block _ tag''''''' _ =>
            (match v386 with
            | [] => Rval (Boolv (tag''''''' = n'), s)
            | _ :: _ => Rerr (Rabort Rtype_error))
          | _ => Rerr (Rabort Rtype_error))
      | .LengthBlock =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | v409 :: v410 =>
          match v409 with
          | .Block _ _ xs''''' =>
            (match v410 with
            | [] => Rval (v.Number (int_of_num (LENGTH xs''''')), s)
            | _ :: _ => Rerr (Rabort Rtype_error))
          | _ => Rerr (Rabort Rtype_error))
      | .BoolTest _ =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | v1 :: v434 =>
          match v434 with
          | [] => Rerr (Rabort Rtype_error)
          | v2 :: v438 =>
            match v438 with
            | [] =>
              (match (dest_Boolv v1, dest_Boolv v2) with
              | (v2, v3) =>
                match v2 with
                | none => Rerr (Rabort Rtype_error)
                | some b1 =>
                  match v3 with
                  | none => Rerr (Rabort Rtype_error)
                  | some b2 => Rval (Boolv (b1 = b2), s))
            | _ :: _ => Rerr (Rabort Rtype_error))
      | .BoolNot =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | v1' :: v446 =>
          match v446 with
          | [] =>
            (match dest_Boolv v1' with
            | none => Rerr (Rabort Rtype_error)
            | some b1 => Rval (Boolv ¬b1, s))
          | _ :: _ => Rerr (Rabort Rtype_error))
      | .BoundsCheckBlock =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | v2 :: v3 =>
          match v2 with
          | .Block _ _ ys =>
            (match v3 with
            | [] => Rerr (Rabort Rtype_error)
            | v22 :: v23 =>
              match v22 with
              | .Number i =>
                (match v23 with
                | [] => Rval (Boolv (int_of_num (0 : Nat) ≤ i ∧ i < int_of_num (LENGTH ys)), s)
                | _ :: _ => Rerr (Rabort Rtype_error))
              | _ => Rerr (Rabort Rtype_error))
          | _ => Rerr (Rabort Rtype_error))
      | .ConsExtend tag' =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | v455 :: v456 =>
          match v455 with
          | .Block _ _ xs' =>
            (match v456 with
            | [] => Rerr (Rabort Rtype_error)
            | v485 :: v486 =>
              match v486 with
              | [] => Rerr (Rabort Rtype_error)
              | v491 :: v492 =>
                match v492 with
                | [] => Rerr (Rabort Rtype_error)
                | v497 :: xs'' =>
                  match v497 with
                  | .Number tot =>
                    (match v491 with
                    | .Number len =>
                      (match v485 with
                      | .Number lower =>
                        if
                            lower < int_of_num (0 : Nat) ∨
                              len < int_of_num (0 : Nat) ∨
                                lower + len > int_of_num (LENGTH xs') ∨
                                  tot = int_of_num (0 : Nat) ∨ ¬tot = int_of_num (LENGTH xs'') + len then
                          Rerr (Rabort Rtype_error)
                        else
                          with_fresh_ts s (1 : Nat) fun (ts : Nat) (s' : state γ ffi) =>
                            let l := APPEND xs'' (TAKE (Num len) (DROP (Num lower) xs'));
                            Rval (v.Block ts tag' l, check_lim s' (LENGTH l))
                      | _ => Rerr (Rabort Rtype_error))
                    | _ => Rerr (Rabort Rtype_error))
                  | _ => Rerr (Rabort Rtype_error))
          | _ => Rerr (Rabort Rtype_error))
      | .FromList v307 =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | len :: v4 =>
          match v4 with
          | [] => Rerr (Rabort Rtype_error)
          | lv :: v10 =>
            match v10 with
            | [] =>
              (match v_to_list lv with
              | none => Rerr (Rabort Rtype_error)
              | some v1 =>
                match v1 with
                | [] =>
                  if len = v.Number (int_of_num (0 : Nat)) then Rval (v.Block (0 : Nat) v307 [], s)
                  else Rerr (Rabort Rtype_error)
                | v6 :: v7 =>
                  if len = v.Number (int_of_num (LENGTH (v6 :: v7))) then
                    with_fresh_ts s (1 : Nat) fun (ts : Nat) (s' : state γ ffi) =>
                      Rval (v.Block ts v307 (v6 :: v7), check_lim s' (LENGTH (v6 :: v7)))
                  else Rerr (Rabort Rtype_error))
            | _ :: _ => Rerr (Rabort Rtype_error))
      | .ListAppend =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | x1 :: v574 =>
          match v574 with
          | [] => Rerr (Rabort Rtype_error)
          | x2 :: v578 =>
            match v578 with
            | [] =>
              (match (v_to_list x1, v_to_list x2) with
              | (v2, v3) =>
                match v2 with
                | none => Rerr (Rabort Rtype_error)
                | some xs =>
                  match v3 with
                  | none => Rerr (Rabort Rtype_error)
                  | some _ =>
                    with_fresh_ts s (LENGTH xs) fun (ts : Nat) (s' : state γ ffi) =>
                      Rval (list_to_v ts x2 xs, check_lim s' (2 : Nat)))
            | _ :: _ => Rerr (Rabort Rtype_error))
      | .Constant _ => Rerr (Rabort Rtype_error)
      | .Equal =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | x1'' :: v586 =>
          match v586 with
          | [] => Rerr (Rabort Rtype_error)
          | x2'' :: v590 =>
            match v590 with
            | [] =>
              (match do_cmp (state.refs s) x1'' x2'' with
              | .Cmp_val n => Rval (Boolv (n = int_of_num (0 : Nat)), s)
              | .Cmp_type_error => Rerr (Rabort Rtype_error))
            | _ :: _ => Rerr (Rabort Rtype_error))
      | .PolyCompare =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | x1' :: v598 =>
          match v598 with
          | [] => Rerr (Rabort Rtype_error)
          | x2' :: v602 =>
            match v602 with
            | [] =>
              (match do_cmp (state.refs s) x1' x2' with
              | .Cmp_val n => Rval (v.Number n, s)
              | .Cmp_type_error => Rerr (Rabort Rtype_error))
            | _ :: _ => Rerr (Rabort Rtype_error))
      | .PtrEqual =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | x1''' :: v610 =>
          match v610 with
          | [] => Rerr (Rabort Rtype_error)
          | x2''' :: v614 =>
            match v614 with
            | [] =>
              (match do_cmp (state.refs s) x1''' x2''' with
              | .Cmp_val n =>
                Rval
                  (Boolv (n = int_of_num (0 : Nat) ∧ state.ptr_eq_oracle s (0 : Nat) (0 : Nat)),
                    { s with
                      ptr_eq_oracle :=
                        UPDATE (0 : Nat) (shift_seq (1 : Nat) (state.ptr_eq_oracle s (0 : Nat)))
                          (state.ptr_eq_oracle s) })
              | .Cmp_type_error => Rerr (Rabort Rtype_error))
            | _ :: _ => Rerr (Rabort Rtype_error))
      | .EqualConst v309 =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | v621 :: v622 =>
          match v622 with
          | [] =>
            (match v309 with
            | .Con _ _ => Rerr (Rabort Rtype_error)
            | .Int i =>
              (match v621 with
              | .Number j => Rval (Boolv (i = j), s)
              | _ => Rerr (Rabort Rtype_error))
            | .Str i'' =>
              (match v621 with
              | .RefPtr _ p =>
                (match lookup p (state.refs s) with
                | none => Rerr (Rabort Rtype_error)
                | some v1 =>
                  match v1 with
                  | .ByteArray v13 j =>
                    if v13 then Rval (Boolv (j = MAP (n2w ∘ ORD) (explode i'')), s) else Rerr (Rabort Rtype_error)
                  | _ => Rerr (Rabort Rtype_error))
              | _ => Rerr (Rabort Rtype_error))
            | .W64 i' =>
              match v621 with
              | .Word64 j => Rval (Boolv (i' = j), s)
              | _ => Rerr (Rabort Rtype_error))
          | _ :: _ => Rerr (Rabort Rtype_error))
      | .Build parts =>
        match xs with
        | [] =>
          (match do_build_const parts (state.refs s) (state.tstamps s) with
          | (v, v2) =>
            match v2 with
            | (s1, ts1) => Rval (v, { s with refs := s1, tstamps := ts1 }))
        | _ :: _ => Rerr (Rabort Rtype_error))
    | .GlobOp v69 =>
      (match v69 with
      | .Global v633 =>
        (match xs with
        | [] =>
          (match state.global s with
          | none => Rerr (Rabort Rtype_error)
          | some ptr =>
            match lookup ptr (state.refs s) with
            | none => Rerr (Rabort Rtype_error)
            | some v1 =>
              match v1 with
              | .ValueArray xs => if v633 < LENGTH xs then Rval (EL v633 xs, s) else Rerr (Rabort Rtype_error)
              | _ => Rerr (Rabort Rtype_error))
        | _ :: _ => Rerr (Rabort Rtype_error))
      | .SetGlobal v634 =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | x :: v4 =>
          match v4 with
          | [] =>
            (match state.global s with
            | none => Rerr (Rabort Rtype_error)
            | some ptr =>
              match lookup ptr (state.refs s) with
              | none => Rerr (Rabort Rtype_error)
              | some v1 =>
                match v1 with
                | .ValueArray xs =>
                  if v634 < LENGTH xs then
                    Rval (Unit, { s with refs := sptree.insert ptr (ValueArray (LUPDATE x v634 xs)) (state.refs s) })
                  else Rerr (Rabort Rtype_error)
                | _ => Rerr (Rabort Rtype_error))
          | _ :: _ => Rerr (Rabort Rtype_error))
      | .AllocGlobal => Rerr (Rabort Rtype_error)
      | .GlobalsPtr =>
        (match xs with
        | [] =>
          (match state.global s with
          | none => Rerr (Rabort Rtype_error)
          | some p => Rval (v.RefPtr True p, s))
        | _ :: _ => Rerr (Rabort Rtype_error))
      | .SetGlobalsPtr =>
        match xs with
        | [] => Rerr (Rabort Rtype_error)
        | v2 :: v3 =>
          match v2 with
          | .RefPtr v18 p =>
            (if v18 then
              match v3 with
              | [] => Rval (Unit, { s with global := some p })
              | _ :: _ => Rerr (Rabort Rtype_error)
            else Rerr (Rabort Rtype_error))
          | _ => Rerr (Rabort Rtype_error))
    | .MemOp v70 =>
      (match v70 with
      | .Ref =>
        let ptr := LEAST fun (ptr : Nat) => ¬IN ptr (domain (state.refs s));
        Rval (v.RefPtr True ptr, { s with refs := sptree.insert ptr (ValueArray xs) (state.refs s) })
      | .Update =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | v655 :: v656 =>
          match v655 with
          | .RefPtr _ ptr''''''''' =>
            (match v656 with
            | [] => Rerr (Rabort Rtype_error)
            | v675 :: v676 =>
              match v676 with
              | [] => Rerr (Rabort Rtype_error)
              | x' :: v680 =>
                match v675 with
                | .Number i'''''' =>
                  (match v680 with
                  | [] =>
                    (match lookup ptr''''''''' (state.refs s) with
                    | none => Rerr (Rabort Rtype_error)
                    | some v1 =>
                      match v1 with
                      | .ValueArray xs =>
                        if int_of_num (0 : Nat) ≤ i'''''' ∧ i'''''' < int_of_num (LENGTH xs) then
                          Rval
                            (Unit,
                              { s with
                                refs :=
                                  sptree.insert ptr''''''''' (ValueArray (LUPDATE x' (Num i'''''') xs))
                                    (state.refs s) })
                        else Rerr (Rabort Rtype_error)
                      | _ => Rerr (Rabort Rtype_error))
                  | _ :: _ => Rerr (Rabort Rtype_error))
                | _ => Rerr (Rabort Rtype_error))
          | _ => Rerr (Rabort Rtype_error))
      | .El =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | v703 :: v704 =>
          match v704 with
          | [] => Rerr (Rabort Rtype_error)
          | v707 :: v708 =>
            match v707 with
            | .Number i =>
              (match v708 with
              | [] =>
                (match v703 with
                | .Block _ _ xs''' =>
                  if int_of_num (0 : Nat) ≤ i ∧ Num i < LENGTH xs''' then Rval (EL (Num i) xs''', s)
                  else Rerr (Rabort Rtype_error)
                | .RefPtr _ ptr =>
                  (match lookup ptr (state.refs s) with
                  | none => Rerr (Rabort Rtype_error)
                  | some v1 =>
                    match v1 with
                    | .ValueArray xs =>
                      if int_of_num (0 : Nat) ≤ i ∧ i < int_of_num (LENGTH xs) then Rval (EL (Num i) xs, s)
                      else Rerr (Rabort Rtype_error)
                    | _ => Rerr (Rabort Rtype_error))
                | _ => Rerr (Rabort Rtype_error))
              | _ :: _ => Rerr (Rabort Rtype_error))
            | _ => Rerr (Rabort Rtype_error))
      | .Length =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | v747 :: v748 =>
          match v747 with
          | .RefPtr _ ptr'' =>
            (match v748 with
            | [] =>
              (match lookup ptr'' (state.refs s) with
              | none => Rerr (Rabort Rtype_error)
              | some v1 =>
                match v1 with
                | .ValueArray xs => Rval (v.Number (int_of_num (LENGTH xs)), s)
                | _ => Rerr (Rabort Rtype_error))
            | _ :: _ => Rerr (Rabort Rtype_error))
          | _ => Rerr (Rabort Rtype_error))
      | .LengthByte =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | v771 :: v772 =>
          match v771 with
          | .RefPtr _ ptr''' =>
            (match v772 with
            | [] =>
              (match lookup ptr''' (state.refs s) with
              | none => Rerr (Rabort Rtype_error)
              | some v1 =>
                match v1 with
                | .ByteArray _ xs => Rval (v.Number (int_of_num (LENGTH xs)), s)
                | _ => Rerr (Rabort Rtype_error))
            | _ :: _ => Rerr (Rabort Rtype_error))
          | _ => Rerr (Rabort Rtype_error))
      | .RefByte v644 =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | v2 :: v3 =>
          match v2 with
          | .Number i =>
            (match v3 with
            | [] => Rerr (Rabort Rtype_error)
            | v22 :: v23 =>
              match v22 with
              | .Number b =>
                (match v23 with
                | [] =>
                  if int_of_num (0 : Nat) ≤ i ∧ ∃ (w : word (Fin (8 : Nat))), b = int_of_num (w2n w) then
                    let ptr := LEAST fun (ptr : Nat) => ¬IN ptr (domain (state.refs s));
                    Rval
                      (v.RefPtr True ptr,
                        { s with
                          refs :=
                            sptree.insert ptr (bvlSem.ByteArray v644 (REPLICATE (Num i) (i2w b))) (state.refs s) })
                  else Rerr (Rabort Rtype_error)
                | _ :: _ => Rerr (Rabort Rtype_error))
              | _ => Rerr (Rabort Rtype_error))
          | _ => Rerr (Rabort Rtype_error))
      | .RefArray =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | v795 :: v796 =>
          match v796 with
          | [] => Rerr (Rabort Rtype_error)
          | v :: v800 =>
            match v795 with
            | .Number i' =>
              (match v800 with
              | [] =>
                if int_of_num (0 : Nat) ≤ i' then
                  let ptr := LEAST fun (ptr : Nat) => ¬IN ptr (domain (state.refs s));
                  Rval
                    (dataSem.v.RefPtr True ptr,
                      { s with refs := sptree.insert ptr (ValueArray (REPLICATE (Num i') v)) (state.refs s) })
                else Rerr (Rabort Rtype_error)
              | _ :: _ => Rerr (Rabort Rtype_error))
            | _ => Rerr (Rabort Rtype_error))
      | .ScanByte neq =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | v823 :: v824 =>
          match v824 with
          | [] => Rerr (Rabort Rtype_error)
          | v827 :: v828 =>
            match v828 with
            | [] => Rerr (Rabort Rtype_error)
            | v831 :: v832 =>
              match v832 with
              | [] => Rerr (Rabort Rtype_error)
              | v835 :: v836 =>
                match v835 with
                | .RefPtr _ ptr'''' =>
                  (match v831 with
                  | .Number b =>
                    (match v827 with
                    | .Number «end» =>
                      (match v823 with
                      | .Number start =>
                        (match v836 with
                        | [] =>
                          (match lookup ptr'''' (state.refs s) with
                          | none => Rerr (Rabort Rtype_error)
                          | some v1 =>
                            match v1 with
                            | .ByteArray _ ws =>
                              if
                                  int_of_num (0 : Nat) ≤ start ∧
                                    start ≤ int_of_num (LENGTH ws) ∧
                                      int_of_num (0 : Nat) ≤ «end» ∧
                                        «end» ≤ int_of_num (LENGTH ws) ∧
                                          int_of_num (0 : Nat) ≤ b ∧ b < int_of_num (256 : Nat) then
                                Rval
                                  (v.Number
                                      (int_of_num
                                        (if Num «end» ≤ Num start then Num «end»
                                        else
                                          Num start +
                                            LENGTH
                                              (Prod.fst
                                                (SPLITP (fun (w : word (Fin (8 : Nat))) => (w = i2w b) = ¬neq)
                                                  (DROP (Num start) (TAKE (Num «end») ws)))))),
                                    s)
                              else Rerr (Rabort Rtype_error)
                            | _ => Rerr (Rabort Rtype_error))
                        | _ :: _ => Rerr (Rabort Rtype_error))
                      | _ => Rerr (Rabort Rtype_error))
                    | _ => Rerr (Rabort Rtype_error))
                  | _ => Rerr (Rabort Rtype_error))
                | _ => Rerr (Rabort Rtype_error))
      | .DerefByte =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | v907 :: v908 =>
          match v907 with
          | .RefPtr _ ptr''''' =>
            (match v908 with
            | [] => Rerr (Rabort Rtype_error)
            | v927 :: v928 =>
              match v927 with
              | .Number i'' =>
                (match v928 with
                | [] =>
                  (match lookup ptr''''' (state.refs s) with
                  | none => Rerr (Rabort Rtype_error)
                  | some v1 =>
                    match v1 with
                    | .ByteArray _ ws =>
                      if int_of_num (0 : Nat) ≤ i'' ∧ i'' < int_of_num (LENGTH ws) then
                        Rval (v.Number (int_of_num (w2n (EL (Num i'') ws))), s)
                      else Rerr (Rabort Rtype_error)
                    | _ => Rerr (Rabort Rtype_error))
                | _ :: _ => Rerr (Rabort Rtype_error))
              | _ => Rerr (Rabort Rtype_error))
          | _ => Rerr (Rabort Rtype_error))
      | .UpdateByte =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | v951 :: v952 =>
          match v951 with
          | .RefPtr _ ptr''''''' =>
            (match v952 with
            | [] => Rerr (Rabort Rtype_error)
            | v971 :: v972 =>
              match v972 with
              | [] => Rerr (Rabort Rtype_error)
              | v975 :: v976 =>
                match v975 with
                | .Number b' =>
                  (match v971 with
                  | .Number i'''' =>
                    (match v976 with
                    | [] =>
                      (match lookup ptr''''''' (state.refs s) with
                      | none => Rerr (Rabort Rtype_error)
                      | some v1 =>
                        match v1 with
                        | .ByteArray f bs =>
                          if
                              int_of_num (0 : Nat) ≤ i'''' ∧
                                i'''' < int_of_num (LENGTH bs) ∧
                                  ∃ (w : word (Fin (8 : Nat))), b' = int_of_num (w2n w) then
                            Rval
                              (Unit,
                                { s with
                                  refs :=
                                    sptree.insert ptr''''''' (bvlSem.ByteArray f (LUPDATE (i2w b') (Num i'''') bs))
                                      (state.refs s) })
                          else Rerr (Rabort Rtype_error)
                        | _ => Rerr (Rabort Rtype_error))
                    | _ :: _ => Rerr (Rabort Rtype_error))
                  | _ => Rerr (Rabort Rtype_error))
                | _ => Rerr (Rabort Rtype_error))
          | _ => Rerr (Rabort Rtype_error))
      | .DerefBit =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | v1015 :: v1016 =>
          match v1015 with
          | .RefPtr _ ptr'''''' =>
            (match v1016 with
            | [] => Rerr (Rabort Rtype_error)
            | v1035 :: v1036 =>
              match v1035 with
              | .Number i''' =>
                (match v1036 with
                | [] =>
                  (match lookup ptr'''''' (state.refs s) with
                  | none => Rerr (Rabort Rtype_error)
                  | some v1 =>
                    match v1 with
                    | .ByteArray _ ws =>
                      if int_of_num (0 : Nat) ≤ i''' ∧ i''' < int_of_num (8 : Nat) * int_of_num (LENGTH ws) then
                        Rval
                          (v.Block (0 : Nat)
                              (b2n (fcp_index (EL (Num i''' / ((8 : Nat) : Nat)) ws) (Num i''' % ((8 : Nat) : Nat))))
                              [],
                            s)
                      else Rerr (Rabort Rtype_error)
                    | _ => Rerr (Rabort Rtype_error))
                | _ :: _ => Rerr (Rabort Rtype_error))
              | _ => Rerr (Rabort Rtype_error))
          | _ => Rerr (Rabort Rtype_error))
      | .UpdateBit =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | v1059 :: v1060 =>
          match v1059 with
          | .RefPtr _ ptr'''''''' =>
            (match v1060 with
            | [] => Rerr (Rabort Rtype_error)
            | v1079 :: v1080 =>
              match v1080 with
              | [] => Rerr (Rabort Rtype_error)
              | v' :: v1084 =>
                match v1079 with
                | .Number i''''' =>
                  (match v1084 with
                  | [] =>
                    (match (lookup ptr'''''''' (state.refs s), dest_Boolv v') with
                    | (v2, v3) =>
                      match v2 with
                      | none => Rerr (Rabort Rtype_error)
                      | some v5 =>
                        match v5 with
                        | .ByteArray f bs =>
                          (match v3 with
                          | none => Rerr (Rabort Rtype_error)
                          | some b =>
                            if
                                int_of_num (0 : Nat) ≤ i''''' ∧
                                  i''''' < int_of_num (8 : Nat) * int_of_num (LENGTH bs) then
                              Rval
                                (Unit,
                                  { s with
                                    refs :=
                                      sptree.insert ptr''''''''
                                        (bvlSem.ByteArray f
                                          (LUPDATE
                                            (FCP_UPDATE (Num i''''' % ((8 : Nat) : Nat)) b
                                              (EL (Num i''''' / ((8 : Nat) : Nat)) bs))
                                            (Num i''''' / ((8 : Nat) : Nat)) bs))
                                        (state.refs s) })
                            else Rerr (Rabort Rtype_error))
                        | _ => Rerr (Rabort Rtype_error))
                  | _ :: _ => Rerr (Rabort Rtype_error))
                | _ => Rerr (Rabort Rtype_error))
          | _ => Rerr (Rabort Rtype_error))
      | .CopyWord v646 =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | v1107 :: v1108 =>
          match v1108 with
          | [] => Rerr (Rabort Rtype_error)
          | v1111 :: v1112 =>
            match v1112 with
            | [] => Rerr (Rabort Rtype_error)
            | v1115 :: v1116 =>
              match v1116 with
              | [] =>
                (match v1115 with
                | .Number len''' =>
                  (match v1111 with
                  | .Number srcoff'' =>
                    (if v646 then
                      match v1107 with
                      | .Block _ _ ws' =>
                        (match copy_array (ws', srcoff'') len''' none with
                        | none => Rerr (Rabort Rtype_error)
                        | some ds =>
                          if ds = [] then Rval (v.Block (0 : Nat) (0 : Nat) [], s)
                          else
                            with_fresh_ts s (1 : Nat) fun (ts : Nat) (next : state γ ffi) =>
                              Rval (v.Block ts (0 : Nat) ds, next))
                      | .RefPtr _ src''' =>
                        (match lookup src''' (state.refs s) with
                        | none => Rerr (Rabort Rtype_error)
                        | some v1 =>
                          match v1 with
                          | .ValueArray ws =>
                            (match copy_array (ws, srcoff'') len''' none with
                            | none => Rerr (Rabort Rtype_error)
                            | some ds =>
                              if ds = [] then Rval (v.Block (0 : Nat) (0 : Nat) [], s)
                              else
                                with_fresh_ts s (1 : Nat) fun (ts : Nat) (next : state γ ffi) =>
                                  Rval (v.Block ts (0 : Nat) ds, next))
                          | _ => Rerr (Rabort Rtype_error))
                      | _ => Rerr (Rabort Rtype_error)
                    else Rerr (Rabort Rtype_error))
                  | _ => Rerr (Rabort Rtype_error))
                | _ => Rerr (Rabort Rtype_error))
              | v1119 :: v1120 =>
                match v1119 with
                | .RefPtr _ dst' =>
                  (match v1120 with
                  | [] => Rerr (Rabort Rtype_error)
                  | v1187 :: v1188 =>
                    match v1187 with
                    | .Number dstoff =>
                      (match v1115 with
                      | .Number len'' =>
                        (match v1111 with
                        | .Number srcoff' =>
                          (match v1188 with
                          | [] =>
                            (if v646 then Rerr (Rabort Rtype_error)
                            else
                              match v1107 with
                              | .Block _ _ ws =>
                                (match lookup dst' (state.refs s) with
                                | none => Rerr (Rabort Rtype_error)
                                | some v1 =>
                                  match v1 with
                                  | .ValueArray ds =>
                                    (match copy_array (ws, srcoff') len'' (some (ds, dstoff)) with
                                    | none => Rerr (Rabort Rtype_error)
                                    | some ds =>
                                      Rval (Unit, { s with refs := sptree.insert dst' (ValueArray ds) (state.refs s) }))
                                  | _ => Rerr (Rabort Rtype_error))
                              | .RefPtr _ src'' =>
                                (match (lookup src'' (state.refs s), lookup dst' (state.refs s)) with
                                | (v2, v3) =>
                                  match v2 with
                                  | none => Rerr (Rabort Rtype_error)
                                  | some v5 =>
                                    match v5 with
                                    | .ValueArray ws =>
                                      (match v3 with
                                      | none => Rerr (Rabort Rtype_error)
                                      | some v27 =>
                                        match v27 with
                                        | .ValueArray ds =>
                                          (match copy_array (ws, srcoff') len'' (some (ds, dstoff)) with
                                          | none => Rerr (Rabort Rtype_error)
                                          | some ds =>
                                            Rval
                                              (Unit,
                                                { s with refs := sptree.insert dst' (ValueArray ds) (state.refs s) }))
                                        | _ => Rerr (Rabort Rtype_error))
                                    | _ => Rerr (Rabort Rtype_error))
                              | _ => Rerr (Rabort Rtype_error))
                          | _ :: _ => Rerr (Rabort Rtype_error))
                        | _ => Rerr (Rabort Rtype_error))
                      | _ => Rerr (Rabort Rtype_error))
                    | _ => Rerr (Rabort Rtype_error))
                | _ => Rerr (Rabort Rtype_error))
      | .CopyByte v647 =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | v1259 :: v1260 =>
          match v1259 with
          | .RefPtr _ src' =>
            (match v1260 with
            | [] => Rerr (Rabort Rtype_error)
            | v1279 :: v1280 =>
              match v1280 with
              | [] => Rerr (Rabort Rtype_error)
              | v1283 :: v1284 =>
                match v1284 with
                | [] =>
                  (match v1283 with
                  | .Number len' =>
                    (match v1279 with
                    | .Number srcoff =>
                      (if v647 then
                        match lookup src' (state.refs s) with
                        | none => Rerr (Rabort Rtype_error)
                        | some v1 =>
                          match v1 with
                          | .ByteArray _ ws =>
                            (match copy_array (ws, srcoff) len' none with
                            | none => Rerr (Rabort Rtype_error)
                            | some ds =>
                              let ptr := LEAST fun (ptr : Nat) => ¬IN ptr (domain (state.refs s));
                              Rval
                                (v.RefPtr True ptr,
                                  { s with refs := sptree.insert ptr (bvlSem.ByteArray True ds) (state.refs s) }))
                          | _ => Rerr (Rabort Rtype_error)
                      else Rerr (Rabort Rtype_error))
                    | _ => Rerr (Rabort Rtype_error))
                  | _ => Rerr (Rabort Rtype_error))
                | v1287 :: v1288 =>
                  match v1287 with
                  | .RefPtr _ dst'' =>
                    (match v1288 with
                    | [] => Rerr (Rabort Rtype_error)
                    | v1339 :: v1340 =>
                      match v1339 with
                      | .Number dstoff' =>
                        (match v1283 with
                        | .Number len'''' =>
                          (match v1279 with
                          | .Number srcoff''' =>
                            (match v1340 with
                            | [] =>
                              (if v647 then Rerr (Rabort Rtype_error)
                              else
                                match (lookup src' (state.refs s), lookup dst'' (state.refs s)) with
                                | (v2, v3) =>
                                  match v2 with
                                  | none => Rerr (Rabort Rtype_error)
                                  | some v5 =>
                                    match v5 with
                                    | .ByteArray _ ws =>
                                      (match v3 with
                                      | none => Rerr (Rabort Rtype_error)
                                      | some v27 =>
                                        match v27 with
                                        | .ByteArray fl ds =>
                                          (match copy_array (ws, srcoff''') len'''' (some (ds, dstoff')) with
                                          | none => Rerr (Rabort Rtype_error)
                                          | some ds =>
                                            Rval
                                              (Unit,
                                                { s with
                                                  refs :=
                                                    sptree.insert dst'' (bvlSem.ByteArray fl ds) (state.refs s) }))
                                        | _ => Rerr (Rabort Rtype_error))
                                    | _ => Rerr (Rabort Rtype_error))
                            | _ :: _ => Rerr (Rabort Rtype_error))
                          | _ => Rerr (Rabort Rtype_error))
                        | _ => Rerr (Rabort Rtype_error))
                      | _ => Rerr (Rabort Rtype_error))
                  | _ => Rerr (Rabort Rtype_error))
          | _ => Rerr (Rabort Rtype_error))
      | .StringCmp b'' cmp =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | v1395 :: v1396 =>
          match v1395 with
          | .RefPtr _ s1 =>
            (match v1396 with
            | [] => Rerr (Rabort Rtype_error)
            | v1415 :: v1416 =>
              match v1415 with
              | .RefPtr _ s2 =>
                (match v1416 with
                | [] =>
                  (match (lookup s1 (state.refs s), lookup s2 (state.refs s)) with
                  | (v2, v3) =>
                    match v2 with
                    | none => Rerr (Rabort Rtype_error)
                    | some v5 =>
                      match v5 with
                      | .ByteArray _ ws1 =>
                        (match v3 with
                        | none => Rerr (Rabort Rtype_error)
                        | some v27 =>
                          match v27 with
                          | .ByteArray _ ws2 =>
                            let s1 := implode (MAP (CHR ∘ w2n) ws1);
                            let s2 := implode (MAP (CHR ∘ w2n) ws2);
                            Rval (Boolv (str_cmp b'' cmp s1 s2), s)
                          | _ => Rerr (Rabort Rtype_error))
                      | _ => Rerr (Rabort Rtype_error))
                | _ :: _ => Rerr (Rabort Rtype_error))
              | _ => Rerr (Rabort Rtype_error))
          | _ => Rerr (Rabort Rtype_error))
      | .XorByte =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | v1439 :: v1440 =>
          match v1439 with
          | .RefPtr _ dst =>
            (match v1440 with
            | [] => Rerr (Rabort Rtype_error)
            | v1459 :: v1460 =>
              match v1459 with
              | .RefPtr _ src =>
                (match v1460 with
                | [] =>
                  (match (lookup src (state.refs s), lookup dst (state.refs s)) with
                  | (v2, v3) =>
                    match v2 with
                    | none => Rerr (Rabort Rtype_error)
                    | some v5 =>
                      match v5 with
                      | .ByteArray _ ws =>
                        (match v3 with
                        | none => Rerr (Rabort Rtype_error)
                        | some v27 =>
                          match v27 with
                          | .ByteArray f ds =>
                            (match xor_bytes ws ds with
                            | none => Rerr (Rabort Rtype_error)
                            | some ds1 =>
                              Rval (Unit, { s with refs := sptree.insert dst (bvlSem.ByteArray f ds1) (state.refs s) }))
                          | _ => Rerr (Rabort Rtype_error))
                      | _ => Rerr (Rabort Rtype_error))
                | _ :: _ => Rerr (Rabort Rtype_error))
              | _ => Rerr (Rabort Rtype_error))
          | _ => Rerr (Rabort Rtype_error))
      | .BoundsCheckArray =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | v3 :: v4 =>
          match v3 with
          | .RefPtr _ ptr =>
            (match v4 with
            | [] => Rerr (Rabort Rtype_error)
            | v32 :: v33 =>
              match v32 with
              | .Number i =>
                (match v33 with
                | [] =>
                  (match lookup ptr (state.refs s) with
                  | none => Rerr (Rabort Rtype_error)
                  | some v1 =>
                    match v1 with
                    | .ValueArray ws => Rval (Boolv (int_of_num (0 : Nat) ≤ i ∧ i < int_of_num (LENGTH ws)), s)
                    | _ => Rerr (Rabort Rtype_error))
                | _ :: _ => Rerr (Rabort Rtype_error))
              | _ => Rerr (Rabort Rtype_error))
          | _ => Rerr (Rabort Rtype_error))
      | .BoundsCheckBit =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | v3 :: v4 =>
          match v3 with
          | .RefPtr _ ptr =>
            (match v4 with
            | [] => Rerr (Rabort Rtype_error)
            | v32 :: v33 =>
              match v32 with
              | .Number i =>
                (match v33 with
                | [] =>
                  (match lookup ptr (state.refs s) with
                  | none => Rerr (Rabort Rtype_error)
                  | some v1 =>
                    match v1 with
                    | .ByteArray _ ws =>
                      Rval (Boolv (int_of_num (0 : Nat) ≤ i ∧ i < int_of_num (8 : Nat) * int_of_num (LENGTH ws)), s)
                    | _ => Rerr (Rabort Rtype_error))
                | _ :: _ => Rerr (Rabort Rtype_error))
              | _ => Rerr (Rabort Rtype_error))
          | _ => Rerr (Rabort Rtype_error))
      | .BoundsCheckByte v650 =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | v3 :: v4 =>
          match v3 with
          | .RefPtr _ ptr =>
            (match v4 with
            | [] => Rerr (Rabort Rtype_error)
            | v32 :: v33 =>
              match v32 with
              | .Number i =>
                (match v33 with
                | [] =>
                  (match lookup ptr (state.refs s) with
                  | none => Rerr (Rabort Rtype_error)
                  | some v1 =>
                    match v1 with
                    | .ByteArray _ ws =>
                      Rval
                        (Boolv
                            (int_of_num (0 : Nat) ≤ i ∧
                              (if v650 then LE.le else LT.lt : Int → Int → Prop) i (int_of_num (LENGTH ws))),
                          s)
                    | _ => Rerr (Rabort Rtype_error))
                | _ :: _ => Rerr (Rabort Rtype_error))
              | _ => Rerr (Rabort Rtype_error))
          | _ => Rerr (Rabort Rtype_error))
      | .MutCons tag'''''''''' i''''''' =>
        let ptr := LEAST fun (ptr : Nat) => ¬IN ptr (domain (state.refs s));
        if i''''''' ≥ LENGTH xs then Rerr (Rabort Rtype_error)
        else
          let l := TAKE i''''''' xs;
          let c := EL i''''''' xs;
          let r := DROP (i''''''' + ((1 : Nat) : Nat)) xs;
          Rval
            (v.RefPtr False ptr,
              { s with refs := sptree.insert ptr (MutBlock tag'''''''''' False l c r) (state.refs s) })
      | .UpdateCons =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | v1483 :: v1484 =>
          match v1483 with
          | .RefPtr _ ptr'''''''''' =>
            (match v1484 with
            | [] => Rerr (Rabort Rtype_error)
            | v1503 :: v1504 =>
              match v1504 with
              | [] => Rerr (Rabort Rtype_error)
              | x'' :: v1508 =>
                match v1503 with
                | .Number i'''''''' =>
                  (match v1508 with
                  | [] =>
                    (match lookup ptr'''''''''' (state.refs s) with
                    | none => Rerr (Rabort Rtype_error)
                    | some v1 =>
                      match v1 with
                      | .MutBlock tag finalised l _ r =>
                        if ¬i'''''''' = int_of_num (LENGTH l) ∨ finalised then Rerr (Rabort Rtype_error)
                        else
                          Rval
                            (Unit,
                              { s with
                                refs := sptree.insert ptr'''''''''' (MutBlock tag False l x'' r) (state.refs s) })
                      | _ => Rerr (Rabort Rtype_error))
                  | _ :: _ => Rerr (Rabort Rtype_error))
                | _ => Rerr (Rabort Rtype_error))
          | _ => Rerr (Rabort Rtype_error))
      | .FinaliseCons =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | x''' :: v1532 =>
          match v1532 with
          | [] =>
            (match finalise_cons x''' (state.refs s) (state.tstamps s) with
            | none => Rerr (Rabort Rtype_error)
            | some v1 =>
              match v1 with
              | (v, v3) =>
                match v3 with
                | (refs', ts') => Rval (v, { s with refs := refs', tstamps := ts' }))
          | _ :: _ => Rerr (Rabort Rtype_error))
      | .ConfigGC =>
        (match xs with
        | [] => Rerr (Rabort Rtype_error)
        | v1539 :: v1540 =>
          match v1540 with
          | [] => Rerr (Rabort Rtype_error)
          | v1543 :: v1544 =>
            match v1543 with
            | .Number _ =>
              (match v1539 with
              | .Number _ =>
                (match v1544 with
                | [] => Rval (Unit, s)
                | _ :: _ => Rerr (Rabort Rtype_error))
              | _ => Rerr (Rabort Rtype_error))
            | _ => Rerr (Rabort Rtype_error))
      | _ => Rerr (Rabort Rtype_error))
    | .Install => Rerr (Rabort Rtype_error)
    | .ThunkOp v71 =>
      match (v71, xs) with
      | (v4, v5) =>
        match v5 with
        | [] => Rerr (Rabort Rtype_error)
        | v :: v9 =>
          match v4 with
          | .AllocThunk m =>
            (match v9 with
            | [] =>
              if bad_thunk_update m v (state.refs s) then Rerr (Rabort Rtype_error)
              else
                let ptr := LEAST fun (ptr : Nat) => ¬IN ptr (domain (state.refs s));
                Rval
                  (dataSem.v.RefPtr False ptr, { s with refs := sptree.insert ptr (bvlSem.Thunk m v) (state.refs s) })
            | _ :: _ => Rerr (Rabort Rtype_error))
          | .UpdateThunk m' =>
            (match v9 with
            | [] => Rerr (Rabort Rtype_error)
            | v' :: v31 =>
              match v with
              | .RefPtr v46 ptr =>
                (match v31 with
                | [] =>
                  (if v46 then Rerr (Rabort Rtype_error)
                  else
                    if bad_thunk_update m' v' (state.refs s) then Rerr (Rabort Rtype_error)
                    else
                      match lookup ptr (state.refs s) with
                      | none => Rerr (Rabort Rtype_error)
                      | some v2 =>
                        match v2 with
                        | .Thunk v16 _ =>
                          (match v16 with
                          | .Evaluated => Rerr (Rabort Rtype_error)
                          | .NotEvaluated =>
                            Rval (Unit, { s with refs := sptree.insert ptr (bvlSem.Thunk m' v') (state.refs s) }))
                        | _ => Rerr (Rabort Rtype_error))
                | _ :: _ => Rerr (Rabort Rtype_error))
              | _ => Rerr (Rabort Rtype_error))
          | .ForceThunk => Rerr (Rabort Rtype_error)

/- HOL4: ∀op vs s.
    do_app op vs s =
    if op = Install then do_install vs (s with <|stack_max := NONE; stack_frame_sizes := LN|>)
    else if MEM op [IntOp Greater; IntOp GreaterEq] then Rerr (Rabort Rtype_error)
    else
      case do_space op vs s of
        NONE => Rerr (Rabort Rtype_error)
      | SOME s1 => do_app_aux op vs (do_stack op vs (do_lim_safe s1 op vs)) -/
def do_app {γ ffi : Type} (op : closLang.op) (vs : List v) (s : state γ ffi) : result (v × state γ ffi) v :=
  if op = Install then do_install vs { s with stack_max := none, stack_frame_sizes := LN }
  else
    if IN op (LIST_TO_SET [IntOp closLang.Greater, IntOp GreaterEq]) then Rerr (Rabort Rtype_error)
    else
      match do_space op vs s with
      | none => Rerr (Rabort Rtype_error)
      | some s1 => do_app_aux op vs (do_stack op vs (do_lim_safe s1 op vs))






end dataSem

namespace dataSem
open HOL
open asm (Arch32 Arch64 arch_width)
open ast (thunk_mode)
open backend_common (metadata)
open bvlSem (ref)
open closLang (op)
open dataLang (Assign Call Force If MakeSpace Move Raise Return Skip Tick op_requires_names prog)
open ffi (Diverge FFI_outcome Fail Success Terminate behaviour ffi_state final_event io_event outcome)
open mlstring (mlstring)
open semanticPrimitives (Rabort Rerr Rffi_error Rraise Rtimeout_error Rtype_error Rval abort error_result result)

/- HOL4: (∀s. evaluate (Skip,s) = (NONE,s)) ∧
  (∀src s dest.
     evaluate (Move dest src,s) =
     case get_var src s.locals of NONE => (SOME (Rerr (Rabort Rtype_error)),s) | SOME v => (NONE,set_var dest v s)) ∧
  (∀s op names_opt dest args.
     evaluate (Assign dest op args names_opt,s) =
     if op_requires_names op ⇔ IS_NONE names_opt then (SOME (Rerr (Rabort Rtype_error)),s)
     else
       case get_vars args s.locals of
         NONE => (SOME (Rerr (Rabort Rtype_error)),s)
       | SOME xs =>
         case cut_state_opt names_opt s of
           NONE => (SOME (Rerr (Rabort Rtype_error)),s)
         | SOME v =>
           case do_app op xs v of
             Rval (v3,v4) => (NONE,set_var dest v3 (install_sfs op v4))
           | Rerr e => (SOME (Rerr e),flush_state T (install_sfs op v))) ∧
  (∀s. evaluate (Tick,s) =
       if s.clock = 0 then (SOME (Rerr (Rabort Rtimeout_error)),flush_state T s) else (NONE,dec_clock s)) ∧
  (∀s names k.
     evaluate (MakeSpace k names,s) =
     case cut_env names s.locals of
       NONE => (SOME (Rerr (Rabort Rtype_error)),s)
     | SOME env => (NONE,add_space (s with locals := env) k)) ∧
  (∀s n.
     evaluate (Raise n,s) =
     case get_var n s.locals of
       NONE => (SOME (Rerr (Rabort Rtype_error)),s)
     | SOME x => case jump_exc s of NONE => (SOME (Rerr (Rabort Rtype_error)),s) | SOME v => (SOME (Rerr (Rraise x)),v)) ∧
  (∀s ns.
     evaluate (Return ns,s) =
     case get_vars ns s.locals of
       NONE => (SOME (Rerr (Rabort Rtype_error)),s)
     | SOME xs => (SOME (Rval xs),flush_state F s)) ∧
  (∀s c2 c1.
     evaluate (Seq c1 c2,s) = (let (res,s1) = evaluate (c1,s) in if res = NONE then evaluate (c2,s1) else (res,s1))) ∧
  (∀s n c2 c1.
     evaluate (If n c1 c2,s) =
     case get_var n s.locals of
       NONE => (SOME (Rerr (Rabort Rtype_error)),s)
     | SOME x =>
       if isBool T x then evaluate (c1,s)
       else if isBool F x then evaluate (c2,s)
       else (SOME (Rerr (Rabort Rtype_error)),s)) ∧
  (∀src s ret loc.
     evaluate (Force ret loc src,s) =
     case get_var src s.locals of
       NONE => (SOME (Rerr (Rabort Rtype_error)),s)
     | SOME thunk_v =>
       case dest_thunk thunk_v s.refs of
         BadRef => (SOME (Rerr (Rabort Rtype_error)),s)
       | NotThunk => (SOME (Rerr (Rabort Rtype_error)),s)
       | IsThunk Evaluated v =>
         (case ret of
            NONE => (SOME (Rval [v]),flush_state F s)
          | SOME (dest,names) =>
            case cut_env names s.locals of
              NONE => (SOME (Rerr (Rabort Rtype_error)),s)
            | SOME env => (NONE,set_var dest v (s with locals := env)))
       | IsThunk NotEvaluated v =>
         case find_code (SOME loc) [thunk_v; v] s.code s.stack_frame_sizes of
           NONE => (SOME (Rerr (Rabort Rtype_error)),s)
         | SOME (args1,prog,ss) =>
           case ret of
             NONE =>
               if s.clock = 0 then (SOME (Rerr (Rabort Rtimeout_error)),s with <|stack := []; locals := LN|>)
               else
                 (case evaluate (prog,call_env args1 ss (dec_clock s)) of
                    (NONE,s') => (SOME (Rerr (Rabort Rtype_error)),s')
                  | (SOME res,s') => (SOME res,s'))
           | SOME (dest,names) =>
             case cut_env names s.locals of
               NONE => (SOME (Rerr (Rabort Rtype_error)),s)
             | SOME env =>
               (let
                  s1 = call_env args1 ss (push_env env F (dec_clock s))
                in
                  if s.clock = 0 then (SOME (Rerr (Rabort Rtimeout_error)),s1 with <|stack := []; locals := LN|>)
                  else
                    case evaluate (prog,s1) of
                      (NONE,s2) => (SOME (Rerr (Rabort Rtype_error)),s2)
                    | (SOME (Rval xs),s2) =>
                      if LENGTH xs = 1 then
                        case pop_env s2 of
                          NONE => (SOME (Rerr (Rabort Rtype_error)),s2)
                        | SOME s1 => (NONE,set_var dest (HD xs) s1)
                      else (SOME (Rerr (Rabort Rtype_error)),s2)
                    | (SOME (Rerr v9),s2) => (SOME (Rerr v9),s2))) ∧
  ∀s ret handler dest args.
    evaluate (Call ret dest args handler,s) =
    case get_vars args s.locals of
      NONE => (SOME (Rerr (Rabort Rtype_error)),s)
    | SOME xs =>
      case find_code dest xs s.code s.stack_frame_sizes of
        NONE => (SOME (Rerr (Rabort Rtype_error)),s)
      | SOME (args1,prog,ss) =>
        case ret of
          NONE =>
            if handler = NONE then
              if s.clock = 0 then (SOME (Rerr (Rabort Rtimeout_error)),flush_state T s)
              else
                case evaluate (prog,call_env args1 ss (dec_clock s)) of
                  (NONE,s') => (SOME (Rerr (Rabort Rtype_error)),s')
                | (SOME res,s') => (SOME res,s')
            else (SOME (Rerr (Rabort Rtype_error)),s)
        | SOME (ns,names) =>
          if ¬ALL_DISTINCT ns then (SOME (Rerr (Rabort Rtype_error)),s)
          else
            case cut_env names s.locals of
              NONE => (SOME (Rerr (Rabort Rtype_error)),s)
            | SOME env =>
              (let
                 s1 = call_env args1 ss (push_env env (IS_SOME handler) (dec_clock s))
               in
                 if s.clock = 0 then (SOME (Rerr (Rabort Rtimeout_error)),s1 with <|stack := []; locals := LN|>)
                 else
                   case evaluate (prog,s1) of
                     (NONE,s2) => (SOME (Rerr (Rabort Rtype_error)),s2)
                   | (SOME (Rval xs'),s2) =>
                     if LENGTH xs' = LENGTH ns then
                       case pop_env s2 of
                         NONE => (SOME (Rerr (Rabort Rtype_error)),s2)
                       | SOME s1 => (NONE,set_vars ns xs' s1)
                     else (SOME (Rerr (Rabort Rtype_error)),s2)
                   | (SOME (Rerr (Rraise x)),s2) =>
                     (case handler of NONE => (SOME (Rerr (Rraise x)),s2) | SOME (n,h) => evaluate (h,set_var n x s2))
                   | (SOME (Rerr (Rabort v14)),s2) => (SOME (Rerr (Rabort v14)),s2)) -/
theorem evaluateAux_push_env_clock {γ ffi : Type} (env : spt v) (b : Prop) (s : state γ ffi) : (push_env env b s).clock = s.clock := by
  unfold push_env; split <;> rfl

theorem evaluateAux_fix_clock_le {α β γ δ ε : Type} {s : state δ ε} {x : α × state β γ} {r : α} {s1 : state β γ}
    (h : fix_clock s x = (r, s1)) : s1.clock ≤ s.clock := by
  obtain ⟨a, b⟩ := x
  simp only [fix_clock] at h
  injection h with _ h; subst h; show MIN s.clock b.clock ≤ s.clock; unfold MIN; split <;> omega

theorem evaluateAux_fix_clock_id {α γ ffi : Type} {s : state γ ffi} {x : α × state γ ffi} (h : x.2.clock ≤ s.clock) : fix_clock s x = x := by
  obtain ⟨a, b⟩ := x
  have : MIN s.clock b.clock = b.clock := by
    have h : b.clock ≤ s.clock := h
    unfold MIN; split <;> omega
  simp only [fix_clock, this]

theorem evaluateAux_clock_step {γ ffi : Type} {s : state γ ffi} (h : ¬ s.clock = 0) : s.clock - 1 < s.clock :=
  Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos

theorem evaluateAux_do_app_aux_clock {γ ffi : Type} (op : closLang.op) (vs : List v) (s : state γ ffi) :
    ∀ r, do_app_aux op vs s = Rval r → r.2.clock = s.clock := by
  unfold do_app_aux with_fresh_ts
  repeat' split
  all_goals first
    | (intro r h; cases h; done)
    | (intro r h; cases h; rfl)
    | skip

theorem evaluateAux_do_app_clock {γ ffi : Type} (op : closLang.op) (vs : List v) (s : state γ ffi) :
    ∀ r, do_app op vs s = Rval r → r.2.clock = s.clock := by
  intro r h
  unfold do_app at h
  split at h
  · revert h; unfold do_install; dsimp only
    (repeat' split) <;> intro h <;> first | (cases h; done) | (cases h; rfl)
  · split at h
    · cases h
    · split at h
      · cases h
      · next s1 hs =>
        rw [evaluateAux_do_app_aux_clock _ _ _ _ h]
        have h2 : s1.clock = s.clock := by
          unfold do_space consume_space at hs
          (repeat' split at hs) <;> first | (cases hs; done) | (cases hs; rfl)
        exact h2

local macro "evaluate_dec" : tactic => `(tactic| first
  | exact Prod.Lex.left _ _ (evaluateAux_clock_step (by assumption))
  | (apply Prod.Lex.left
     show (push_env _ _ _).clock < _
     rw [evaluateAux_push_env_clock]; exact evaluateAux_clock_step (by assumption))
  | (apply Prod.Lex.left
     refine Nat.lt_of_le_of_lt (evaluateAux_fix_clock_le (by assumption)) ?_
     show (push_env _ _ _).clock < _
     rw [evaluateAux_push_env_clock]; exact evaluateAux_clock_step (by assumption))
  | (apply Prod.Lex.right; simp only [dataLang.prog.Seq.sizeOf_spec, dataLang.prog.If.sizeOf_spec]; omega)
  | (apply Prod.Lex.left
     have h1 := evaluateAux_fix_clock_le (by assumption)
     refine Nat.lt_of_le_of_lt h1 ?_
     show (push_env _ _ _).clock < _
     rw [evaluateAux_push_env_clock]; exact evaluateAux_clock_step (by assumption))
  | (rcases Nat.lt_or_eq_of_le (evaluateAux_fix_clock_le (by assumption)) with h1 | h1
     · exact Prod.Lex.left _ _ h1
     · simp only [h1]; apply Prod.Lex.right; simp only [dataLang.prog.Seq.sizeOf_spec]; omega))
def evaluate {γ ffi : Type} : prog × state γ ffi → Option (result (List v) v) × state γ ffi
  | (Skip, s) => (none, s)
  | (Move dest src, s) =>
    match get_var src (state.locals s) with
    | none => (some (Rerr (Rabort Rtype_error)), s)
    | some v => (none, set_var dest v s)
  | (Assign dest op args names_opt, s) =>
    if op_requires_names op = IS_NONE names_opt then (some (Rerr (Rabort Rtype_error)), s)
    else
      match get_vars args (state.locals s) with
      | none => (some (Rerr (Rabort Rtype_error)), s)
      | some xs =>
        match cut_state_opt names_opt s with
        | none => (some (Rerr (Rabort Rtype_error)), s)
        | some v =>
          match do_app op xs v with
          | .Rval (v3, v4) => (none, set_var dest v3 (install_sfs op v4))
          | .Rerr e => (some (Rerr e), flush_state True (install_sfs op v))
  | (Tick, s) =>
    if state.clock s = 0 then (some (Rerr (Rabort Rtimeout_error)), flush_state True s) else (none, dec_clock s)
  | (MakeSpace k names, s) =>
    match cut_env names (state.locals s) with
    | none => (some (Rerr (Rabort Rtype_error)), s)
    | some env => (none, add_space { s with locals := env } k)
  | (Raise n, s) =>
    match get_var n (state.locals s) with
    | none => (some (Rerr (Rabort Rtype_error)), s)
    | some x =>
      match jump_exc s with
      | none => (some (Rerr (Rabort Rtype_error)), s)
      | some v => (some (Rerr (Rraise x)), v)
  | (Return ns, s) =>
    match get_vars ns (state.locals s) with
    | none => (some (Rerr (Rabort Rtype_error)), s)
    | some xs => (some (Rval xs), flush_state False s)
  | (dataLang.Seq c1 c2, s) =>
    match _h : fix_clock s (evaluate (c1, s)) with
    | (res, s1) => if res = none then evaluate (c2, s1) else (res, s1)
  | (If n c1 c2, s) =>
    match get_var n (state.locals s) with
    | none => (some (Rerr (Rabort Rtype_error)), s)
    | some x =>
      if isBool True x then evaluate (c1, s)
      else if isBool False x then evaluate (c2, s) else (some (Rerr (Rabort Rtype_error)), s)
  | (Force ret loc src, s) =>
    match get_var src (state.locals s) with
    | none => (some (Rerr (Rabort Rtype_error)), s)
    | some thunk_v =>
      match dest_thunk thunk_v (state.refs s) with
      | .IsThunk .Evaluated v =>
        (match ret with
        | none => (some (Rval [v]), flush_state False s)
        | some (dest, names) =>
          match cut_env names (state.locals s) with
          | none => (some (Rerr (Rabort Rtype_error)), s)
          | some env => (none, set_var dest v { s with locals := env }))
      | .IsThunk .NotEvaluated v =>
        (match find_code (some loc) [thunk_v, v] (state.code s) (state.stack_frame_sizes s) with
        | none => (some (Rerr (Rabort Rtype_error)), s)
        | some (args1, prog, ss) =>
          match ret with
          | none =>
            if state.clock s = 0 then (some (Rerr (Rabort Rtimeout_error)), { s with locals := LN, stack := [] })
            else
              match evaluate (prog, call_env args1 ss (dec_clock s)) with
              | (none, s') => (some (Rerr (Rabort Rtype_error)), s')
              | (some res, s') => (some res, s')
          | some (dest, names) =>
            match cut_env names (state.locals s) with
            | none => (some (Rerr (Rabort Rtype_error)), s)
            | some env =>
              let s1 := call_env args1 ss (push_env env False (dec_clock s));
              if state.clock s = 0 then
                (some (Rerr (Rabort Rtimeout_error)), { s1 with locals := LN, stack := [] })
              else
                match _h : fix_clock s1 (evaluate (prog, s1)) with
                | (none, s2) => (some (Rerr (Rabort Rtype_error)), s2)
                | (some (.Rval xs), s2) =>
                  if LENGTH xs = 1 then
                    match pop_env s2 with
                    | none => (some (Rerr (Rabort Rtype_error)), s2)
                    | some s1 => (none, set_var dest (HD xs) s1)
                  else (some (Rerr (Rabort Rtype_error)), s2)
                | (some (.Rerr e), s2) => (some (Rerr e), s2))
      | _ => (some (Rerr (Rabort Rtype_error)), s)
  | (Call ret dest args handler, s) =>
    match get_vars args (state.locals s) with
    | none => (some (Rerr (Rabort Rtype_error)), s)
    | some xs =>
      match find_code dest xs (state.code s) (state.stack_frame_sizes s) with
      | none => (some (Rerr (Rabort Rtype_error)), s)
      | some (args1, prog, ss) =>
        match ret with
        | none =>
          if handler = none then
            if state.clock s = 0 then (some (Rerr (Rabort Rtimeout_error)), flush_state True s)
            else
              match evaluate (prog, call_env args1 ss (dec_clock s)) with
              | (none, s') => (some (Rerr (Rabort Rtype_error)), s')
              | (some res, s') => (some res, s')
          else (some (Rerr (Rabort Rtype_error)), s)
        | some (ns, names) =>
          if ¬ALL_DISTINCT ns then (some (Rerr (Rabort Rtype_error)), s)
          else
            match cut_env names (state.locals s) with
            | none => (some (Rerr (Rabort Rtype_error)), s)
            | some env =>
              let s1 := call_env args1 ss (push_env env (IS_SOME handler) (dec_clock s));
              if state.clock s = 0 then (some (Rerr (Rabort Rtimeout_error)), { s1 with locals := LN, stack := [] })
              else
                match _h : fix_clock s1 (evaluate (prog, s1)) with
                | (none, s2) => (some (Rerr (Rabort Rtype_error)), s2)
                | (some (.Rval xs'), s2) =>
                  if LENGTH xs' = LENGTH ns then
                    match pop_env s2 with
                    | none => (some (Rerr (Rabort Rtype_error)), s2)
                    | some s1 => (none, set_vars ns xs' s1)
                  else (some (Rerr (Rabort Rtype_error)), s2)
                | (some (.Rerr (.Rraise x)), s2) =>
                  (match handler with
                  | none => (some (Rerr (Rraise x)), s2)
                  | some (n, h) => evaluate (h, set_var n x s2))
                | (some (.Rerr (.Rabort a)), s2) => (some (Rerr (Rabort a)), s2)
  termination_by x => (state.clock x.2, sizeOf x.1)
  decreasing_by all_goals evaluate_dec

theorem evaluateAux_clock {γ ffi : Type} (p : prog) (s : state γ ffi) : (evaluate (p, s)).2.clock ≤ s.clock := by
  have hfix : ∀ {α : Type} {t : state γ ffi} {x : α × state γ ffi} {r : α} {s1 : state γ ffi},
    fix_clock t x = (r, s1) → s1.clock ≤ t.clock := fun h => evaluateAux_fix_clock_le h
  have hpop : ∀ {t u : state γ ffi}, pop_env t = some u → u.clock = t.clock := by
    intro t u h; unfold pop_env at h
    (repeat' split at h) <;> first | (cases h; done) | (cases h; rfl)
  have hjump : ∀ {t u : state γ ffi}, jump_exc t = some u → u.clock = t.clock := by
    intro t u h; unfold jump_exc at h
    (repeat' split at h) <;> first | (cases h; done) | (cases h; rfl)
  have hcut : ∀ {n} {t u : state γ ffi}, cut_state_opt n t = some u → u.clock = t.clock := by
    intro n t u h; unfold cut_state_opt cut_state at h
    (repeat' split at h) <;> first | (cases h; done) | (cases h; rfl)
  have hfl : ∀ b (t : state γ ffi), (flush_state b t).clock = t.clock := by
    intro b t; unfold flush_state; split <;> rfl
  have hcall : ∀ a b (t : state γ ffi), (call_env a b t).clock = t.clock := fun _ _ _ => rfl
  have hset : ∀ a b (t : state γ ffi), (set_var a b t).clock = t.clock := fun _ _ _ => rfl
  have hsets : ∀ a b (t : state γ ffi), (set_vars a b t).clock = t.clock := fun _ _ _ => rfl
  have hinst : ∀ a (t : state γ ffi), (install_sfs a t).clock = t.clock := fun _ _ => rfl
  have hdec : ∀ (t : state γ ffi), (dec_clock t).clock = t.clock - 1 := fun _ => rfl
  have hadd : ∀ (t : state γ ffi) k, (add_space t k).clock = t.clock := fun _ _ => rfl
  have hpe : ∀ a b (t : state γ ffi), (push_env a b t).clock = t.clock := evaluateAux_push_env_clock
  have hop : ∀ {o xs} {t u : state γ ffi} {w}, do_app o xs t = Rval (w, u) → u.clock = t.clock := fun h => evaluateAux_do_app_clock _ _ _ _ h
  induction hn : s.clock using Nat.strongRecOn generalizing p s with
  | ind n ih =>
  subst hn
  have ih1 : ∀ p' (s' : state γ ffi), s'.clock < s.clock → (evaluate (p', s')).2.clock ≤ s'.clock := fun p' s' h => ih _ h p' s' rfl
  clear ih
  induction hp : sizeOf p using Nat.strongRecOn generalizing p s with
  | ind m ih =>
  subst hp
  have ih2 : ∀ p' (s' : state γ ffi), s'.clock ≤ s.clock → sizeOf p' < sizeOf p → (evaluate (p', s')).2.clock ≤ s'.clock := by
    intro p' s' h h'
    rcases Nat.lt_or_eq_of_le h with h1 | h1
    · exact ih1 p' s' h1
    · exact ih _ h' p' s' (fun a b hb => ih1 a b (h1 ▸ hb)) rfl
  clear ih
  have hce : ∀ a b (p : prog) r (t : state γ ffi), ¬ s.clock = 0 → evaluate (p, call_env a b (dec_clock s)) = (r, t) → t.clock ≤ s.clock := by
    intro a b p r t h0 h
    have h1 := ih1 p (call_env a b (dec_clock s)) (evaluateAux_clock_step h0)
    rw [h] at h1
    exact Nat.le_trans h1 (Nat.sub_le _ _)
  cases p with
  | Seq c1 c2 =>
    rw [evaluate]; split; next r s1 h =>
    have h1 := hfix h
    split
    · exact Nat.le_trans (ih2 c2 s1 h1 (by simp only [dataLang.prog.Seq.sizeOf_spec]; omega)) h1
    · exact h1
  | If n c1 c2 =>
    rw [evaluate]; (repeat' split)
    · exact Nat.le_refl _
    · exact ih2 c1 s (Nat.le_refl _) (by simp only [dataLang.prog.If.sizeOf_spec]; omega)
    · exact ih2 c2 s (Nat.le_refl _) (by simp only [dataLang.prog.If.sizeOf_spec]; omega)
    · exact Nat.le_refl _
  | _ =>
    rw [evaluate]; try dsimp only
    (repeat' split)
    all_goals first
      | exact Nat.le_refl _
      | (simp only [hfl, hset, hsets, hinst, hdec, hcall, hpe]; first | exact Nat.le_refl _ | omega)
      | (have h1 := hjump (by assumption); simp only [h1]; exact Nat.le_refl _)
      | (have h1 := hcut (by assumption); have h2 := hop (by assumption); simp only [hset, hinst, h2, h1]; exact Nat.le_refl _)
      | (have h1 := hcut (by assumption); simp only [hfl, hinst, h1]; exact Nat.le_refl _)
      | exact hce _ _ _ _ _ (by assumption) (by assumption)
      | (have h1 := hfix (by assumption); simp only [hcall, hpe, hdec] at h1 ⊢; omega)
      | (have h1 := hfix (by assumption); have h2 := hpop (by assumption); simp only [hcall, hpe, hdec, hset, hsets] at h1 h2 ⊢; omega)
      | (have h1 := hfix (by assumption); simp only [hcall, hpe, hdec] at h1
         have h0 := evaluateAux_clock_step (s := s) (by assumption)
         refine Nat.le_trans (ih1 _ _ ?_) ?_ <;> simp only [hset] <;> omega)
      | skip

theorem evaluateAux_fix_clock {γ ffi : Type} (p : prog) (s : state γ ffi) :
    fix_clock s (evaluate (p, s)) = evaluate (p, s) := evaluateAux_fix_clock_id (evaluateAux_clock p s)

theorem evaluateEqs {γ ffi : Type} :
    (∀ (s : state γ ffi), evaluate (Skip, s) = (none, s)) ∧
      (∀ (src : Nat) (s : state γ ffi) (dest : Nat),
          evaluate (Move dest src, s) =
            match get_var src (state.locals s) with
            | none => (some (Rerr (Rabort Rtype_error)), s)
            | some v => (none, set_var dest v s)) ∧
        (∀ (s : state γ ffi) (op : op) (names_opt : Option (spt _root_.Unit)) (dest : Nat) (args : List Nat),
            evaluate (Assign dest op args names_opt, s) =
              if op_requires_names op = IS_NONE names_opt then (some (Rerr (Rabort Rtype_error)), s)
              else
                match get_vars args (state.locals s) with
                | none => (some (Rerr (Rabort Rtype_error)), s)
                | some xs =>
                  match cut_state_opt names_opt s with
                  | none => (some (Rerr (Rabort Rtype_error)), s)
                  | some v =>
                    match do_app op xs v with
                    | .Rval v1 =>
                      (match v1 with
                      | (v3, v4) => (none, set_var dest v3 (install_sfs op v4)))
                    | .Rerr e => (some (Rerr e), flush_state True (install_sfs op v))) ∧
          (∀ (s : state γ ffi),
              evaluate (Tick, s) =
                if state.clock s = (0 : Nat) then (some (Rerr (Rabort Rtimeout_error)), flush_state True s)
                else (none, dec_clock s)) ∧
            (∀ (s : state γ ffi) (names : spt _root_.Unit) (k : Nat),
                evaluate (MakeSpace k names, s) =
                  match cut_env names (state.locals s) with
                  | none => (some (Rerr (Rabort Rtype_error)), s)
                  | some env => (none, add_space { s with locals := env } k)) ∧
              (∀ (s : state γ ffi) (n : Nat),
                  evaluate (Raise n, s) =
                    match get_var n (state.locals s) with
                    | none => (some (Rerr (Rabort Rtype_error)), s)
                    | some x =>
                      match jump_exc s with
                      | none => (some (Rerr (Rabort Rtype_error)), s)
                      | some v => (some (Rerr (Rraise x)), v)) ∧
                (∀ (s : state γ ffi) (ns : List Nat),
                    evaluate (Return ns, s) =
                      match get_vars ns (state.locals s) with
                      | none => (some (Rerr (Rabort Rtype_error)), s)
                      | some xs => (some (Rval xs), flush_state False s)) ∧
                  (∀ (s : state γ ffi) (c2 c1 : prog),
                      evaluate (dataLang.Seq c1 c2, s) =
                        let (res, s1) := evaluate (c1, s);
                        if res = none then evaluate (c2, s1) else (res, s1)) ∧
                    (∀ (s : state γ ffi) (n : Nat) (c2 c1 : prog),
                        evaluate (If n c1 c2, s) =
                          match get_var n (state.locals s) with
                          | none => (some (Rerr (Rabort Rtype_error)), s)
                          | some x =>
                            if isBool True x then evaluate (c1, s)
                            else if isBool False x then evaluate (c2, s) else (some (Rerr (Rabort Rtype_error)), s)) ∧
                      (∀ (src : Nat) (s : state γ ffi) (ret : Option (Nat × spt _root_.Unit)) (loc : Nat),
                          evaluate (Force ret loc src, s) =
                            match get_var src (state.locals s) with
                            | none => (some (Rerr (Rabort Rtype_error)), s)
                            | some thunk_v =>
                              match dest_thunk thunk_v (state.refs s) with
                              | .IsThunk v4 v =>
                                (match v4 with
                                | .Evaluated =>
                                  (match ret with
                                  | none => (some (Rval [v]), flush_state False s)
                                  | some v1 =>
                                    match v1 with
                                    | (dest, names) =>
                                      match cut_env names (state.locals s) with
                                      | none => (some (Rerr (Rabort Rtype_error)), s)
                                      | some env => (none, set_var dest v { s with locals := env }))
                                | .NotEvaluated =>
                                  match find_code (some loc) [thunk_v, v] (state.code s) (state.stack_frame_sizes s) with
                                  | none => (some (Rerr (Rabort Rtype_error)), s)
                                  | some v3 =>
                                    match v3 with
                                    | (args1, v6) =>
                                      match v6 with
                                      | (prog, ss) =>
                                        match ret with
                                        | none =>
                                          (if state.clock s = (0 : Nat) then
                                            (some (Rerr (Rabort Rtimeout_error)), { s with locals := LN, stack := [] })
                                          else
                                            match evaluate (prog, call_env args1 ss (dec_clock s)) with
                                            | (v', s') =>
                                              match v' with
                                              | none => (some (Rerr (Rabort Rtype_error)), s')
                                              | some res => (some res, s'))
                                        | some v1 =>
                                          match v1 with
                                          | (dest, names) =>
                                            match cut_env names (state.locals s) with
                                            | none => (some (Rerr (Rabort Rtype_error)), s)
                                            | some env =>
                                              let s1 := call_env args1 ss (push_env env False (dec_clock s));
                                              if state.clock s = (0 : Nat) then
                                                (some (Rerr (Rabort Rtimeout_error)),
                                                  { s1 with locals := LN, stack := [] })
                                              else
                                                match evaluate (prog, s1) with
                                                | (v2, s2) =>
                                                  match v2 with
                                                  | none => (some (Rerr (Rabort Rtype_error)), s2)
                                                  | some v5 =>
                                                    match v5 with
                                                    | .Rval xs =>
                                                      (if LENGTH xs = (1 : Nat) then
                                                        match pop_env s2 with
                                                        | none => (some (Rerr (Rabort Rtype_error)), s2)
                                                        | some s1 => (none, set_var dest (HD xs) s1)
                                                      else (some (Rerr (Rabort Rtype_error)), s2))
                                                    | .Rerr v9 => (some (Rerr v9), s2))
                              | _ => (some (Rerr (Rabort Rtype_error)), s)) ∧
                        ∀ (s : state γ ffi) (ret : Option (List Nat × spt _root_.Unit)) (handler : Option (Nat × prog))
                          (dest : Option Nat) (args : List Nat),
                          evaluate (Call ret dest args handler, s) =
                            match get_vars args (state.locals s) with
                            | none => (some (Rerr (Rabort Rtype_error)), s)
                            | some xs =>
                              match find_code dest xs (state.code s) (state.stack_frame_sizes s) with
                              | none => (some (Rerr (Rabort Rtype_error)), s)
                              | some v2 =>
                                match v2 with
                                | (args1, v5) =>
                                  match v5 with
                                  | (prog, ss) =>
                                    match ret with
                                    | none =>
                                      (if handler = none then
                                        if state.clock s = (0 : Nat) then
                                          (some (Rerr (Rabort Rtimeout_error)), flush_state True s)
                                        else
                                          match evaluate (prog, call_env args1 ss (dec_clock s)) with
                                          | (v, s') =>
                                            match v with
                                            | none => (some (Rerr (Rabort Rtype_error)), s')
                                            | some res => (some res, s')
                                      else (some (Rerr (Rabort Rtype_error)), s))
                                    | some v1 =>
                                      match v1 with
                                      | (ns, names) =>
                                        if ¬ALL_DISTINCT ns then (some (Rerr (Rabort Rtype_error)), s)
                                        else
                                          match cut_env names (state.locals s) with
                                          | none => (some (Rerr (Rabort Rtype_error)), s)
                                          | some env =>
                                            let s1 := call_env args1 ss (push_env env (IS_SOME handler) (dec_clock s));
                                            if state.clock s = (0 : Nat) then
                                              (some (Rerr (Rabort Rtimeout_error)), { s1 with locals := LN, stack := [] })
                                            else
                                              match evaluate (prog, s1) with
                                              | (v3, s2) =>
                                                match v3 with
                                                | none => (some (Rerr (Rabort Rtype_error)), s2)
                                                | some v6 =>
                                                  match v6 with
                                                  | .Rval xs' =>
                                                    (if LENGTH xs' = LENGTH ns then
                                                      match pop_env s2 with
                                                      | none => (some (Rerr (Rabort Rtype_error)), s2)
                                                      | some s1 => (none, set_vars ns xs' s1)
                                                    else (some (Rerr (Rabort Rtype_error)), s2))
                                                  | .Rerr v10 =>
                                                    match v10 with
                                                    | .Rraise x =>
                                                      (match handler with
                                                      | none => (some (Rerr (Rraise x)), s2)
                                                      | some v =>
                                                        match v with
                                                        | (n, h) => evaluate (h, set_var n x s2))
                                                    | .Rabort v14 => (some (Rerr (Rabort v14)), s2) := by
  refine ⟨fun s => ?_, fun src s dest => ?_, fun s op names_opt dest args => ?_, fun s => ?_, fun s names k => ?_, fun s n => ?_,
    fun s ns => ?_, fun s c2 c1 => ?_, fun s n c2 c1 => ?_, fun src s ret loc => ?_, fun s ret handler dest args => ?_⟩
  · rw [evaluate]
  · rw [evaluate]
  · rw [evaluate]
    congr 1
    cases get_vars args s.locals with
    | none => rfl
    | some xs =>
      dsimp only
      cases cut_state_opt names_opt s with
      | none => rfl
      | some v => dsimp only; rcases do_app op xs v with ⟨_, _⟩ | _ <;> rfl
  · rw [evaluate]
  · rw [evaluate]
  · rw [evaluate]
  · rw [evaluate]
  · rw [evaluate, evaluateAux_fix_clock]
  · rw [evaluate]
  · rw [evaluate]
    cases get_var src s.locals with
    | none => rfl
    | some t =>
      dsimp only
      cases dest_thunk t s.refs with
      | IsThunk m v =>
        cases m with
        | Evaluated =>
          rcases ret with _ | ⟨d, names⟩
          · rfl
          · dsimp only
        | NotEvaluated =>
          dsimp only
          rcases find_code (some loc) [t, v] s.code s.stack_frame_sizes with _ | ⟨a, p, ss⟩
          · rfl
          · rcases ret with _ | ⟨d, names⟩
            · dsimp only
              by_cases h : s.clock = 0
              · rw [if_pos h, if_pos h]
              · rw [if_neg h, if_neg h]
                rcases evaluate (p, call_env a ss (dec_clock s)) with ⟨_ | _, _⟩ <;> rfl
            · dsimp only
              cases cut_env names s.locals with
              | none => rfl
              | some env =>
                dsimp only
                by_cases h : s.clock = 0
                · rw [if_pos h, if_pos h]
                · rw [if_neg h, if_neg h, evaluateAux_fix_clock]
                  rcases evaluate (p, call_env a ss (push_env env False (dec_clock s))) with ⟨_ | ⟨_ | _⟩, _⟩ <;> rfl
      | _ => rfl
  · rw [evaluate]
    cases get_vars args s.locals with
    | none => rfl
    | some xs =>
      dsimp only
      rcases find_code dest xs s.code s.stack_frame_sizes with _ | ⟨a, p, ss⟩
      · rfl
      · rcases ret with _ | ⟨ns, names⟩
        · dsimp only
          by_cases hh : handler = none
          · rw [if_pos hh, if_pos hh]
            by_cases h : s.clock = 0
            · rw [if_pos h, if_pos h]
            · rw [if_neg h, if_neg h]
              rcases evaluate (p, call_env a ss (dec_clock s)) with ⟨_ | _, _⟩ <;> rfl
          · rw [if_neg hh, if_neg hh]
        · dsimp only
          by_cases hd : ¬ALL_DISTINCT ns
          · rw [if_pos hd, if_pos hd]
          · rw [if_neg hd, if_neg hd]
            cases cut_env names s.locals with
            | none => rfl
            | some env =>
              dsimp only
              by_cases h : s.clock = 0
              · rw [if_pos h, if_pos h]
              · rw [if_neg h, if_neg h, evaluateAux_fix_clock]
                rcases evaluate (p, call_env a ss (push_env env (IS_SOME handler) (dec_clock s))) with ⟨_ | ⟨_ | ⟨_ | _⟩⟩, _⟩ <;> try rfl
                rcases handler with _ | ⟨_, _⟩ <;> rfl


/- HOL4: ∀c s. evaluate_safe c s ⇔ (let (x,s1) = evaluate (c,s) in s1.safe_for_space) -/
def evaluate_safe {α β : Type} (c : prog) (s : state α β) : Prop :=
  let (_, s1) := evaluate (c, s);
  state.safe_for_space s1

/- HOL4: ∀c s. evaluate_peak c s = (let (x,s1) = evaluate (c,s) in s1.peak_heap_length) -/
def evaluate_peak {α β : Type} (c : prog) (s : state α β) : Nat :=
  let (_, s1) := evaluate (c, s);
  state.peak_heap_length s1

/- HOL4: ∀init_ffi code coracle cc pe aw lims ss start.
    semantics init_ffi code coracle cc pe aw lims ss start =
    (let
       p = Call NONE (SOME start) [] NONE;
       init = initial_state init_ffi code coracle cc pe aw T lims ss
     in
       if
         ∃k. case FST (evaluate (p,init k)) of
               NONE => T
             | SOME (Rval v4) => F
             | SOME (Rerr e) => e ≠ Rabort Rtimeout_error ∧ ∀f. e ≠ Rabort (Rffi_error f)
       then
         Fail
       else
         case
           some res. ∃k s r outcome.
             evaluate (p,init k) = (SOME r,s) ∧
             (case r of
                Rval v2 => outcome = Success
              | Rerr (Rraise v6) => F
              | Rerr (Rabort Rtype_error) => F
              | Rerr (Rabort Rtimeout_error) => F
              | Rerr (Rabort (Rffi_error e)) => outcome = FFI_outcome e) ∧ res = Terminate outcome s.ffi.io_events
         of
           NONE => Diverge (LUB (IMAGE (λk. fromList (SND (evaluate (p,init k))).ffi.io_events) 𝕌(:num)))
         | SOME res => res) -/
def semantics {α β : Type} [Nonempty α] [Nonempty β] (init_ffi : ffi_state α) (code : spt (Nat × prog × metadata)) (coracle : Nat → β × List (Nat × Nat × prog × metadata)) (cc : β → List (Nat × Nat × prog × metadata) → Option (mlstring × List (word (Fin 64)) × β)) (pe : Nat → Nat → Prop) (aw : arch_width) (lims : limits) (ss : spt Nat) (start : Nat) : behaviour :=
  let p := Call none (some start) [] none;
  let init := initial_state init_ffi code coracle cc pe aw True lims ss;
  if
      ∃ k,
        match Prod.fst (evaluate (p, init k)) with
        | none => True
        | some v1 =>
          match v1 with
          | .Rval _ => False
          | .Rerr e => ¬e = Rabort Rtimeout_error ∧ ∀ (f : final_event), ¬e = Rabort (Rffi_error f) then
    Fail
  else
    match
      option_some fun res =>
        ∃ k s r outcome,
          evaluate (p, init k) = (some r, s) ∧
            (match r with
              | .Rval _ => outcome = Success
              | .Rerr v3 =>
                match v3 with
                | .Rraise _ => False
                | .Rabort v7 =>
                  match v7 with
                  | .Rffi_error e => outcome = FFI_outcome e
                  | _ => False) ∧
              res = Terminate outcome (ffi_state.io_events (state.ffi s)) with
    | none =>
      Diverge
        (build_lprefix_lub
          (IMAGE (fun k => llist.fromList (ffi_state.io_events (state.ffi (Prod.snd (evaluate (p, init k)))))) UNIV))
    | some res => res

/- HOL4: ∀init_ffi pe code lims ss start.
    data_lang_safe_for_space init_ffi pe code lims ss start ⇔
    ∀ck.
      (let
         p = Call NONE (SOME start) [] NONE;
         init = initial_state init_ffi code ARB ARB pe (if lims.arch_64_bit then Arch64 else Arch32) T lims ss;
         (res,s) = evaluate (p,init ck)
       in
         s.safe_for_space) -/
def data_lang_safe_for_space {ffi : Type} [Nonempty ffi] (init_ffi : ffi_state ffi) (pe : Nat → Nat → Prop) (code : spt (Nat × prog × metadata)) (lims : limits) (ss : spt Nat) (start : Nat) : Prop :=
  ∀ (ck : Nat),
    let p := Call none (some start) [] none;
    let init :=
      (initial_state init_ffi code ARB ARB pe (if limits.arch_64_bit lims then Arch64 else Arch32) True lims ss :
        Nat → state _root_.Unit ffi);
    let (_, s) := evaluate (p, init ck);
    state.safe_for_space s

end dataSem

namespace dataSem
open HOL
open ast (NotEvaluated W64 W8 thunk_mode thunk_op word_size)
open backend_common (is_exn_tag metadata)
open bvlSem (MutBlock ValueArray ref)
open closLang (BlockOp FFI GlobOp Install IntOp Label MemOp ThunkOp WordOp block_op glob_op int_op mem_op op word_op)
open dataLang (Assign Call Force If MakeSpace Move Raise Return Skip Tick op_requires_names prog)
open ffi (FFI_final FFI_return ffi_result ffi_state final_event)
open mlstring (mlstring)
open semanticPrimitives (Cmp_type_error Cmp_val Rabort Rerr Rraise Rtimeout_error Rtype_error Rval abort cmp_result error_result result)
open sptree (delete insert lookup size)

/- HOL4: ∀y. (n,r,s) = check_res t y ⇒ size r ≤ size t -/
theorem check_res_IMP {α β γ : Type} (n : α) (r : spt β) (s : γ) (t : spt β) (y : α × spt β × γ) :
    (n, r, s) = check_res t y → size r ≤ size t := by
  obtain ⟨a, b, c⟩ := y
  simp only [check_res]
  split <;> intro h <;> cases h
  · assumption
  · exact Nat.le_refl _

/- HOL4: check_res refs (size_of lims vs refs seen) = size_of lims vs refs seen -/
theorem check_res_size_of (refs : spt (ref v)) (lims : limits) (vs : List v) (seen : spt _root_.Unit) :
    check_res refs (size_of lims vs refs seen) = size_of lims vs refs seen := by
  exact check_res_id (size_of_size lims vs refs seen)

/- HOL4: (∀seen refs lims. size_of lims [] refs seen = (0,refs,seen)) ∧
  (∀ys y x seen refs lims.
     size_of lims (x::y::ys) refs seen =
     (let
        (n1,refs1,seen1) = size_of lims (y::ys) refs seen;
        (n2,refs2,seen2) = size_of lims [x] refs1 seen1
      in
        (n1 + n2,refs2,seen2))) ∧ (∀v0 seen refs lims. size_of lims [Word64 v0] refs seen = (3,refs,seen)) ∧
  (∀seen refs lims i.
     size_of lims [Number i] refs seen =
     (if small_num lims.arch_64_bit i then 0 else bignum_size lims.arch_64_bit i,refs,seen)) ∧
  (∀v1 seen refs lims. size_of lims [CodePtr v1] refs seen = (0,refs,seen)) ∧
  (∀v2 seen refs r lims.
     size_of lims [RefPtr v2 r] refs seen =
     case lookup r refs of
       NONE => (0,refs,seen)
     | SOME (ValueArray vs) =>
       (let (n,refs',seen') = size_of lims vs (delete r refs) seen in (n + LENGTH vs + 1,refs',seen'))
     | SOME (ByteArray v3 bs) => (LENGTH bs DIV (arch_size lims DIV 8) + 2,delete r refs,seen)
     | SOME (Thunk v5 v) => (let (n,refs',seen') = size_of lims [v] (delete r refs) seen in (n + 2,refs',seen'))
     | SOME (MutBlock tg fin ls c rs) =>
       (let
          (n,refs',seen') = size_of lims (ls ++ [c] ++ rs) (delete r refs) seen
        in
          (n + LENGTH ls + LENGTH rs + 2,refs',seen'))) ∧
  (∀ts tag seen refs lims. size_of lims [Block ts tag []] refs seen = (if is_exn_tag tag then 1 else 0,refs,seen)) ∧
  ∀v24 v23 ts tag seen refs lims.
    size_of lims [Block ts tag (v23::v24)] refs seen =
    if IS_SOME (lookup ts seen) then (0,refs,seen)
    else
      (let
         (n,refs',seen') = size_of lims (v23::v24) refs (insert ts () seen)
       in
         (n + LENGTH (v23::v24) + 1,refs',seen')) -/
theorem size_of_def :
    (∀ (seen : spt _root_.Unit) (refs : spt (ref v)) (lims : limits), size_of lims [] refs seen = (0, refs, seen)) ∧
      (∀ (ys : List v) (y x : v) (seen : spt _root_.Unit) (refs : spt (ref v)) (lims : limits),
          size_of lims (x :: y :: ys) refs seen =
            let (n1, (refs1, seen1)) := size_of lims (y :: ys) refs seen;
            let (n2, (refs2, seen2)) := size_of lims [x] refs1 seen1;
            (n1 + n2, refs2, seen2)) ∧
        (∀ (v0 : word (Fin 64)) (seen : spt _root_.Unit) (refs : spt (ref v)) (lims : limits),
            size_of lims [v.Word64 v0] refs seen = (3, refs, seen)) ∧
          (∀ (seen : spt _root_.Unit) (refs : spt (ref v)) (lims : limits) (i : Int),
              size_of lims [v.Number i] refs seen =
                (if small_num (limits.arch_64_bit lims) i then 0 else bignum_size (limits.arch_64_bit lims) i, refs,
                  seen)) ∧
            (∀ (v1 : Nat) (seen : spt _root_.Unit) (refs : spt (ref v)) (lims : limits),
                size_of lims [v.CodePtr v1] refs seen = (0, refs, seen)) ∧
              (∀ (v2 : Prop) (seen : spt _root_.Unit) (refs : spt (ref v)) (r : Nat) (lims : limits),
                  size_of lims [v.RefPtr v2 r] refs seen =
                    match lookup r refs with
                    | none => (0, refs, seen)
                    | some v1 =>
                      match v1 with
                      | .ValueArray vs =>
                        let (n, (refs', seen')) := size_of lims vs (delete r refs) seen;
                        (n + LENGTH vs + 1, refs', seen')
                      | .ByteArray _ bs => (LENGTH bs / (arch_size lims / 8) + 2, delete r refs, seen)
                      | .Thunk _ v =>
                        let (n, (refs', seen')) := size_of lims [v] (delete r refs) seen;
                        (n + 2, refs', seen')
                      | .MutBlock _ _ ls c rs =>
                        let (n, (refs', seen')) := size_of lims (APPEND (APPEND ls [c]) rs) (delete r refs) seen;
                        (n + LENGTH ls + LENGTH rs + 2, refs', seen')) ∧
                (∀ (ts tag : Nat) (seen : spt _root_.Unit) (refs : spt (ref v)) (lims : limits),
                    size_of lims [v.Block ts tag []] refs seen = (if is_exn_tag tag then 1 else 0, refs, seen)) ∧
                  ∀ (v24 : List v) (v23 : v) (ts tag : Nat) (seen : spt _root_.Unit) (refs : spt (ref v)) (lims : limits),
                    size_of lims [v.Block ts tag (v23 :: v24)] refs seen =
                      if IS_SOME (lookup ts seen) then (0, refs, seen)
                      else
                        let (n, (refs', seen')) := size_of lims (v23 :: v24) refs (sptree.insert ts () seen);
                        (n + LENGTH (v23 :: v24) + 1, refs', seen') := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rw [size_of]
  · rw [check_res_size_of]
  · split <;> rename_i h <;> rw [h]

/- HOL4: ∀P. (∀lims refs seen. P lims [] refs seen) ∧
      (∀lims x y ys refs seen.
         (∀n1 refs1 seen1. (n1,refs1,seen1) = size_of lims (y::ys) refs seen ⇒ P lims [x] refs1 seen1) ∧
         P lims (y::ys) refs seen ⇒
         P lims (x::y::ys) refs seen) ∧ (∀lims v0 refs seen. P lims [Word64 v0] refs seen) ∧
      (∀lims i refs seen. P lims [Number i] refs seen) ∧ (∀lims v1 refs seen. P lims [CodePtr v1] refs seen) ∧
      (∀lims v2 r refs seen.
         (∀v1 vs. lookup r refs = SOME v1 ∧ v1 = ValueArray vs ⇒ P lims vs (delete r refs) seen) ∧
         (∀v1 tg fin ls c rs.
            lookup r refs = SOME v1 ∧ v1 = MutBlock tg fin ls c rs ⇒ P lims (ls ++ [c] ++ rs) (delete r refs) seen) ∧
         (∀v1 v5 v. lookup r refs = SOME v1 ∧ v1 = Thunk v5 v ⇒ P lims [v] (delete r refs) seen) ⇒
         P lims [RefPtr v2 r] refs seen) ∧ (∀lims ts tag refs seen. P lims [Block ts tag []] refs seen) ∧
      (∀lims ts tag v23 v24 refs seen.
         (¬IS_SOME (lookup ts seen) ⇒ P lims (v23::v24) refs (insert ts () seen)) ⇒
         P lims [Block ts tag (v23::v24)] refs seen) ⇒
      ∀v v1 v2 v3. P v v1 v2 v3 -/
theorem size_of_ind (P : limits → List v → spt (ref v) → spt _root_.Unit → Prop) :
    ((∀ (lims : limits) (refs : spt (ref v)) (seen : spt _root_.Unit), P lims [] refs seen) ∧
        (∀ (lims : limits) (x y : v) (ys : List v) (refs : spt (ref v)) (seen : spt _root_.Unit),
            (∀ (n1 : Nat) (refs1 : spt (ref v)) (seen1 : spt _root_.Unit),
                  (n1, refs1, seen1) = size_of lims (y :: ys) refs seen → P lims [x] refs1 seen1) ∧
                P lims (y :: ys) refs seen →
              P lims (x :: y :: ys) refs seen) ∧
          (∀ (lims : limits) (v0 : word (Fin 64)) (refs : spt (ref v)) (seen : spt _root_.Unit),
              P lims [v.Word64 v0] refs seen) ∧
            (∀ (lims : limits) (i : Int) (refs : spt (ref v)) (seen : spt _root_.Unit), P lims [v.Number i] refs seen) ∧
              (∀ (lims : limits) (v1 : Nat) (refs : spt (ref v)) (seen : spt _root_.Unit),
                  P lims [v.CodePtr v1] refs seen) ∧
                (∀ (lims : limits) (v2 : Prop) (r : Nat) (refs : spt (ref v)) (seen : spt _root_.Unit),
                    ((∀ (v1 : ref v) (vs : List v),
                          lookup r refs = some v1 ∧ v1 = ValueArray vs → P lims vs (delete r refs) seen) ∧
                        (∀ (v1 : ref v) (tg : Nat) (fin : Prop) (ls : List v) (c : v) (rs : List v),
                            lookup r refs = some v1 ∧ v1 = MutBlock tg fin ls c rs →
                              P lims (APPEND (APPEND ls [c]) rs) (delete r refs) seen) ∧
                          ∀ (v1 : ref v) (v5 : thunk_mode) (v : v),
                            lookup r refs = some v1 ∧ v1 = bvlSem.Thunk v5 v → P lims [v] (delete r refs) seen) →
                      P lims [v.RefPtr v2 r] refs seen) ∧
                  (∀ (lims : limits) (ts tag : Nat) (refs : spt (ref v)) (seen : spt _root_.Unit),
                      P lims [v.Block ts tag []] refs seen) ∧
                    ∀ (lims : limits) (ts tag : Nat) (v23 : v) (v24 : List v) (refs : spt (ref v))
                      (seen : spt _root_.Unit),
                      (¬IS_SOME (lookup ts seen) → P lims (v23 :: v24) refs (sptree.insert ts () seen)) →
                        P lims [v.Block ts tag (v23 :: v24)] refs seen) →
      ∀ (v : limits) (v1 : List dataSem.v) (v2 : spt (ref dataSem.v)) (v3 : spt _root_.Unit), P v v1 v2 v3 := by
  rintro ⟨nil, cons, word64, num, code, ptr, empty, block⟩ lims vs refs seen
  generalize hr : size refs = n
  induction n using Nat.strongRecOn generalizing vs refs seen with
  | ind n outer =>
    generalize hv : sizeOf vs = m
    induction m using Nat.strongRecOn generalizing vs refs seen with
    | ind m inner =>
      subst m
      match vs with
      | [] => exact nil _ _ _
      | x :: y :: ys =>
        apply cons
        constructor
        · intro k r t h
          have hs := size_of_size lims (y :: ys) refs seen
          rw [← h, hr] at hs
          rcases Nat.lt_or_eq_of_le hs with lt | eq
          · exact outer _ lt _ _ _ rfl
          · exact inner (sizeOf [x]) (by cases ys <;> simp <;> omega) _ _ _ eq rfl
        · exact inner (sizeOf (y :: ys)) (by simp <;> omega) _ _ _ hr rfl
      | [.Word64 w] => exact word64 _ _ _ _
      | [.Number i] => exact num _ _ _ _
      | [.CodePtr k] => exact code _ _ _ _
      | [.RefPtr b k] =>
        apply ptr
        have go : ∀ a, lookup k refs = some a → ∀ xs, P lims xs (delete k refs) seen :=
          fun a h xs => outer _ (hr ▸ (word_depth.Aux.size_delete_bounds refs k).2 a h) xs _ _ rfl
        refine ⟨?_, ?_, ?_⟩
        · rintro a _ ⟨h, _⟩; exact go a h _
        · rintro a _ _ _ _ _ ⟨h, _⟩; exact go a h _
        · rintro a _ _ ⟨h, _⟩; exact go a h _
      | [.Block ts tag []] => exact empty _ _ _ _ _
      | [.Block ts tag (a :: ys)] =>
        apply block
        intro _
        exact inner (sizeOf (a :: ys)) (by simp <;> omega) _ _ _ hr rfl

/- HOL4: fix_clock s x = (res,s1) ⇒ s1.clock ≤ s.clock -/
theorem fix_clock_IMP {ε δ γ β α : Type} (s : state δ ε) (x : α × state β γ) (res : α) (s1 : state β γ) :
    fix_clock s x = (res, s1) → state.clock s1 ≤ state.clock s := by
  exact evaluateAux_fix_clock_le

/- HOL4: r.clock ≤ (dec_clock s).clock ⇒ r.clock ≤ s.clock -/
theorem LESS_EQ_dec_clock {δ γ β α : Type} (r : state α β) (s : state γ δ) :
    state.clock r ≤ state.clock (dec_clock s) → state.clock r ≤ state.clock s := by
  exact fun h => Nat.le_trans h (Nat.sub_le s.clock 1)

/- HOL4: pop_env s = SOME s1 ⇒ s1.clock = s.clock -/
theorem pop_env_clock {β α : Type} (s : state α β) (s1 : state α β) :
    pop_env s = some s1 → state.clock s1 = state.clock s := by
  unfold pop_env
  split
  · simp
  · split <;> intro h <;> cases h <;> rfl

/- HOL4: (push_env env b s).clock = s.clock -/
theorem push_env_clock {β α : Type} (env : spt v) (b : Prop) (s : state α β) :
    state.clock (push_env env b s) = state.clock s := by
  exact evaluateAux_push_env_clock env b s

/- HOL4: (pair_CASE p f = v ⇔ ∃x y. p = (x,y) ∧ f x y = v) ∧
  ((if x then t1 else t2) = v ⇔ (x ⇔ T) ∧ t1 = v ∨ (x ⇔ F) ∧ t2 = v) ∧
  (list_CASE x v f = v' ⇔ x = [] ∧ v = v' ∨ ∃a l. x = a::l ∧ f a l = v') ∧
  (option_CASE x v f = v' ⇔ x = NONE ∧ v = v' ∨ ∃a. x = SOME a ∧ f a = v') ∧
  (op_CASE x f f0 f1 f2 f3 f4 f5 v f6 = v' ⇔
   (∃n. x = Label n ∧ f n = v') ∨ (∃m. x = FFI m ∧ f0 m = v') ∨ (∃i. x = IntOp i ∧ f1 i = v') ∨
   (∃w. x = WordOp w ∧ f2 w = v') ∨ (∃b. x = BlockOp b ∧ f3 b = v') ∨ (∃g. x = GlobOp g ∧ f4 g = v') ∨
   (∃m. x = MemOp m ∧ f5 m = v') ∨ x = Install ∧ v = v' ∨ ∃t. x = ThunkOp t ∧ f6 t = v') ∧
  (v_CASE x f f0 f1 f2 f3 = v ⇔
   (∃i. x = Number i ∧ f i = v) ∨ (∃c. x = Word64 c ∧ f0 c = v) ∨ (∃n0 n l. x = Block n0 n l ∧ f1 n0 n l = v) ∨
   (∃n. x = CodePtr n ∧ f2 n = v) ∨ ∃b n. x = RefPtr b n ∧ f3 b n = v) ∧
  (ref_CASE x f f0 f1 f2 = v ⇔
   (∃l. x = ValueArray l ∧ f l = v) ∨ (∃b l. x = ByteArray b l ∧ f0 b l = v) ∨ (∃t a. x = Thunk t a ∧ f1 t a = v) ∨
   ∃n b l a l0. x = MutBlock n b l a l0 ∧ f2 n b l a l0 = v) ∧
  ((case x of W8 => v0 | W64 => v1) = v ⇔ x = W8 ∧ v0 = v ∨ x = W64 ∧ v1 = v) ∧
  (cmp_result_CASE x f v = v' ⇔ (∃i. x = Cmp_val i ∧ f i = v') ∨ x = Cmp_type_error ∧ v = v') ∧
  (ffi_result_CASE x f f0 = v ⇔ (∃f' l. x = FFI_return f' l ∧ f f' l = v) ∨ ∃f'. x = FFI_final f' ∧ f0 f' = v) -/
theorem case_eq_thms {α β γ ffi : Type} (p : β × γ) (f : β → γ → α) (v : α) (x : Prop) (t1 : α) (t2 : α) :
    ∀ (x_1 : List α) (v_1 : β) (f_1 : α → List α → β) (v' : β) (x_2 : Option α) (f_2 : α → β) (x_3 : op) (f_3 : Nat → α)
      (f0 : mlstring → α) (f1 : int_op → α) (f2 : word_op → α) (f3 : block_op → α) (f4 : glob_op → α) (f5 : mem_op → α)
      (f6 : thunk_op → α) (v'_1 : α) (x_4 : dataSem.v) (f_4 : Int → α) (f0_1 : word (Fin 64) → α)
      (f1_1 : Nat → Nat → List dataSem.v → α) (f2_1 : Nat → α) (f3_1 : Prop → Nat → α) (x_5 : ref α) (f_5 : List α → β)
      (f0_2 : Prop → List (word (Fin 8)) → β) (f1_2 : thunk_mode → α → β) (f2_2 : Nat → Prop → List α → α → List α → β)
      (x_6 : word_size) (v0 v1 : α) (x_7 : cmp_result) (x_8 : ffi_result ffi)
      (f_6 : ffi_state ffi → List (word (Fin 8)) → α) (f0_3 : final_event → α),
      (((match p with
            | (x, x_9) => f x x_9) =
            v) =
          ∃ x y, p = (x, y) ∧ f x y = v) ∧
        ((if x then t1 else t2) = v) = (x = True ∧ t1 = v ∨ x = False ∧ t2 = v) ∧
          ((match x_1 with
                | [] => v_1
                | x :: x_9 => f_1 x x_9) =
                v') =
              (x_1 = [] ∧ v_1 = v' ∨ ∃ a l, x_1 = a :: l ∧ f_1 a l = v') ∧
            ((match x_2 with
                  | none => v_1
                  | some x => f_2 x) =
                  v') =
                (x_2 = none ∧ v_1 = v' ∨ ∃ a, x_2 = some a ∧ f_2 a = v') ∧
              ((match x_3 with
                    | .Label x => f_3 x
                    | .FFI x => f0 x
                    | .IntOp x => f1 x
                    | .WordOp x => f2 x
                    | .BlockOp x => f3 x
                    | .GlobOp x => f4 x
                    | .MemOp x => f5 x
                    | .Install => v
                    | .ThunkOp x => f6 x) =
                    v'_1) =
                  ((∃ n, x_3 = Label n ∧ f_3 n = v'_1) ∨
                    (∃ m, x_3 = FFI m ∧ f0 m = v'_1) ∨
                      (∃ i, x_3 = IntOp i ∧ f1 i = v'_1) ∨
                        (∃ w, x_3 = WordOp w ∧ f2 w = v'_1) ∨
                          (∃ b, x_3 = BlockOp b ∧ f3 b = v'_1) ∨
                            (∃ g, x_3 = GlobOp g ∧ f4 g = v'_1) ∨
                              (∃ m, x_3 = MemOp m ∧ f5 m = v'_1) ∨
                                x_3 = Install ∧ v = v'_1 ∨ ∃ t, x_3 = ThunkOp t ∧ f6 t = v'_1) ∧
                ((match x_4 with
                      | .Number x => f_4 x
                      | .Word64 x => f0_1 x
                      | .Block x x_9 x_10 => f1_1 x x_9 x_10
                      | .CodePtr x => f2_1 x
                      | .RefPtr x x_9 => f3_1 x x_9) =
                      v) =
                    ((∃ i, x_4 = dataSem.v.Number i ∧ f_4 i = v) ∨
                      (∃ c, x_4 = dataSem.v.Word64 c ∧ f0_1 c = v) ∨
                        (∃ n0 n l, x_4 = dataSem.v.Block n0 n l ∧ f1_1 n0 n l = v) ∨
                          (∃ n, x_4 = dataSem.v.CodePtr n ∧ f2_1 n = v) ∨
                            ∃ b n, x_4 = dataSem.v.RefPtr b n ∧ f3_1 b n = v) ∧
                  ((match x_5 with
                        | .ValueArray x => f_5 x
                        | .ByteArray x x_9 => f0_2 x x_9
                        | .Thunk x x_9 => f1_2 x x_9
                        | .MutBlock x x_9 x_10 x_11 x_12 => f2_2 x x_9 x_10 x_11 x_12) =
                        v_1) =
                      ((∃ l, x_5 = ValueArray l ∧ f_5 l = v_1) ∨
                        (∃ b l, x_5 = bvlSem.ByteArray b l ∧ f0_2 b l = v_1) ∨
                          (∃ t a, x_5 = bvlSem.Thunk t a ∧ f1_2 t a = v_1) ∨
                            ∃ n b l a l0, x_5 = MutBlock n b l a l0 ∧ f2_2 n b l a l0 = v_1) ∧
                    ((match x_6 with
                          | .W8 => v0
                          | .W64 => v1) =
                          v) =
                        (x_6 = W8 ∧ v0 = v ∨ x_6 = W64 ∧ v1 = v) ∧
                      ((match x_7 with
                            | .Cmp_val x => f_4 x
                            | .Cmp_type_error => v) =
                            v'_1) =
                          ((∃ i, x_7 = Cmp_val i ∧ f_4 i = v'_1) ∨ x_7 = Cmp_type_error ∧ v = v'_1) ∧
                        ((match x_8 with
                            | .FFI_return x x_9 => f_6 x x_9
                            | .FFI_final x => f0_3 x) =
                            v) =
                          ((∃ f' l, x_8 = FFI_return f' l ∧ f_6 f' l = v) ∨ ∃ f', x_8 = FFI_final f' ∧ f0_3 f' = v) := by
  intro xs a g b opt k o l m i w bl gl me th c val n wd bk rp co rf va ba tu mb sz u u' cmp fr ret fin
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases p <;> simp [and_assoc, -eq_iff_iff]
  · by_cases h : x <;> simp [h]
  · cases xs <;> simp [and_assoc, -eq_iff_iff]
  · cases opt <;> simp
  · cases o <;> simp
  · cases val <;> simp [and_assoc, -eq_iff_iff]
  · cases rf <;> simp [and_assoc, -eq_iff_iff]
  · cases sz <;> simp
  · cases cmp <;> simp
  · cases fr <;> simp [and_assoc, -eq_iff_iff]

/- HOL4: (do_stack op args s1).clock = s1.clock -/
theorem do_stack_clock {α β : Type} (op : closLang.op) (args : List v) (s1 : state α β) :
    state.clock (do_stack op args s1) = state.clock s1 := by
  rfl

/- HOL4: do_app op args s1 = Rval (res,s2) ⇒ s2.clock ≤ s1.clock -/
theorem do_app_clock {α β : Type} (op : closLang.op) (args : List v) (s1 : state α β) (res : v) (s2 : state α β) :
    do_app op args s1 = Rval (res, s2) → state.clock s2 ≤ state.clock s1 := by
  intro h
  exact Nat.le_of_eq (evaluateAux_do_app_clock op args s1 (res, s2) h)

/- HOL4: (set_vars ns vs s).clock = s.clock -/
theorem set_vars_clock {β α : Type} (ns : List Nat) (vs : List v) (s : state α β) :
    state.clock (set_vars ns vs s) = state.clock s := by
  rfl

/- HOL4: ∀xs s1 vs s2. evaluate (xs,s1) = (vs,s2) ⇒ s2.clock ≤ s1.clock -/
theorem evaluate_clock {α β : Type} (xs : prog) (s1 : state α β) (vs : Option (result (List v) v)) (s2 : state α β) :
    evaluate (xs, s1) = (vs, s2) → state.clock s2 ≤ state.clock s1 := by
  intro h
  have hc := evaluateAux_clock xs s1
  rw [h] at hc
  exact hc

/- HOL4: fix_clock s (evaluate (xs,s)) = evaluate (xs,s) -/
theorem fix_clock_evaluate {α β : Type} (s : state α β) (xs : prog) :
    fix_clock s (evaluate (xs, s)) = evaluate (xs, s) := by
  exact evaluateAux_fix_clock xs s

/- HOL4: (∀s. evaluate (Skip,s) = (NONE,s)) ∧
  (∀src s dest.
     evaluate (Move dest src,s) =
     case get_var src s.locals of NONE => (SOME (Rerr (Rabort Rtype_error)),s) | SOME v => (NONE,set_var dest v s)) ∧
  (∀s op names_opt dest args.
     evaluate (Assign dest op args names_opt,s) =
     if op_requires_names op ⇔ IS_NONE names_opt then (SOME (Rerr (Rabort Rtype_error)),s)
     else
       case get_vars args s.locals of
         NONE => (SOME (Rerr (Rabort Rtype_error)),s)
       | SOME xs =>
         case cut_state_opt names_opt s of
           NONE => (SOME (Rerr (Rabort Rtype_error)),s)
         | SOME v =>
           case do_app op xs v of
             Rval (v3,v4) => (NONE,set_var dest v3 (install_sfs op v4))
           | Rerr e => (SOME (Rerr e),flush_state T (install_sfs op v))) ∧
  (∀s. evaluate (Tick,s) =
       if s.clock = 0 then (SOME (Rerr (Rabort Rtimeout_error)),flush_state T s) else (NONE,dec_clock s)) ∧
  (∀s names k.
     evaluate (MakeSpace k names,s) =
     case cut_env names s.locals of
       NONE => (SOME (Rerr (Rabort Rtype_error)),s)
     | SOME env => (NONE,add_space (s with locals := env) k)) ∧
  (∀s n.
     evaluate (Raise n,s) =
     case get_var n s.locals of
       NONE => (SOME (Rerr (Rabort Rtype_error)),s)
     | SOME x => case jump_exc s of NONE => (SOME (Rerr (Rabort Rtype_error)),s) | SOME v => (SOME (Rerr (Rraise x)),v)) ∧
  (∀s ns.
     evaluate (Return ns,s) =
     case get_vars ns s.locals of
       NONE => (SOME (Rerr (Rabort Rtype_error)),s)
     | SOME xs => (SOME (Rval xs),flush_state F s)) ∧
  (∀s c2 c1.
     evaluate (Seq c1 c2,s) = (let (res,s1) = evaluate (c1,s) in if res = NONE then evaluate (c2,s1) else (res,s1))) ∧
  (∀s n c2 c1.
     evaluate (If n c1 c2,s) =
     case get_var n s.locals of
       NONE => (SOME (Rerr (Rabort Rtype_error)),s)
     | SOME x =>
       if isBool T x then evaluate (c1,s)
       else if isBool F x then evaluate (c2,s)
       else (SOME (Rerr (Rabort Rtype_error)),s)) ∧
  (∀src s ret loc.
     evaluate (Force ret loc src,s) =
     case get_var src s.locals of
       NONE => (SOME (Rerr (Rabort Rtype_error)),s)
     | SOME thunk_v =>
       case dest_thunk thunk_v s.refs of
         BadRef => (SOME (Rerr (Rabort Rtype_error)),s)
       | NotThunk => (SOME (Rerr (Rabort Rtype_error)),s)
       | IsThunk Evaluated v =>
         (case ret of
            NONE => (SOME (Rval [v]),flush_state F s)
          | SOME (dest,names) =>
            case cut_env names s.locals of
              NONE => (SOME (Rerr (Rabort Rtype_error)),s)
            | SOME env => (NONE,set_var dest v (s with locals := env)))
       | IsThunk NotEvaluated v =>
         case find_code (SOME loc) [thunk_v; v] s.code s.stack_frame_sizes of
           NONE => (SOME (Rerr (Rabort Rtype_error)),s)
         | SOME (args1,prog,ss) =>
           case ret of
             NONE =>
               if s.clock = 0 then (SOME (Rerr (Rabort Rtimeout_error)),s with <|stack := []; locals := LN|>)
               else
                 (case evaluate (prog,call_env args1 ss (dec_clock s)) of
                    (NONE,s') => (SOME (Rerr (Rabort Rtype_error)),s')
                  | (SOME res,s') => (SOME res,s'))
           | SOME (dest,names) =>
             case cut_env names s.locals of
               NONE => (SOME (Rerr (Rabort Rtype_error)),s)
             | SOME env =>
               (let
                  s1 = call_env args1 ss (push_env env F (dec_clock s))
                in
                  if s.clock = 0 then (SOME (Rerr (Rabort Rtimeout_error)),s1 with <|stack := []; locals := LN|>)
                  else
                    case evaluate (prog,s1) of
                      (NONE,s2) => (SOME (Rerr (Rabort Rtype_error)),s2)
                    | (SOME (Rval xs),s2) =>
                      if LENGTH xs = 1 then
                        case pop_env s2 of
                          NONE => (SOME (Rerr (Rabort Rtype_error)),s2)
                        | SOME s1 => (NONE,set_var dest (HD xs) s1)
                      else (SOME (Rerr (Rabort Rtype_error)),s2)
                    | (SOME (Rerr v9),s2) => (SOME (Rerr v9),s2))) ∧
  ∀s ret handler dest args.
    evaluate (Call ret dest args handler,s) =
    case get_vars args s.locals of
      NONE => (SOME (Rerr (Rabort Rtype_error)),s)
    | SOME xs =>
      case find_code dest xs s.code s.stack_frame_sizes of
        NONE => (SOME (Rerr (Rabort Rtype_error)),s)
      | SOME (args1,prog,ss) =>
        case ret of
          NONE =>
            if handler = NONE then
              if s.clock = 0 then (SOME (Rerr (Rabort Rtimeout_error)),flush_state T s)
              else
                case evaluate (prog,call_env args1 ss (dec_clock s)) of
                  (NONE,s') => (SOME (Rerr (Rabort Rtype_error)),s')
                | (SOME res,s') => (SOME res,s')
            else (SOME (Rerr (Rabort Rtype_error)),s)
        | SOME (ns,names) =>
          if ¬ALL_DISTINCT ns then (SOME (Rerr (Rabort Rtype_error)),s)
          else
            case cut_env names s.locals of
              NONE => (SOME (Rerr (Rabort Rtype_error)),s)
            | SOME env =>
              (let
                 s1 = call_env args1 ss (push_env env (IS_SOME handler) (dec_clock s))
               in
                 if s.clock = 0 then (SOME (Rerr (Rabort Rtimeout_error)),s1 with <|stack := []; locals := LN|>)
                 else
                   case evaluate (prog,s1) of
                     (NONE,s2) => (SOME (Rerr (Rabort Rtype_error)),s2)
                   | (SOME (Rval xs'),s2) =>
                     if LENGTH xs' = LENGTH ns then
                       case pop_env s2 of
                         NONE => (SOME (Rerr (Rabort Rtype_error)),s2)
                       | SOME s1 => (NONE,set_vars ns xs' s1)
                     else (SOME (Rerr (Rabort Rtype_error)),s2)
                   | (SOME (Rerr (Rraise x)),s2) =>
                     (case handler of NONE => (SOME (Rerr (Rraise x)),s2) | SOME (n,h) => evaluate (h,set_var n x s2))
                   | (SOME (Rerr (Rabort v14)),s2) => (SOME (Rerr (Rabort v14)),s2)) -/
theorem evaluate_def {γ ffi : Type} :
    (∀ (s : state γ ffi), evaluate (Skip, s) = (none, s)) ∧
      (∀ (src : Nat) (s : state γ ffi) (dest : Nat),
          evaluate (Move dest src, s) =
            match get_var src (state.locals s) with
            | none => (some (Rerr (Rabort Rtype_error)), s)
            | some v => (none, set_var dest v s)) ∧
        (∀ (s : state γ ffi) (op : op) (names_opt : Option (spt _root_.Unit)) (dest : Nat) (args : List Nat),
            evaluate (Assign dest op args names_opt, s) =
              if op_requires_names op = IS_NONE names_opt then (some (Rerr (Rabort Rtype_error)), s)
              else
                match get_vars args (state.locals s) with
                | none => (some (Rerr (Rabort Rtype_error)), s)
                | some xs =>
                  match cut_state_opt names_opt s with
                  | none => (some (Rerr (Rabort Rtype_error)), s)
                  | some v =>
                    match do_app op xs v with
                    | .Rval v1 =>
                      (match v1 with
                      | (v3, v4) => (none, set_var dest v3 (install_sfs op v4)))
                    | .Rerr e => (some (Rerr e), flush_state True (install_sfs op v))) ∧
          (∀ (s : state γ ffi),
              evaluate (Tick, s) =
                if state.clock s = 0 then (some (Rerr (Rabort Rtimeout_error)), flush_state True s)
                else (none, dec_clock s)) ∧
            (∀ (s : state γ ffi) (names : spt _root_.Unit) (k : Nat),
                evaluate (MakeSpace k names, s) =
                  match cut_env names (state.locals s) with
                  | none => (some (Rerr (Rabort Rtype_error)), s)
                  | some env => (none, add_space { s with locals := env } k)) ∧
              (∀ (s : state γ ffi) (n : Nat),
                  evaluate (Raise n, s) =
                    match get_var n (state.locals s) with
                    | none => (some (Rerr (Rabort Rtype_error)), s)
                    | some x =>
                      match jump_exc s with
                      | none => (some (Rerr (Rabort Rtype_error)), s)
                      | some v => (some (Rerr (Rraise x)), v)) ∧
                (∀ (s : state γ ffi) (ns : List Nat),
                    evaluate (Return ns, s) =
                      match get_vars ns (state.locals s) with
                      | none => (some (Rerr (Rabort Rtype_error)), s)
                      | some xs => (some (Rval xs), flush_state False s)) ∧
                  (∀ (s : state γ ffi) (c2 c1 : prog),
                      evaluate (dataLang.Seq c1 c2, s) =
                        let (res, s1) := evaluate (c1, s);
                        if res = none then evaluate (c2, s1) else (res, s1)) ∧
                    (∀ (s : state γ ffi) (n : Nat) (c2 c1 : prog),
                        evaluate (If n c1 c2, s) =
                          match get_var n (state.locals s) with
                          | none => (some (Rerr (Rabort Rtype_error)), s)
                          | some x =>
                            if isBool True x then evaluate (c1, s)
                            else if isBool False x then evaluate (c2, s) else (some (Rerr (Rabort Rtype_error)), s)) ∧
                      (∀ (src : Nat) (s : state γ ffi) (ret : Option (Nat × spt _root_.Unit)) (loc : Nat),
                          evaluate (Force ret loc src, s) =
                            match get_var src (state.locals s) with
                            | none => (some (Rerr (Rabort Rtype_error)), s)
                            | some thunk_v =>
                              match dest_thunk thunk_v (state.refs s) with
                              | .IsThunk v4 v =>
                                (match v4 with
                                | .Evaluated =>
                                  (match ret with
                                  | none => (some (Rval [v]), flush_state False s)
                                  | some v1 =>
                                    match v1 with
                                    | (dest, names) =>
                                      match cut_env names (state.locals s) with
                                      | none => (some (Rerr (Rabort Rtype_error)), s)
                                      | some env => (none, set_var dest v { s with locals := env }))
                                | .NotEvaluated =>
                                  match find_code (some loc) [thunk_v, v] (state.code s) (state.stack_frame_sizes s) with
                                  | none => (some (Rerr (Rabort Rtype_error)), s)
                                  | some v3 =>
                                    match v3 with
                                    | (args1, v6) =>
                                      match v6 with
                                      | (prog, ss) =>
                                        match ret with
                                        | none =>
                                          (if state.clock s = 0 then
                                            (some (Rerr (Rabort Rtimeout_error)), { s with locals := LN, stack := [] })
                                          else
                                            match evaluate (prog, call_env args1 ss (dec_clock s)) with
                                            | (v', s') =>
                                              match v' with
                                              | none => (some (Rerr (Rabort Rtype_error)), s')
                                              | some res => (some res, s'))
                                        | some v1 =>
                                          match v1 with
                                          | (dest, names) =>
                                            match cut_env names (state.locals s) with
                                            | none => (some (Rerr (Rabort Rtype_error)), s)
                                            | some env =>
                                              let s1 := call_env args1 ss (push_env env False (dec_clock s));
                                              if state.clock s = 0 then
                                                (some (Rerr (Rabort Rtimeout_error)),
                                                  { s1 with locals := LN, stack := [] })
                                              else
                                                match evaluate (prog, s1) with
                                                | (v2, s2) =>
                                                  match v2 with
                                                  | none => (some (Rerr (Rabort Rtype_error)), s2)
                                                  | some v5 =>
                                                    match v5 with
                                                    | .Rval xs =>
                                                      (if LENGTH xs = 1 then
                                                        match pop_env s2 with
                                                        | none => (some (Rerr (Rabort Rtype_error)), s2)
                                                        | some s1 => (none, set_var dest (HD xs) s1)
                                                      else (some (Rerr (Rabort Rtype_error)), s2))
                                                    | .Rerr v9 => (some (Rerr v9), s2))
                              | _ => (some (Rerr (Rabort Rtype_error)), s)) ∧
                        ∀ (s : state γ ffi) (ret : Option (List Nat × spt _root_.Unit)) (handler : Option (Nat × prog))
                          (dest : Option Nat) (args : List Nat),
                          evaluate (Call ret dest args handler, s) =
                            match get_vars args (state.locals s) with
                            | none => (some (Rerr (Rabort Rtype_error)), s)
                            | some xs =>
                              match find_code dest xs (state.code s) (state.stack_frame_sizes s) with
                              | none => (some (Rerr (Rabort Rtype_error)), s)
                              | some v2 =>
                                match v2 with
                                | (args1, v5) =>
                                  match v5 with
                                  | (prog, ss) =>
                                    match ret with
                                    | none =>
                                      (if handler = none then
                                        if state.clock s = 0 then
                                          (some (Rerr (Rabort Rtimeout_error)), flush_state True s)
                                        else
                                          match evaluate (prog, call_env args1 ss (dec_clock s)) with
                                          | (v, s') =>
                                            match v with
                                            | none => (some (Rerr (Rabort Rtype_error)), s')
                                            | some res => (some res, s')
                                      else (some (Rerr (Rabort Rtype_error)), s))
                                    | some v1 =>
                                      match v1 with
                                      | (ns, names) =>
                                        if ¬ALL_DISTINCT ns then (some (Rerr (Rabort Rtype_error)), s)
                                        else
                                          match cut_env names (state.locals s) with
                                          | none => (some (Rerr (Rabort Rtype_error)), s)
                                          | some env =>
                                            let s1 := call_env args1 ss (push_env env (IS_SOME handler) (dec_clock s));
                                            if state.clock s = 0 then
                                              (some (Rerr (Rabort Rtimeout_error)), { s1 with locals := LN, stack := [] })
                                            else
                                              match evaluate (prog, s1) with
                                              | (v3, s2) =>
                                                match v3 with
                                                | none => (some (Rerr (Rabort Rtype_error)), s2)
                                                | some v6 =>
                                                  match v6 with
                                                  | .Rval xs' =>
                                                    (if LENGTH xs' = LENGTH ns then
                                                      match pop_env s2 with
                                                      | none => (some (Rerr (Rabort Rtype_error)), s2)
                                                      | some s1 => (none, set_vars ns xs' s1)
                                                    else (some (Rerr (Rabort Rtype_error)), s2))
                                                  | .Rerr v10 =>
                                                    match v10 with
                                                    | .Rraise x =>
                                                      (match handler with
                                                      | none => (some (Rerr (Rraise x)), s2)
                                                      | some v =>
                                                        match v with
                                                        | (n, h) => evaluate (h, set_var n x s2))
                                                    | .Rabort v14 => (some (Rerr (Rabort v14)), s2) := by
  exact evaluateEqs

/- HOL4: ∀P. (∀s. P (Skip,s)) ∧ (∀dest src s. P (Move dest src,s)) ∧
      (∀dest op args names_opt s. P (Assign dest op args names_opt,s)) ∧ (∀s. P (Tick,s)) ∧
      (∀k names s. P (MakeSpace k names,s)) ∧ (∀n s. P (Raise n,s)) ∧ (∀ns s. P (Return ns,s)) ∧
      (∀c1 c2 s. (∀res s1. (res,s1) = evaluate (c1,s) ∧ res = NONE ⇒ P (c2,s1)) ∧ P (c1,s) ⇒ P (Seq c1 c2,s)) ∧
      (∀n c1 c2 s.
         (∀x. get_var n s.locals = SOME x ∧ ¬isBool T x ∧ isBool F x ⇒ P (c2,s)) ∧
         (∀x. get_var n s.locals = SOME x ∧ isBool T x ⇒ P (c1,s)) ⇒
         P (If n c1 c2,s)) ∧
      (∀ret loc src s.
         (∀thunk_v v4 v v3 args1 v6 prog ss v1 dest names env s1.
            get_var src s.locals = SOME thunk_v ∧ dest_thunk thunk_v s.refs = IsThunk v4 v ∧ v4 = NotEvaluated ∧
            find_code (SOME loc) [thunk_v; v] s.code s.stack_frame_sizes = SOME v3 ∧ v3 = (args1,v6) ∧ v6 = (prog,ss) ∧
            ret = SOME v1 ∧ v1 = (dest,names) ∧ cut_env names s.locals = SOME env ∧
            s1 = call_env args1 ss (push_env env F (dec_clock s)) ∧ s.clock ≠ 0 ⇒
            P (prog,s1)) ∧
         (∀thunk_v v4 v v3 args1 v6 prog ss.
            get_var src s.locals = SOME thunk_v ∧ dest_thunk thunk_v s.refs = IsThunk v4 v ∧ v4 = NotEvaluated ∧
            find_code (SOME loc) [thunk_v; v] s.code s.stack_frame_sizes = SOME v3 ∧ v3 = (args1,v6) ∧ v6 = (prog,ss) ∧
            ret = NONE ∧ s.clock ≠ 0 ⇒
            P (prog,call_env args1 ss (dec_clock s))) ⇒
         P (Force ret loc src,s)) ∧
      (∀ret dest args handler s.
         (∀xs v2 args1 v5 prog ss v1 ns names env s1 v3 s2 v6 v10 x v n h.
            get_vars args s.locals = SOME xs ∧ find_code dest xs s.code s.stack_frame_sizes = SOME v2 ∧
            v2 = (args1,v5) ∧ v5 = (prog,ss) ∧ ret = SOME v1 ∧ v1 = (ns,names) ∧ ALL_DISTINCT ns ∧
            cut_env names s.locals = SOME env ∧ s1 = call_env args1 ss (push_env env (IS_SOME handler) (dec_clock s)) ∧
            s.clock ≠ 0 ∧ evaluate (prog,s1) = (v3,s2) ∧ v3 = SOME v6 ∧ v6 = Rerr v10 ∧ v10 = Rraise x ∧
            handler = SOME v ∧ v = (n,h) ⇒
            P (h,set_var n x s2)) ∧
         (∀xs v2 args1 v5 prog ss v1 ns names env s1.
            get_vars args s.locals = SOME xs ∧ find_code dest xs s.code s.stack_frame_sizes = SOME v2 ∧
            v2 = (args1,v5) ∧ v5 = (prog,ss) ∧ ret = SOME v1 ∧ v1 = (ns,names) ∧ ALL_DISTINCT ns ∧
            cut_env names s.locals = SOME env ∧ s1 = call_env args1 ss (push_env env (IS_SOME handler) (dec_clock s)) ∧
            s.clock ≠ 0 ⇒
            P (prog,s1)) ∧
         (∀xs v2 args1 v5 prog ss.
            get_vars args s.locals = SOME xs ∧ find_code dest xs s.code s.stack_frame_sizes = SOME v2 ∧
            v2 = (args1,v5) ∧ v5 = (prog,ss) ∧ ret = NONE ∧ handler = NONE ∧ s.clock ≠ 0 ⇒
            P (prog,call_env args1 ss (dec_clock s))) ⇒
         P (Call ret dest args handler,s)) ⇒
      ∀v v1. P (v,v1) -/
theorem evaluate_ind {γ ffi : Type} [Nonempty γ] [Nonempty ffi] (P : prog × state γ ffi → Prop) :
    ((∀ (s : state γ ffi), P (Skip, s)) ∧
        (∀ (dest src : Nat) (s : state γ ffi), P (Move dest src, s)) ∧
          (∀ (dest : Nat) (op : op) (args : List Nat) (names_opt : Option (spt _root_.Unit)) (s : state γ ffi),
              P (Assign dest op args names_opt, s)) ∧
            (∀ (s : state γ ffi), P (Tick, s)) ∧
              (∀ (k : Nat) (names : spt _root_.Unit) (s : state γ ffi), P (MakeSpace k names, s)) ∧
                (∀ (n : Nat) (s : state γ ffi), P (Raise n, s)) ∧
                  (∀ (ns : List Nat) (s : state γ ffi), P (Return ns, s)) ∧
                    (∀ (c1 c2 : prog) (s : state γ ffi),
                        (∀ (res : Option (result (List v) v)) (s1 : state γ ffi),
                              (res, s1) = evaluate (c1, s) ∧ res = none → P (c2, s1)) ∧
                            P (c1, s) →
                          P (dataLang.Seq c1 c2, s)) ∧
                      (∀ (n : Nat) (c1 c2 : prog) (s : state γ ffi),
                          ((∀ (x : v),
                                get_var n (state.locals s) = some x ∧ ¬isBool True x ∧ isBool False x → P (c2, s)) ∧
                              ∀ (x : v), get_var n (state.locals s) = some x ∧ isBool True x → P (c1, s)) →
                            P (If n c1 c2, s)) ∧
                        (∀ (ret : Option (Nat × spt _root_.Unit)) (loc src : Nat) (s : state γ ffi),
                            ((∀ (thunk_v : v) (v4 : thunk_mode) (v : v) (v3 : List dataSem.v × prog × Option Nat)
                                  (args1 : List dataSem.v) (v6 : prog × Option Nat) (prog : prog) (ss : Option Nat)
                                  (v1 : Nat × spt _root_.Unit) (dest : Nat) (names : spt _root_.Unit)
                                  (env : spt dataSem.v) (s1 : state γ ffi),
                                  get_var src (state.locals s) = some thunk_v ∧
                                      dest_thunk thunk_v (state.refs s) = dest_thunk_ret.IsThunk v4 v ∧
                                        v4 = NotEvaluated ∧
                                          find_code (some loc) [thunk_v, v] (state.code s) (state.stack_frame_sizes s) =
                                              some v3 ∧
                                            v3 = (args1, v6) ∧
                                              v6 = (prog, ss) ∧
                                                ret = some v1 ∧
                                                  v1 = (dest, names) ∧
                                                    cut_env names (state.locals s) = some env ∧
                                                      s1 = call_env args1 ss (push_env env False (dec_clock s)) ∧
                                                        ¬state.clock s = 0 →
                                    P (prog, s1)) ∧
                                ∀ (thunk_v : v) (v4 : thunk_mode) (v : v) (v3 : List dataSem.v × prog × Option Nat)
                                  (args1 : List dataSem.v) (v6 : prog × Option Nat) (prog : prog) (ss : Option Nat),
                                  get_var src (state.locals s) = some thunk_v ∧
                                      dest_thunk thunk_v (state.refs s) = dest_thunk_ret.IsThunk v4 v ∧
                                        v4 = NotEvaluated ∧
                                          find_code (some loc) [thunk_v, v] (state.code s) (state.stack_frame_sizes s) =
                                              some v3 ∧
                                            v3 = (args1, v6) ∧ v6 = (prog, ss) ∧ ret = none ∧ ¬state.clock s = 0 →
                                    P (prog, call_env args1 ss (dec_clock s))) →
                              P (Force ret loc src, s)) ∧
                          ∀ (ret : Option (List Nat × spt _root_.Unit)) (dest : Option Nat) (args : List Nat)
                            (handler : Option (Nat × prog)) (s : state γ ffi),
                            ((∀ (xs : List v) (v2 : List v × prog × Option Nat) (args1 : List v) (v5 : prog × Option Nat)
                                  (prog : prog) (ss : Option Nat) (v1 : List Nat × spt _root_.Unit) (ns : List Nat)
                                  (names : spt _root_.Unit) (env : spt v) (s1 : state γ ffi)
                                  (v3 : Option (result (List v) v)) (s2 : state γ ffi) (v6 : result (List v) v)
                                  (v10 : error_result v) (x : v) (v : Nat × dataLang.prog) (n : Nat) (h : dataLang.prog),
                                  get_vars args (state.locals s) = some xs ∧
                                      find_code dest xs (state.code s) (state.stack_frame_sizes s) = some v2 ∧
                                        v2 = (args1, v5) ∧
                                          v5 = (prog, ss) ∧
                                            ret = some v1 ∧
                                              v1 = (ns, names) ∧
                                                ALL_DISTINCT ns ∧
                                                  cut_env names (state.locals s) = some env ∧
                                                    s1 =
                                                        call_env args1 ss (push_env env (IS_SOME handler) (dec_clock s)) ∧
                                                      ¬state.clock s = 0 ∧
                                                        evaluate (prog, s1) = (v3, s2) ∧
                                                          v3 = some v6 ∧
                                                            v6 = Rerr v10 ∧
                                                              v10 = Rraise x ∧ handler = some v ∧ v = (n, h) →
                                    P (h, set_var n x s2)) ∧
                                (∀ (xs : List v) (v2 : List v × prog × Option Nat) (args1 : List v)
                                    (v5 : prog × Option Nat) (prog : prog) (ss : Option Nat)
                                    (v1 : List Nat × spt _root_.Unit) (ns : List Nat) (names : spt _root_.Unit)
                                    (env : spt v) (s1 : state γ ffi),
                                    get_vars args (state.locals s) = some xs ∧
                                        find_code dest xs (state.code s) (state.stack_frame_sizes s) = some v2 ∧
                                          v2 = (args1, v5) ∧
                                            v5 = (prog, ss) ∧
                                              ret = some v1 ∧
                                                v1 = (ns, names) ∧
                                                  ALL_DISTINCT ns ∧
                                                    cut_env names (state.locals s) = some env ∧
                                                      s1 =
                                                          call_env args1 ss
                                                            (push_env env (IS_SOME handler) (dec_clock s)) ∧
                                                        ¬state.clock s = 0 →
                                      P (prog, s1)) ∧
                                  ∀ (xs : List v) (v2 : List v × prog × Option Nat) (args1 : List v)
                                    (v5 : prog × Option Nat) (prog : prog) (ss : Option Nat),
                                    get_vars args (state.locals s) = some xs ∧
                                        find_code dest xs (state.code s) (state.stack_frame_sizes s) = some v2 ∧
                                          v2 = (args1, v5) ∧
                                            v5 = (prog, ss) ∧ ret = none ∧ handler = none ∧ ¬state.clock s = 0 →
                                      P (prog, call_env args1 ss (dec_clock s))) →
                              P (Call ret dest args handler, s)) →
      ∀ (v : prog) (v1 : state γ ffi), P (v, v1) := by
  rintro ⟨skip, move, assign, tick, space, raise, ret, seq, cond, force, call⟩ p s
  generalize hc : s.clock = n
  induction n using Nat.strongRecOn generalizing p s with
  | ind n outer =>
    generalize hp : sizeOf p = m
    induction m using Nat.strongRecOn generalizing p s with
    | ind m inner =>
      subst m n
      have smaller : ∀ (q : prog) (t : state γ ffi), t.clock < s.clock → P (q, t) :=
        fun q t lt => outer _ lt q t rfl
      cases p with
      | Skip => exact skip _
      | Move => exact move _ _ _
      | Assign => exact assign _ _ _ _ _
      | Tick => exact tick _
      | MakeSpace => exact space _ _ _
      | Raise => exact raise _ _
      | Return => exact ret _ _
      | Seq a b =>
        apply seq
        constructor
        · rintro r t ⟨h, _⟩
          rcases Nat.lt_or_eq_of_le (evaluate_clock a s r t h.symm) with lt | eq
          · exact smaller _ _ lt
          · exact inner (sizeOf b) (by simp <;> omega) b t eq rfl
        · exact inner (sizeOf a) (by simp <;> omega) a s rfl rfl
      | If k a b =>
        apply cond
        constructor <;> intro _ _
        · exact inner (sizeOf b) (by simp <;> omega) b s rfl rfl
        · exact inner (sizeOf a) (by simp <;> omega) a s rfl rfl
      | Force =>
        apply force
        constructor
        · intro _ _ _ _ _ _ _ _ _ _ _ _ t
          rintro ⟨_, _, _, _, _, _, _, _, _, rfl, h⟩
          apply smaller
          simp only [call_env, push_env_clock]
          exact evaluateAux_clock_step h
        · intro _ _ _ _ _ _ _ _
          rintro ⟨_, _, _, _, _, _, _, h⟩
          exact smaller _ _ (evaluateAux_clock_step h)
      | Call =>
        apply call
        refine ⟨?_, ?_, ?_⟩
        · intro _ _ _ _ q _ _ _ _ _ t r u _ _ _ _ _ _
          rintro ⟨_, _, _, _, _, _, _, _, ht, h, he, _⟩
          apply smaller
          apply Nat.lt_of_le_of_lt (evaluate_clock q t r u he)
          rw [ht]
          simp only [call_env, push_env_clock]
          exact evaluateAux_clock_step h
        · intro _ _ _ _ _ _ _ _ _ _ t
          rintro ⟨_, _, _, _, _, _, _, _, rfl, h⟩
          apply smaller
          simp only [call_env, push_env_clock]
          exact evaluateAux_clock_step h
        · intro _ _ _ _ _ _
          rintro ⟨_, _, _, _, _, _, h⟩
          exact smaller _ _ (evaluateAux_clock_step h)

end dataSem
