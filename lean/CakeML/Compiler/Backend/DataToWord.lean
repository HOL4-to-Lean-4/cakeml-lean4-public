import CakeML.Compiler.Backend.DataLang
import CakeML.Compiler.Backend.WordToWord
import CakeML.Compiler.Backend.WordBignum
import CakeML.Compiler.Backend.WordDepth
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Prelude.IntBitwise
import CakeML.Prelude.Byte
import CakeML.Prelude.Multiword
import CakeML.Prelude.PatternMatches
import CakeML.Aux.M12PartG.BignumSkel

open Classical
noncomputable section
namespace data_to_word
open HOL dataLang wordLang word_bignum backend_common asm int_bitwise

/- HOL4: gc_kind = None | Simple | Generational (num list) -/
inductive gc_kind where | None | Simple | Generational : List Nat → gc_kind deriving Inhabited
export gc_kind (None Simple Generational)
/- HOL4: gc_kind_size None = 0, gc_kind_size Simple = 0,
   gc_kind_size (Generational xs) = 1 + list_size (λx. x) xs -/
def gc_kind_size : gc_kind → Nat
  | .None | .Simple => 0
  | .Generational xs => 1 + HOL.list_size (fun x => x) xs
/- HOL4: data_to_word$config record -/
structure config where
  tag_bits : Nat
  len_bits : Nat
  pad_bits : Nat
  len_size : Nat
  arch_width : asm.arch_width
  has_div : Prop
  has_longdiv : Prop
  has_imul : Prop
  has_idiv : Prop
  has_fp_ops : Prop
  has_fp_tern : Prop
  be : Prop
  call_empty_ffi : Prop
  gc_kind : gc_kind
  deriving Inhabited
/- HOL4: recordtype.config (the constructor for the config record) -/
namespace recordtype
abbrev config := data_to_word.config.mk
namespace config.seldef
abbrev tag_bits := data_to_word.config.tag_bits
abbrev len_bits := data_to_word.config.len_bits
abbrev pad_bits := data_to_word.config.pad_bits
abbrev len_size := data_to_word.config.len_size
abbrev arch_width := data_to_word.config.arch_width
abbrev has_div := data_to_word.config.has_div
abbrev has_longdiv := data_to_word.config.has_longdiv
abbrev has_imul := data_to_word.config.has_imul
abbrev has_idiv := data_to_word.config.has_idiv
abbrev has_fp_ops := data_to_word.config.has_fp_ops
abbrev has_fp_tern := data_to_word.config.has_fp_tern
abbrev be := data_to_word.config.be
abbrev call_empty_ffi := data_to_word.config.call_empty_ffi
abbrev gc_kind := data_to_word.config.gc_kind
end config.seldef
end recordtype
/- HOL4: config_CASE (config fields) f = f fields -/
def config_CASE {α : Type} (x : config)
    (f : Nat → Nat → Nat → Nat → asm.arch_width → Prop → Prop → Prop → Prop → Prop → Prop → Prop → Prop → gc_kind → α) : α :=
  f x.tag_bits x.len_bits x.pad_bits x.len_size x.arch_width x.has_div x.has_longdiv x.has_imul
    x.has_idiv x.has_fp_ops x.has_fp_tern x.be x.call_empty_ffi x.gc_kind
/- HOL4: config_size is the generated structural size -/
def config_size (x : config) : Nat :=
  1 + (x.tag_bits + x.len_bits + x.pad_bits + x.len_size + (match x.arch_width with | .Arch32 | .Arch64 => 0) +
    bool_size x.has_div + bool_size x.has_longdiv + bool_size x.has_imul +
    bool_size x.has_idiv + bool_size x.has_fp_ops + bool_size x.has_fp_tern +
    bool_size x.be + bool_size x.call_empty_ffi + gc_kind_size x.gc_kind)

namespace recordtype.config.seldef
/- HOL4: config n n0 n1 n2 a b b0 b1 b2 b3 b4 b5 b6 g with tag_bits updated_by f =
    config (f n) n0 n1 n2 a b b0 b1 b2 b3 b4 b5 b6 g -/
def tag_bits_fupd (f : Nat → Nat) (s : data_to_word.config) := {s with tag_bits := f s.tag_bits}
/- HOL4: config n n0 n1 n2 a b b0 b1 b2 b3 b4 b5 b6 g with len_bits updated_by f =
    config n (f n0) n1 n2 a b b0 b1 b2 b3 b4 b5 b6 g -/
def len_bits_fupd (f : Nat → Nat) (s : data_to_word.config) := {s with len_bits := f s.len_bits}
/- HOL4: config n n0 n1 n2 a b b0 b1 b2 b3 b4 b5 b6 g with pad_bits updated_by f =
    config n n0 (f n1) n2 a b b0 b1 b2 b3 b4 b5 b6 g -/
def pad_bits_fupd (f : Nat → Nat) (s : data_to_word.config) := {s with pad_bits := f s.pad_bits}
/- HOL4: config n n0 n1 n2 a b b0 b1 b2 b3 b4 b5 b6 g with len_size updated_by f =
    config n n0 n1 (f n2) a b b0 b1 b2 b3 b4 b5 b6 g -/
def len_size_fupd (f : Nat → Nat) (s : data_to_word.config) := {s with len_size := f s.len_size}
/- HOL4: config n n0 n1 n2 a b b0 b1 b2 b3 b4 b5 b6 g with arch_width updated_by f =
    config n n0 n1 n2 (f a) b b0 b1 b2 b3 b4 b5 b6 g -/
def arch_width_fupd (f : asm.arch_width → asm.arch_width) (s : data_to_word.config) :=
  {s with arch_width := f s.arch_width}
/- HOL4: config n n0 n1 n2 a b b0 b1 b2 b3 b4 b5 b6 g with has_div updated_by f =
    config n n0 n1 n2 a (f b) b0 b1 b2 b3 b4 b5 b6 g -/
def has_div_fupd (f : Prop → Prop) (s : data_to_word.config) := {s with has_div := f s.has_div}
/- HOL4: config n n0 n1 n2 a b b0 b1 b2 b3 b4 b5 b6 g with has_longdiv updated_by f =
    config n n0 n1 n2 a b (f b0) b1 b2 b3 b4 b5 b6 g -/
def has_longdiv_fupd (f : Prop → Prop) (s : data_to_word.config) := {s with has_longdiv := f s.has_longdiv}
/- HOL4: config n n0 n1 n2 a b b0 b1 b2 b3 b4 b5 b6 g with has_imul updated_by f =
    config n n0 n1 n2 a b b0 (f b1) b2 b3 b4 b5 b6 g -/
def has_imul_fupd (f : Prop → Prop) (s : data_to_word.config) := {s with has_imul := f s.has_imul}
/- HOL4: config n n0 n1 n2 a b b0 b1 b2 b3 b4 b5 b6 g with has_idiv updated_by f =
    config n n0 n1 n2 a b b0 b1 (f b2) b3 b4 b5 b6 g -/
def has_idiv_fupd (f : Prop → Prop) (s : data_to_word.config) := {s with has_idiv := f s.has_idiv}
/- HOL4: config n n0 n1 n2 a b b0 b1 b2 b3 b4 b5 b6 g with has_fp_ops updated_by f =
    config n n0 n1 n2 a b b0 b1 b2 (f b3) b4 b5 b6 g -/
def has_fp_ops_fupd (f : Prop → Prop) (s : data_to_word.config) := {s with has_fp_ops := f s.has_fp_ops}
/- HOL4: config n n0 n1 n2 a b b0 b1 b2 b3 b4 b5 b6 g with has_fp_tern updated_by f =
    config n n0 n1 n2 a b b0 b1 b2 b3 (f b4) b5 b6 g -/
def has_fp_tern_fupd (f : Prop → Prop) (s : data_to_word.config) := {s with has_fp_tern := f s.has_fp_tern}
/- HOL4: config n n0 n1 n2 a b b0 b1 b2 b3 b4 b5 b6 g with be updated_by f =
    config n n0 n1 n2 a b b0 b1 b2 b3 b4 (f b5) b6 g -/
def be_fupd (f : Prop → Prop) (s : data_to_word.config) := {s with be := f s.be}
/- HOL4: config n n0 n1 n2 a b b0 b1 b2 b3 b4 b5 b6 g with call_empty_ffi updated_by f =
    config n n0 n1 n2 a b b0 b1 b2 b3 b4 b5 (f b6) g -/
def call_empty_ffi_fupd (f : Prop → Prop) (s : data_to_word.config) := {s with call_empty_ffi := f s.call_empty_ffi}
/- HOL4: config n n0 n1 n2 a b b0 b1 b2 b3 b4 b5 b6 g with gc_kind updated_by f =
    config n n0 n1 n2 a b b0 b1 b2 b3 b4 b5 b6 (f g) -/
def gc_kind_fupd (f : data_to_word.gc_kind → data_to_word.gc_kind) (s : data_to_word.config) :=
  {s with gc_kind := f s.gc_kind}
end recordtype.config.seldef

private abbrev gc_kind_repr := Sum _root_.Unit (Sum _root_.Unit (List Nat))
/- HOL4: (∀a. gc_kind_ABS (gc_kind_REP a) = a) ∧
    ∀r. (λx. T) r ⇔ gc_kind_REP (gc_kind_ABS r) = r -/
opaque gc_kind_bij : HOL.Aux.DatatypeBijection gc_kind_repr gc_kind := {
  abs := fun r => match r with
    | .inl _ => .None | .inr (.inl _) => .Simple | .inr (.inr ns) => .Generational ns
  rep := fun r => match r with
    | .None => .inl () | .Simple => .inr (.inl ()) | .Generational ns => .inr (.inr ns)
  abs_rep := by intro r; cases r <;> rfl
  rep_abs := by intro r; rcases r with u | (u | ns) <;> first | rfl | cases u; rfl
}
/- HOL4: data_to_word$gc_kind_ABS -/
def gc_kind_ABS := gc_kind_bij.abs
/- HOL4: data_to_word$gc_kind_REP -/
def gc_kind_REP := gc_kind_bij.rep
/- HOL4: gc_kind_CONS = gc_kind_ABS -/
abbrev gc_kind_CONS := gc_kind_ABS

private abbrev config_repr := Nat × Nat × Nat × Nat × asm.arch_width ×
  Prop × Prop × Prop × Prop × Prop × Prop × Prop × Prop × gc_kind
/- HOL4: (∀a. config_ABS (config_REP a) = a) ∧
    ∀r. (λx. T) r ⇔ config_REP (config_ABS r) = r -/
opaque config_bij : HOL.Aux.DatatypeBijection config_repr config := {
  abs := fun (a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13) =>
    ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13⟩
  rep := fun s => (s.tag_bits,s.len_bits,s.pad_bits,s.len_size,s.arch_width,
    s.has_div,s.has_longdiv,s.has_imul,s.has_idiv,s.has_fp_ops,s.has_fp_tern,s.be,s.call_empty_ffi,s.gc_kind)
  abs_rep := by intro s; cases s; rfl
  rep_abs := by intro r; rcases r with ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13⟩; rfl
}
/- HOL4: data_to_word$config_ABS -/
def config_ABS := config_bij.abs
/- HOL4: data_to_word$config_REP -/
def config_REP := config_bij.rep
/- HOL4: config_CONS = config_ABS -/
abbrev config_CONS := config_ABS

/- HOL4: adjust_var n = 2 * n + 2 -/
def adjust_var (n : Nat) : Nat := 2*n + 2
/- HOL4: adjust_set names = fromAList (MAP (λ(n,k). (adjust_var n,())) (toAList names)) -/
def adjust_set (names : HOL.num_set) : HOL.num_set := sptree.fromAList ((sptree.toAList names).map fun (n,_) => (adjust_var n,()))
/- HOL4: adjust_sets (names:num_set) =
    (LS (),adjust_set names):num_set # num_set -/
def adjust_sets (names : HOL.num_set) : HOL.num_set × HOL.num_set := (HOL.LS (), adjust_set names)
/- HOL4: Unit = wordLang$Const 0 -/
def Unit : wordLang.exp := .Const 0
/- HOL4: GiveUp = Seq (Assign 1 (Const (-1))) (Alloc 1 (adjust_sets LN)) -/
def GiveUp : wordLang.prog := .Seq (.Assign 1 (.Const (-1))) (.Alloc 1 (adjust_sets HOL.LN))
/- HOL4: BignumHalt r = If Test r (Imm 1) Skip GiveUp -/
def BignumHalt (r : Nat) : wordLang.prog := .If .Test r (.Imm 1) .Skip GiveUp
/- HOL4: word64_tag = 11 -/
def word64_tag : Nat := 11
/- HOL4: make_header conf tag len = len * 2 ** (arch_width_bits - len_size) + tag * 4 + 3 -/
def make_header (conf : config) (tag len : Nat) : Nat := len * 2^(arch_width_bits conf.arch_width - conf.len_size) + tag*4 + 3
def tag_mask (conf : config) : Int := let l := arch_width_bits conf.arch_width - conf.len_size; if l ≤ 2 then 0 else Int.ofNat (2^l - 4)
/- HOL4: encode_header conf tag len = if tag < 2 ** (arch_width_bits conf.arch_width - conf.len_size - 2) /\
   tag < 2 ** arch_width_bits conf.arch_width DIV 16 /\ len < 2 ** (arch_width_bits conf.arch_width - 4) /\
   len < 2 ** conf.len_size then SOME (make_header conf tag len) else NONE -/
def encode_header (conf : config) (tag len : Nat) : Option Nat :=
  if tag < 2^(arch_width_bits conf.arch_width - conf.len_size - 2) ∧
      tag < (2^arch_width_bits conf.arch_width) / 16 ∧
      len < 2^(arch_width_bits conf.arch_width - 4) ∧ len < 2^conf.len_size then
    some (make_header conf tag len)
  else none
def list_Seq : List wordLang.prog → wordLang.prog | [] => .Skip | [x] => x | x :: y :: xs => .Seq x (list_Seq (y::xs))
def StoreEach (c : config) (v : Nat) : List Nat → Nat → wordLang.prog | [], _ => .Skip | x :: xs, off => .Seq (.Store (.Op .Add [.Var v, .Const (Int.ofNat off)]) x) (StoreEach c v xs (off + arch_bytes c.arch_width))
def small_shift_length (c : config) := c.len_bits + c.tag_bits + 1
def shift_length (c : config) := 1 + c.pad_bits + c.len_bits + c.tag_bits + 1
/- HOL4: get_lowerbits conf w = int_or (w % &(2 ** small_shift_length conf)) 1 -/
def get_lowerbits (c : config) (w : Int) : Int :=
  int_or (HOL.int_mod w (Int.ofNat (2 ^ small_shift_length c))) 1
def conf_ok (bits : Nat) (c : config) : Prop := arch_width_bits c.arch_width = bits ∧ shift_length c < bits ∧ backend_common.word_shift bits ≤ shift_length c ∧ c.len_size ≠ 0 ∧ c.len_size + 9 < bits
def max_heap_limit (bits : Nat) (c : config) := min (2^bits / 2^(shift_length c)) (2^bits / 2^(backend_common.word_shift bits + 1))
def all_ones (m n : Nat) : Int := if m ≤ n then 0 else Int.ofNat (2^m - 2^n)
def maxout_bits (n rep_len k : Nat) : Int := if n < 2^rep_len - 1 then Int.ofNat (n * 2^k) else all_ones (k+rep_len) k
def ptr_bits (c : config) (tag len : Nat) : Int := int_or (maxout_bits tag c.tag_bits (1+c.len_bits)) (maxout_bits len c.len_bits 1)
/- HOL4: real_addr conf r = if k = l /\ conf.len_bits = 0 /\ conf.tag_bits = 0 then
   Op Add [Lookup CurrHeap; Op Sub [Var r; Const 1]] else ... -/
def real_addr (c : config) (r : Nat) : wordLang.exp :=
  let k := arch_shift c.arch_width; let l := shift_length c
  if k = l ∧ c.len_bits = 0 ∧ c.tag_bits = 0 then .Op .Add [.Lookup .CurrHeap, .Op .Sub [.Var r, .Const 1]]
  else if k ≤ c.pad_bits + 1 then .Op .Add [.Lookup .CurrHeap, ShiftN .Lsr (.Var r) (l-k)]
  else .Op .Add [.Lookup .CurrHeap, ShiftN .Lsl (ShiftN .Lsr (.Var r) l) k]
def real_offset (c : config) (r : Nat) : wordLang.exp := .Op .Add [.Const (Int.ofNat (arch_bytes c.arch_width)), ShiftN .Lsl (.Var r) (arch_shift c.arch_width - 1)]
def real_byte_offset (_ : config) (r : Nat) : wordLang.exp := ShiftN .Lsr (.Var r) 1
def real_bit_offset (_ : config) (r : Nat) : wordLang.exp := ShiftN .Lsr (.Var r) 4

/- HOL4: word_op_type = Bitwise binop | Carried binop -/
inductive word_op_type where | Bitwise : binop → word_op_type | Carried : binop → word_op_type deriving Inhabited
export word_op_type (Bitwise Carried)
/- HOL4: word_op_type_size (Bitwise b) = 1 + binop_size b, and similarly Carried -/
def word_op_type_size : word_op_type → Nat
  | .Bitwise b | .Carried b => 1 + asm.binop_size b

/- HOL4: (∀a. word_op_type_ABS (word_op_type_REP a) = a) ∧
    ∀r. (λx. T) r ⇔ word_op_type_REP (word_op_type_ABS r) = r -/
opaque word_op_type_bij : HOL.Aux.DatatypeBijection (Sum asm.binop asm.binop) word_op_type := {
  abs := fun r => match r with | .inl b => .Bitwise b | .inr b => .Carried b
  rep := fun r => match r with | .Bitwise b => .inl b | .Carried b => .inr b
  abs_rep := by intro r; cases r <;> rfl
  rep_abs := by intro r; cases r <;> rfl
}
/- HOL4: data_to_word$word_op_type_ABS -/
def word_op_type_ABS := word_op_type_bij.abs
/- HOL4: data_to_word$word_op_type_REP -/
def word_op_type_REP := word_op_type_bij.rep
/- HOL4: word_op_type_CONS = word_op_type_ABS -/
abbrev word_op_type_CONS := word_op_type_ABS

def lookup_word_op : opw → word_op_type
  | .Andw => .Bitwise .And | .Orw => .Bitwise .Or | .Xor => .Bitwise .Xor | .Add => .Carried .Add | .Sub => .Carried .Sub

/- HOL4: the following locations are consecutive starting at word_num_stubs -/
def FromList_location := word_num_stubs
def FromList1_location := FromList_location + 1
def RefByte_location := FromList1_location + 1
def RefArray_location := RefByte_location + 1
def Replicate_location := RefArray_location + 1
def AnyArith_location := Replicate_location + 1
def Add_location := AnyArith_location + 1
def Sub_location := Add_location + 1
def Mul_location := Sub_location + 1
def Div_location := Mul_location + 1
def Mod_location := Div_location + 1
def Compare1_location := Mod_location + 1
def Compare_location := Compare1_location + 1
def Equal1_location := Compare_location + 1
def Equal_location := Equal1_location + 1
def LongDiv1_location := Equal_location + 1
def LongDiv_location := LongDiv1_location + 1
def MemCopy_location := LongDiv_location + 1
def ByteCopy_location := MemCopy_location + 1
def ByteCopyAdd_location := ByteCopy_location + 1
def ByteCopySub_location := ByteCopyAdd_location + 1
def ByteCopyNew_location := ByteCopySub_location + 1
def Install_location := ByteCopyNew_location + 1
def ByteCopyAlign_location := Install_location + 1
def InstallData_location := ByteCopyAlign_location + 1
def ByteCopyLoop_location := InstallData_location + 1
def Append_location := ByteCopyLoop_location + 1
def AppendMainLoop_location := Append_location + 1
def AppendLenLoop_location := AppendMainLoop_location + 1
def XorLoop_location := AppendLenLoop_location + 1
def SmallnumDivMod_location := XorLoop_location + 1
def StringCmpLoop_location := SmallnumDivMod_location + 1
def ScanEq_location := StringCmpLoop_location + 1
def ScanNeq_location := ScanEq_location + 1
def WordCopy_location := ScanNeq_location + 1
def WordCopyLoop_location := WordCopy_location + 1
def WordCopyAdd_location := WordCopyLoop_location + 1
def WordCopySub_location := WordCopyAdd_location + 1
def Bignum_location := WordCopySub_location + 1

end data_to_word

namespace data_to_word
open HOL dataLang wordLang word_bignum backend_common asm int_bitwise word_depth mlstring

/- HOL4: ShiftVar bits sh v n = bounded variable shift -/
def ShiftVar (bits : Nat) (sh : ast.shift) (v n : Nat) : wordLang.exp :=
  if sh = .Ror then
    let m := if n < bits then n else n % bits
    if m = 0 then .Var v else ShiftN sh (.Var v) m
  else if n = 0 then .Var v
  else if bits ≤ n then if sh = .Asr then ShiftN sh (.Var v) (bits - 1) else .Const 0
  else ShiftN sh (.Var v) n

/- HOL4: get_names NONE = LN, get_names (SOME x) = x -/
def get_names {α : Type} (x : Option (HOL.num_map α)) : HOL.num_map α := match x with | none => HOL.LN | some a => a

/- HOL4: SetBool dest cmp r ri = If cmp r ri (Assign dest TRUE_CONST) (Assign dest FALSE_CONST) -/
def SetBool (dest : Nat) (cmp : asm.cmp) (r : Nat) (ri : asm.reg_imm) : wordLang.prog :=
  .If cmp r ri (.Assign dest (.Const 2)) (.Assign dest (.Const 0))

/- HOL4: Overload FALSE_CONST = “wordLang$Const 0” -/
abbrev FALSE_CONST : wordLang.exp := .Const 0
/- HOL4: Overload TRUE_CONST = “wordLang$Const 2” -/
abbrev TRUE_CONST : wordLang.exp := .Const 2

/- HOL4: AssignCmp compares two registers and writes a tagged boolean. -/
def AssignCmp (dest : Nat) : ast.opb → Nat → Nat → wordLang.prog
  | .Lt, v1, v2 => SetBool dest .Lower v1 (.Reg v2)
  | .Gt, v1, v2 => SetBool dest .Lower v2 (.Reg v1)
  | .Leq, v1, v2 => SetBool dest .NotLower v2 (.Reg v1)
  | .Geq, v1, v2 => SetBool dest .NotLower v1 (.Reg v2)

/- HOL4: SmallnumCompare cmp dest v1 v2 = If cmp ... -/
def SmallnumCompare (cmp : asm.cmp) (dest v1 v2 : Nat) : wordLang.prog :=
  SetBool (adjust_var dest) cmp (adjust_var v1) (.Reg (adjust_var v2))

/- HOL4: SmallnumMul c dest v1 v2 performs a tagged small multiplication. -/
def SmallnumMul (c : config) (dest v1 v2 : Nat) : wordLang.prog :=
  list_Seq [.Assign 1 (ShiftVar (arch_width_bits c.arch_width) .Asr (adjust_var v1) 1),
    if c.has_imul then .Inst (.Arith (.IMul 1 1 (adjust_var v2) 3))
    else .Inst (.Arith (.LongMul 3 1 1 (adjust_var v2))),
    .Assign (adjust_var dest) (.Var 1)]

/- HOL4: SmallDivMod is the machine signed division helper. -/
def SmallDivMod (is_mod : Prop) (v1 v2 : Nat) : wordLang.prog :=
  list_Seq [.Inst (.Arith (.IDiv 1 3 (adjust_var v1) (adjust_var v2))),
    .If .Equal 3 (.Imm 0) .Skip
      (list_Seq [.Assign 5 (.Op .Xor [.Var 3, .Var (adjust_var v2)]),
        .If .Less 5 (.Imm 0) (if is_mod then .Assign 3 (.Op .Add [.Var 3, .Var (adjust_var v2)])
          else .Assign 1 (.Op .Sub [.Var 1, .Const 1])) .Skip])]

/- HOL4:
  SmallnumDivCall is_mod secn l dest names v1 v2 =
    list_Seq [MustTerminate
      (Call (SOME ([1;3],adjust_sets (get_names names),Skip,secn,l))
        (SOME SmallnumDivMod_location) [adjust_var v1;adjust_var v2] NONE);
      Move 2 [(adjust_var dest,if is_mod then 3 else 1)]
-/
def SmallnumDivCall (is_mod : Prop) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat) : wordLang.prog :=
  list_Seq [.MustTerminate (.Call (some ([1,3], adjust_sets (get_names names), .Skip, secn, l))
      (some SmallnumDivMod_location) [adjust_var v1, adjust_var v2] none),
    .Move 2 [(adjust_var dest, if is_mod then 3 else 1)]]

/- HOL4: SmallnumDiv chooses direct division or the call helper. -/
def SmallnumDiv (c : config) (is_mod : Prop) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat) : wordLang.prog :=
  if c.has_idiv then .Seq (SmallDivMod is_mod v1 v2)
    (.Assign (adjust_var dest) (if is_mod then .Var 3 else ShiftVar (arch_width_bits c.arch_width) .Lsl 1 1))
  else SmallnumDivCall is_mod secn l dest names v1 v2

/- HOL4: assign_* definitions return a word program and the updated sequence number. -/
def skip_assign (l : Nat) : wordLang.prog × Nat := (.Skip, l)
/- HOL4: SilentFFI c n names = if c.call_empty_ffi then ... else Skip -/
def SilentFFI (c : config) (n : Nat) (names : HOL.num_set × HOL.num_set) : wordLang.prog :=
  if c.call_empty_ffi then
    list_Seq [.Assign n (.Const 0), .Assign 7 (.Op .Sub [.Lookup .NextFree, .Lookup .CurrHeap]),
      .Assign 9 (.Lookup .HeapLength), .FFI (mlit "") 7 n 9 n names]
  else .Skip
def assign_Const (i : Int) (l dest : Nat) : wordLang.prog × Nat :=
  (.Assign (adjust_var dest) (.Const (2*i)), l)
def assign_SetGlobalsPtr (c : config) (l dest v1 : Nat) : wordLang.prog × Nat :=
  (.Seq (.Set .Globals (.Var (adjust_var v1)))
    (.Seq (.Set .GlobReal (real_addr c (adjust_var v1))) (.Assign (adjust_var dest) Unit)), l)
def assign_Global (c : config) (n l dest : Nat) : wordLang.prog × Nat :=
  (.Assign (adjust_var dest) (.Load (.Op .Add [.Lookup .GlobReal,
    .Const (Int.ofNat (arch_bytes c.arch_width * (n + 1)))])), l)
def assign_SetGlobal (c : config) (n l dest v1 : Nat) : wordLang.prog × Nat :=
  (.Seq (.Store (.Op .Add [.Lookup .GlobReal,
      .Const (Int.ofNat (arch_bytes c.arch_width * (n + 1)))]) (adjust_var v1))
    (.Assign (adjust_var dest) Unit), l)
def assign_El (c : config) (l dest v1 v2 : Nat) : wordLang.prog × Nat :=
  (.Assign (adjust_var dest) (.Load (.Op .Add [real_addr c (adjust_var v1), real_offset c (adjust_var v2)])), l)
def assign_ElemAt (c : config) (n l dest v1 : Nat) : wordLang.prog × Nat :=
  (.Assign (adjust_var dest) (.Load (.Op .Add [real_addr c (adjust_var v1),
      .Const (Int.ofNat (arch_bytes c.arch_width * (n + 1)))])), l)
def assign_DerefByte (c : config) (l dest v1 v2 : Nat) : wordLang.prog × Nat :=
  (list_Seq [.Assign 1 (.Op .Add [real_addr c (adjust_var v1), real_byte_offset c (adjust_var v2)]),
    .Inst (.Mem .Load8 3 (.Addr 1 (Int.ofNat (arch_bytes c.arch_width)))),
    .Assign (adjust_var dest) (ShiftN .Lsl (.Var 3) 1)], l)
def assign_DerefBit (c : config) (l dest v1 v2 : Nat) : wordLang.prog × Nat :=
  (list_Seq [.Assign 1 (.Op .Add [real_addr c (adjust_var v1), real_bit_offset c (adjust_var v2)]),
    .Inst (.Mem .Load8 3 (.Addr 1 (Int.ofNat (arch_bytes c.arch_width)))),
    .Assign (adjust_var dest) (ShiftN .Lsl (.Op .And [.Const 1,
      .Shift .Lsr (.Var 3) (.Op .And [.Const 7, ShiftN .Lsr (.Var (adjust_var v2)) 1])]) 1)], l)
def assign_Update (c : config) (l dest v1 v2 v3 : Nat) : wordLang.prog × Nat :=
  (.Seq (.Store (.Op .Add [real_addr c (adjust_var v1), real_offset c (adjust_var v2)]) (adjust_var v3))
    (.Assign (adjust_var dest) Unit), l)
def assign_UpdateThunk (ev : ast.thunk_mode) (c : config) (l dest v1 v2 : Nat) : wordLang.prog × Nat :=
  match ev with
  | .NotEvaluated => (.Seq (.Store (.Op .Add [real_addr c (adjust_var v1),
      .Const (Int.ofNat (arch_bytes c.arch_width))]) (adjust_var v2)) (.Assign (adjust_var dest) Unit), l)
  | .Evaluated => match encode_header c (8 + 6) 1 with
      | none => (GiveUp, l)
      | some header => (list_Seq [.Assign 1 (real_addr c (adjust_var v1)),
          .Assign 3 (.Const (Int.ofNat header)), .Store (.Var 1) 3,
          .Store (.Op .Add [.Var 1, .Const (Int.ofNat (arch_bytes c.arch_width))]) (adjust_var v2),
          .Assign (adjust_var dest) Unit], l)
def assign_UpdateByte (c : config) (l dest v1 v2 v3 : Nat) : wordLang.prog × Nat :=
  (list_Seq [.Assign 1 (.Op .Add [real_addr c (adjust_var v1), real_byte_offset c (adjust_var v2)]),
    .Assign 3 (ShiftN .Lsr (.Var (adjust_var v3)) 1),
    .Inst (.Mem .Store8 3 (.Addr 1 (Int.ofNat (arch_bytes c.arch_width)))),
    .Assign (adjust_var dest) Unit], l)
def assign_UpdateBit (c : config) (l dest v1 v2 v3 : Nat) : wordLang.prog × Nat :=
  (list_Seq [.Assign 1 (.Op .Add [real_addr c (adjust_var v1), real_bit_offset c (adjust_var v2)]),
    .Inst (.Mem .Load8 3 (.Addr 1 (Int.ofNat (arch_bytes c.arch_width)))),
    .Assign 5 (.Op .And [.Const 7, ShiftN .Lsr (.Var (adjust_var v2)) 1]),
    .Assign 7 (.Op .Or [.Op .And [.Var 3, .Op .Xor [.Shift .Lsl (.Const 1) (.Var 5), .Const (-1)]],
      .Shift .Lsl (ShiftN .Lsr (.Var (adjust_var v3)) 1) (.Var 5)]),
    .Inst (.Mem .Store8 7 (.Addr 1 (Int.ofNat (arch_bytes c.arch_width)))),
    .Assign (adjust_var dest) Unit], l)
def assign_ListAppend (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat) : wordLang.prog × Nat :=
  match encode_header c 0 2 with
  | none => (GiveUp, l)
  | some _ => (.MustTerminate (.Call (some ([adjust_var dest], adjust_sets (get_names names), .Skip, secn, l))
      (some Append_location) [adjust_var v2, adjust_var v1] none), l + 1)
def assign_Cons (c : config) (l dest tag : Nat) (args : List Nat) : wordLang.prog × Nat :=
  if args = [] ∧ ¬ backend_common.is_exn_tag tag then
    if tag < 2 ^ arch_width_bits c.arch_width / 4 then
      (.Assign (adjust_var dest) (.Const (Int.ofNat (2 * tag))), l)
    else (GiveUp, l)
  else match encode_header c (4 * tag) args.length with
    | none => (GiveUp, l)
    | some header =>
      (list_Seq [.Assign 1 (.Lookup .NextFree), .Assign 3 (.Const (Int.ofNat header)),
        StoreEach c 1 (3 :: args.map adjust_var) 0,
        .Assign (adjust_var dest) (.Op .Or [ShiftN .Lsl (.Op .Sub [.Var 1, .Lookup .CurrHeap])
          (shift_length c - arch_shift c.arch_width), .Const (get_lowerbits c (ptr_bits c tag args.length))]),
        .Set .NextFree (.Op .Add [.Var 1, .Const (Int.ofNat (arch_bytes c.arch_width * (args.length + 1)))])], l)
def assign_MutCons (c : config) (l dest tag : Nat) (args : List Nat) : wordLang.prog × Nat :=
  match c.gc_kind with | .Generational _ => (GiveUp, l) | _ => assign_Cons c l dest tag args
def assign_ConfigGC {α β : Type} (c : config) (_secn l dest : Nat) (names : Option HOL.num_set) (_v1 : α) (_v2 : β) : wordLang.prog × Nat :=
  (list_Seq [SilentFFI c 3 (adjust_sets (get_names names)), .Assign 1 (.Const 0),
    .Alloc 1 (adjust_sets (get_names names)), SilentFFI c 3 (adjust_sets (get_names names)),
    .Assign (adjust_var dest) (.Const 0)], l)
def AllocVar (c : config) (limit : Nat) (names : HOL.num_set) : wordLang.prog :=
  list_Seq [.Assign 1 (ShiftN .Lsr (.Var 1) 1),
    .If .Lower 1 (.Imm (Int.ofNat limit))
      (.Assign 1 (ShiftN .Lsl (.Op .Add [.Var 1, .Const 1]) (arch_shift c.arch_width)))
      (.Assign 1 (.Const (-1))),
    .Assign 3 (.Op .Sub [.Lookup .TriggerGC, .Lookup .NextFree]),
    .If .Lower 3 (.Reg 1)
      (list_Seq [SilentFFI c 3 ((adjust_sets names).1, sptree.insert 1 () (adjust_sets names).2),
        .Alloc 1 (adjust_sets names), SilentFFI c 3 (adjust_sets names)]) .Skip]

/- HOL4: Definition Maxout_bits_code_def:
  Maxout_bits_code rep_len k dest n =
    If Lower n (Imm (&(2 ** rep_len - 1)))
      (Assign dest (Op Or [Var dest; ShiftN Lsl (Var n) k]))
      (Assign dest (Op Or [Var dest; Const (all_ones (k + rep_len) k)]))
         :wordLang$prog
End -/
def Maxout_bits_code (rep_len k dest n : Nat) : wordLang.prog :=
  .If .Lower n (.Imm (Int.ofNat (2 ^ rep_len - 1)))
    (.Assign dest (.Op .Or [.Var dest, ShiftN .Lsl (.Var n) k]))
    (.Assign dest (.Op .Or [.Var dest, .Const (all_ones (k + rep_len) k)]))

def Make_ptr_bits_code (c : config) (tag len dest : Nat) : wordLang.prog :=
  list_Seq [.Assign dest (.Op .Or [.Const 1, ShiftN .Lsl (.Op .Sub [.Lookup .NextFree, .Lookup .CurrHeap])
      (shift_length c - arch_shift c.arch_width)]),
    Maxout_bits_code c.tag_bits (1 + c.len_bits) dest tag,
    Maxout_bits_code c.len_bits 1 dest len]
mutual
def assign_Build (c : config) (_secn l dest : Nat) (_names : Option HOL.num_set) (ps : List closLang.const_part) : wordLang.prog × Nat :=
  match const_parts_to_words c ps with
  | none => (GiveUp,l)
  | some (w,ws) => (list_Seq [.Assign 1 (.Lookup .NextFree),
      .Assign 3 (ShiftN .Lsl (.Op .Sub [.Var 1,.Lookup .CurrHeap]) (shift_length c-arch_shift c.arch_width)),
      StoreAnyConsts (adjust_var dest) 1 3 ws w], l)
def assign_ConsExtend (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (tag : Nat) (args : List Nat) : wordLang.prog × Nat :=
  match args with
  | old :: start :: len :: tot :: rest =>
      match encode_header c (4 * tag) 0 with
      | none => (GiveUp, l)
      | some header =>
          let limit := min (2^c.len_size) (2^arch_width_bits c.arch_width / 16)
          let h := ShiftN .Lsl (.Var (adjust_var tot))
            (arch_width_bits c.arch_width - c.len_size - 1)
          (list_Seq [BignumHalt (adjust_var tot), .Assign 1 (.Var (adjust_var tot)),
            AllocVar c limit (sptree.list_insert args (get_names names)), .Assign 1 (.Lookup .NextFree),
            .Assign 5 (.Op .Or [h, .Const (Int.ofNat header)]),
            .Assign 7 (ShiftN .Lsr (.Var (adjust_var tot)) 1),
            .Assign 9 (.Const (Int.ofNat tag)),
            StoreEach c 1 (5 :: rest.map adjust_var) 0,
            Make_ptr_bits_code c 9 7 3,
            .Set .NextFree (.Op .Add [.Var 1, .Const (Int.ofNat (arch_bytes c.arch_width)),
              ShiftN .Lsl (.Var 7) (arch_shift c.arch_width)]),
            .Assign 15 (.Var (adjust_var len)),
            .Assign 13 (.Op .Add [.Var 1, .Const (Int.ofNat (arch_bytes c.arch_width * (rest.length + 1)))]),
            .Assign 11 (.Op .Add [real_addr c (adjust_var old), .Const (Int.ofNat (arch_bytes c.arch_width)),
              ShiftVar (arch_width_bits c.arch_width) .Lsl (adjust_var start) (arch_shift c.arch_width - 1)]),
            .If .Test 15 (.Reg 15) (.Assign (adjust_var dest) (.Var 3))
              (list_Seq [.MustTerminate (.Call (some ([adjust_var dest], adjust_sets (get_names names), .Skip, secn, l))
                (some MemCopy_location) [15,11,13,3] none)])], l + 1)
  | _ => (Skip, l)
def assign_Ref (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (args : List Nat) : wordLang.prog × Nat :=
  match encode_header c 2 args.length with
  | none => (GiveUp, l)
  | some header =>
      (list_Seq [.Set .TriggerGC (.Op .Sub [.Lookup .TriggerGC,
          .Const (Int.ofNat (arch_bytes c.arch_width * (args.length + 1)))]),
        .Assign 1 (.Op .Sub [.Lookup .EndOfHeap,
          .Const (Int.ofNat (arch_bytes c.arch_width * (args.length + 1)))]),
        .Set .EndOfHeap (.Var 1), .Assign 3 (.Const (Int.ofNat header)),
        StoreEach c 1 (3 :: args.map adjust_var) 0,
        .Assign (adjust_var dest) (.Op .Or [ShiftN .Lsl (.Op .Sub [.Var 1, .Lookup .CurrHeap])
          (shift_length c - arch_shift c.arch_width), .Const 1])], l)
def assign_AllocThunk (ev : ast.thunk_mode) (c : config) (_secn l dest : Nat) (_names : Option HOL.num_set) (arg : Nat) : wordLang.prog × Nat :=
  let tag := match ev with | .Evaluated => 8 + 6 | .NotEvaluated => 0 + 6
  match encode_header c tag 1 with
  | none => (GiveUp, l)
  | some header =>
      (list_Seq [.Set .TriggerGC (.Op .Sub [.Lookup .TriggerGC, .Const (Int.ofNat (2 * arch_bytes c.arch_width))]),
        .Assign 1 (.Op .Sub [.Lookup .EndOfHeap, .Const (Int.ofNat (2 * arch_bytes c.arch_width))]),
        .Set .EndOfHeap (.Var 1), .Assign 3 (.Const (Int.ofNat header)),
        StoreEach c 1 [3, adjust_var arg] 0,
        .Assign (adjust_var dest) (.Op .Or [ShiftN .Lsl (.Op .Sub [.Var 1, .Lookup .CurrHeap])
          (shift_length c - arch_shift c.arch_width), .Const 1])], l)
def assign_RefByte (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (immutable : Prop) (v1 v2 : Nat) : wordLang.prog × Nat :=
  (.Seq (.Assign 1 (.Const (if immutable then 0 else 16)))
    (.MustTerminate (.Call (some ([adjust_var dest], adjust_sets (get_names names), .Skip, secn, l))
      (some RefByte_location) [adjust_var v1, adjust_var v2, 1] none)), l + 1)
def assign_ScanByte (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (neq : Prop)
    (start finish needle array : Nat) : wordLang.prog × Nat :=
  (.If .Lower (adjust_var start) (.Reg (adjust_var finish))
    (list_Seq [.Assign 1 (ShiftN .Lsr (.Var (adjust_var needle)) 1),
      .Assign 3 (real_addr c (adjust_var array)),
      .Assign 3 (.Op .Add [.Var 3, .Const (Int.ofNat (arch_bytes c.arch_width)), ShiftN .Lsr (.Var (adjust_var start)) 1]),
      .Assign 5 (ShiftN .Lsr (.Op .Sub [.Var (adjust_var finish), .Var (adjust_var start)]) 1),
      .Assign 7 (.Var (adjust_var start)),
      .MustTerminate (.Call (some ([adjust_var dest], adjust_sets (get_names names), .Skip, secn, l))
        (some (if neq then ScanNeq_location else ScanEq_location)) [1,3,5,7] none)])
    (.Assign (adjust_var dest) (.Var (adjust_var finish))), l + 1)
def assign_XorByte (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat) : wordLang.prog × Nat :=
  (list_Seq [.Assign 1 (real_addr c (adjust_var v1)), .Assign 3 (real_addr c (adjust_var v2)),
    .Assign 5 (if arch_width_bits c.arch_width - c.len_size = 0 then .Load (.Var 3)
      else ShiftN .Lsr (.Load (.Var 3)) (arch_width_bits c.arch_width - c.len_size)),
    .Assign 1 (.Op .Add [.Var 1, .Const (Int.ofNat (arch_bytes c.arch_width))]),
    .Assign 3 (.Op .Add [.Var 3, .Const (Int.ofNat (arch_bytes c.arch_width))]),
    .MustTerminate (.Call (some ([adjust_var dest], adjust_sets (get_names names), .Skip, secn, l))
      (some XorLoop_location) [1,3,5] none)], l + 1)
def assign_StringCmp (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (b : Prop) (cmp : ast.opb) (v1 v2 : Nat) : wordLang.prog × Nat :=
  let k := arch_width_bits c.arch_width - c.len_size - arch_shift c.arch_width
  (list_Seq [.Assign 1 (real_addr c (adjust_var v1)), .Assign 3 (real_addr c (adjust_var v2)),
    .Assign 5 (ShiftN .Lsr (.Load (.Var 1)) k), .Assign 7 (ShiftN .Lsr (.Load (.Var 3)) k),
    (if b then .If .Equal 5 (.Reg 7)
      (list_Seq [.Assign 11 (.Op .Add [.Var 1, .Const (Int.ofNat (arch_bytes c.arch_width))]),
        .Assign 13 (.Op .Add [.Var 3, .Const (Int.ofNat (arch_bytes c.arch_width))]),
        .MustTerminate (.Call (some ([5,7], adjust_sets (get_names names), .Skip, secn, l))
          (some StringCmpLoop_location) [11,13,7,7,7] none)]) .Skip
    else list_Seq [.Assign 11 (.Op .Add [.Var 1, .Const (Int.ofNat (arch_bytes c.arch_width))]),
      .Assign 13 (.Op .Add [.Var 3, .Const (Int.ofNat (arch_bytes c.arch_width))]), .Assign 9 (.Var 5),
      .If .Lower 7 (.Reg 5) (.Assign 9 (.Var 7)) .Skip,
      .MustTerminate (.Call (some ([5,7], adjust_sets (get_names names), .Skip, secn, l))
        (some StringCmpLoop_location) [11,13,9,5,7] none)]),
    AssignCmp (adjust_var dest) cmp 5 7], l + 1)
def assign_CopyByte (_c : config) (secn l dest : Nat) (names : Option HOL.num_set) (args : List Nat) : wordLang.prog × Nat :=
  match args with
  | [v1,v2,v3,v4,v5] => (.MustTerminate (.Call (some ([adjust_var dest], adjust_sets (get_names names), .Skip, secn, l)) (some ByteCopy_location) (args.map adjust_var) none), l+1)
  | [v1,v2,v3] => (.MustTerminate (.Call (some ([adjust_var dest], adjust_sets (get_names names), .Skip, secn, l)) (some ByteCopyNew_location) (args.map adjust_var) none), l+1)
  | _ => (Skip,l)
/- HOL4: assign_CopyWord c secn l dest names [src;off;len;dst;dstoff] = ... /\
   assign_CopyWord c secn l dest names [src;off;len] = ... -/
def assign_CopyWord (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (args : List Nat) : wordLang.prog × Nat :=
  match args with
  | [src,off,len,dst,dstoff] =>
      (list_Seq [.Assign 1 (.Op .Add [real_addr c (adjust_var src), real_offset c (adjust_var off)]),
        .Assign 3 (.Op .Add [real_addr c (adjust_var dst), real_offset c (adjust_var dstoff)]),
        .Assign 5 Unit, .MustTerminate (.Call (some ([adjust_var dest], adjust_sets (get_names names), .Skip, secn, l))
          (some WordCopy_location) [adjust_var len,1,3,5] none)], l+1)
  | [src,off,len] =>
      match encode_header c 0 0 with
      | none => (GiveUp,l)
      | some header =>
          let limit := min (2^c.len_size) (2^arch_width_bits c.arch_width / 16)
          (list_Seq [.If .Equal (adjust_var len) (.Imm 0) (.Assign (adjust_var dest) (.Const 0))
              (list_Seq [BignumHalt (adjust_var len), .Assign 1 (.Var (adjust_var len)),
                AllocVar c limit (sptree.list_insert args (get_names names)), .Assign 1 (.Lookup .NextFree),
                .Assign 5 (.Op .Or [.Const (Int.ofNat header),
                  ShiftN .Lsl (.Var (adjust_var len)) (arch_width_bits c.arch_width - c.len_size - 1)]),
                .Store (.Var 1) 5, .Assign 7 (ShiftN .Lsr (.Var (adjust_var len)) 1),
                .Assign 9 (.Const 0), Make_ptr_bits_code c 9 7 3,
                .Assign 13 (.Op .Add [.Var 1, .Const (Int.ofNat (arch_bytes c.arch_width))]),
                .Set .NextFree (.Op .Add [.Var 13, ShiftN .Lsl (.Var 7) (arch_shift c.arch_width)]),
                .Assign 11 (.Op .Add [real_addr c (adjust_var src), real_offset c (adjust_var off)]),
                .MustTerminate (.Call (some ([adjust_var dest], adjust_sets (get_names names), .Skip, secn, l))
                  (some WordCopy_location) [adjust_var len,11,13,3] none)])], l+1)
  | _ => (Skip,l)
def assign_RefArray (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat) : wordLang.prog × Nat :=
  (list_Seq [BignumHalt (adjust_var v1), .Move 0 [(1,adjust_var v1)],
    AllocVar c (min (2^c.len_size) (2^arch_width_bits c.arch_width / 16)) (sptree.list_insert [v1,v2] (get_names names)),
    .MustTerminate (.Call (some ([adjust_var dest], adjust_sets (get_names names), .Skip, secn, l))
      (some RefArray_location) [adjust_var v1, adjust_var v2] none)], l+1)
def assign_FromList (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (tag v1 v2 : Nat) : wordLang.prog × Nat :=
  if encode_header c (4*tag) 0 |>.isNone then (GiveUp,l)
  else (.MustTerminate (list_Seq [.Assign 1 (.Const (Int.ofNat (16*tag))),
    .Call (some ([adjust_var dest], adjust_sets (get_names names), .Skip, secn, l))
      (some FromList_location) [adjust_var v1,adjust_var v2,1] none]), l+1)
def assign_BoolTest (l dest : Nat) (_test : ast.test) (v1 v2 : Nat) : wordLang.prog × Nat :=
  (.If .Equal (adjust_var v1) (.Reg (adjust_var v2))
    (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0)), l)
def assign_PtrEq (l dest v1 v2 : Nat) : wordLang.prog × Nat :=
  (.PtrEq (adjust_var dest) (adjust_var v1) (adjust_var v2) 2 0, l)
def assign_IsSmallnum (aw : asm.arch_width) (allow_neg : Prop) (l dest v : Nat) : wordLang.prog × Nat :=
  ((if allow_neg then wordLang.If .Test (adjust_var v) (.Imm 1)
      (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0))
    else wordLang.Seq (.Assign 1 (ShiftN .Ror (.Var (adjust_var v)) (arch_width_bits aw - 1)))
      (wordLang.If .Test 1 (.Imm 3) (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0)))), l)
def assign_BoolNot (l dest v1 : Nat) : wordLang.prog × Nat :=
  (.Assign (adjust_var dest) (.Op .Xor [.Var (adjust_var v1), .Const 2]), l)
def assign_WordTest (l dest : Nat) (test : ast.test) (v1 v2 : Nat) : wordLang.prog × Nat :=
  (match test with
   | .Equal => .If .Equal (adjust_var v1) (.Reg (adjust_var v2))
       (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0))
   | .Compare .Lt => .If .Lower (adjust_var v1) (.Reg (adjust_var v2))
       (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0))
   | .Compare .Leq => .If .NotLower (adjust_var v2) (.Reg (adjust_var v1))
       (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0))
   | _ => .Skip, l)
def assign_BoundsCheckByte (c : config) (_secn l dest : Nat) (_names : Option HOL.num_set) (leq : Prop) (v1 v2 : Nat) : wordLang.prog × Nat :=
  let h := .Load (real_addr c (adjust_var v1))
  (list_Seq [.Assign 1 (.Op .Sub [ShiftN .Lsr h (arch_width_bits c.arch_width - c.len_size - arch_shift c.arch_width), .Const (Int.ofNat (arch_bytes c.arch_width))]),
    .Assign 3 (ShiftVar (arch_width_bits c.arch_width) .Ror (adjust_var v2) 1),
    (if leq then wordLang.If .NotLower 1 (.Reg 3) else wordLang.If .Lower 3 (.Reg 1))
      (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0))], l)
def assign_BoundsCheckBit (c : config) (_secn l dest : Nat) (_names : Option HOL.num_set) (v1 v2 : Nat) : wordLang.prog × Nat :=
  (list_Seq [.Assign 1 (ShiftN .Lsl (.Op .Sub [ShiftN .Lsr (.Load (real_addr c (adjust_var v1)))
      (arch_width_bits c.arch_width - c.len_size - arch_shift c.arch_width), .Const (Int.ofNat (arch_bytes c.arch_width))]) 3),
    .Assign 3 (ShiftVar (arch_width_bits c.arch_width) .Ror (adjust_var v2) 1),
    .If .Lower 3 (.Reg 1) (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0))], l)
def assign_BoundsCheckArray (c : config) (_secn l dest : Nat) (_names : Option HOL.num_set) (v1 v2 : Nat) : wordLang.prog × Nat :=
  (list_Seq [.Assign 1 (ShiftN .Lsr (.Load (real_addr c (adjust_var v1))) (arch_width_bits c.arch_width - c.len_size)),
    .Assign 3 (ShiftVar (arch_width_bits c.arch_width) .Ror (adjust_var v2) 1),
    .If .Lower 3 (.Reg 1) (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0))], l)
def assign_BoundsCheckBlock (c : config) (_secn l dest : Nat) (_names : Option HOL.num_set) (v1 v2 : Nat) : wordLang.prog × Nat :=
  (list_Seq [.If .Test (adjust_var v1) (.Imm 1) (.Assign 1 (.Const 0))
      (.Assign 1 (ShiftN .Lsr (.Load (real_addr c (adjust_var v1))) (arch_width_bits c.arch_width - c.len_size))),
    .Assign 3 (ShiftVar (arch_width_bits c.arch_width) .Ror (adjust_var v2) 1),
    .If .Lower 3 (.Reg 1) (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0))], l)
def assign_Equal (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat) : wordLang.prog × Nat :=
  (list_Seq [.Assign 1 (.Var (adjust_var v1)), .Assign 3 (.Var (adjust_var v2)),
    .Assign 5 (.Op .And [.Var 1,.Var 3]),
    .If .Test 5 (.Imm 1) .Skip
      (.If .Equal 1 (.Reg 3) .Skip
        (.Seq (.MustTerminate (.Call (some ([1], adjust_sets (get_names names), .Skip, secn, l))
          (some Equal_location) [1,3] none)) (.Assign 3 (.Const 1)))),
    .If .Equal 1 (.Reg 3) (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0))], l+1)
def assign_PolyCompare (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat) : wordLang.prog × Nat :=
  (list_Seq [.MustTerminate (.Call (some ([1], adjust_sets (get_names names), .Skip, secn, l))
      (some Equal_location) [adjust_var v1,adjust_var v2] none),
    .Assign (adjust_var dest) (ShiftN .Lsl (.Op .Sub [.Var 1,.Const 1]) 1)], l+1)
def assign_Less (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat) : wordLang.prog × Nat :=
  (list_Seq [.Assign 1 (.Var (adjust_var v1)), .Assign 3 (.Var (adjust_var v2)),
    .Assign 5 (.Op .Or [.Var 1,.Var 3]), .If .Test 5 (.Imm 1) .Skip
      (.Seq (.MustTerminate (.Call (some ([1], adjust_sets (get_names names), .Skip, secn, l))
        (some Compare_location) [1,3] none)) (.Assign 3 (.Const 1))),
    .If .Less 1 (.Reg 3) (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0))], l+1)
def assign_LessEq (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat) : wordLang.prog × Nat :=
  (list_Seq [.Assign 1 (.Var (adjust_var v1)), .Assign 3 (.Var (adjust_var v2)),
    .Assign 5 (.Op .Or [.Var 1,.Var 3]), .If .Test 5 (.Imm 1) .Skip
      (.Seq (.MustTerminate (.Call (some ([1], adjust_sets (get_names names), .Skip, secn, l))
        (some Compare_location) [1,3] none)) (.Assign 3 (.Const 1))),
    .If .NotLess 3 (.Reg 1) (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0))], l+1)
def assign_LengthBlock (c : config) (_secn l dest : Nat) (_names : Option HOL.num_set) (v1 : Nat) : wordLang.prog × Nat :=
  (.If .Test (adjust_var v1) (.Imm 1) (.Assign (adjust_var dest) (.Const 0))
    (.Assign (adjust_var dest) (ShiftN .Lsl (ShiftN .Lsr (.Load (real_addr c (adjust_var v1)))
      (arch_width_bits c.arch_width - c.len_size)) 1)), l)
def assign_Length (c : config) (_secn l dest : Nat) (_names : Option HOL.num_set) (v1 : Nat) : wordLang.prog × Nat :=
  (.Assign (adjust_var dest) (ShiftN .Lsl (ShiftN .Lsr (.Load (real_addr c (adjust_var v1)))
      (arch_width_bits c.arch_width - c.len_size)) 1), l)
def assign_LengthByte (c : config) (_secn l dest : Nat) (_names : Option HOL.num_set) (v1 : Nat) : wordLang.prog × Nat :=
  let fakelen := ShiftN .Lsr (.Load (real_addr c (adjust_var v1)))
    (arch_width_bits c.arch_width - arch_shift c.arch_width - c.len_size)
  (.Assign (adjust_var dest) (ShiftN .Lsl (.Op .Sub [fakelen, .Const (Int.ofNat (arch_bytes c.arch_width))]) 1), l)
def assign_TagLenEq (c : config) (_secn l dest : Nat) (_names : Option HOL.num_set) (tag len v1 : Nat) : wordLang.prog × Nat :=
  if len = 0 ∧ ¬ backend_common.is_exn_tag tag then
    if tag < 2^arch_width_bits c.arch_width / 4 then
      (.If .Equal (adjust_var v1) (.Imm (Int.ofNat (2*tag))) (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0)), l)
    else (.Assign (adjust_var dest) (.Const 0), l)
  else if tag < 2^c.tag_bits - 1 ∧ len < 2^c.len_bits - 1 then
    (.Seq (.Assign 1 (.Op .And [.Var (adjust_var v1), .Const (all_ones (small_shift_length c) 0)]))
      (.If .Equal 1 (.Imm (int_or (ptr_bits c tag len) 1)) (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0))), l)
  else match encode_header c (4*tag) len with
    | none => (.Assign (adjust_var dest) (.Const 0), l)
    | some h => (list_Seq [.Assign 1 (.Const 0), .If .Test (adjust_var v1) (.Imm 1) .Skip
        (.Assign 1 (.Load (real_addr c (adjust_var v1)))),
      .If .Equal 1 (.Imm (Int.ofNat h)) (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0))], l)
def assign_LenEq (c : config) (_secn l dest : Nat) (_names : Option HOL.num_set) (len v1 : Nat) : wordLang.prog × Nat :=
  if len = 0 then
    (list_Seq [.Assign 1 (.Const 0), .If .Test (adjust_var v1) (.Imm 1) .Skip
      (.Assign 1 (ShiftN .Lsr (.Load (real_addr c (adjust_var v1))) (arch_width_bits c.arch_width - c.len_size))),
      .If .Equal 1 (.Imm 0) (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0))], l)
  else if len < 2^c.len_bits - 1 then
    (.Seq (.Assign 1 (.Op .And [.Var (adjust_var v1), .Const (all_ones (c.len_bits+1) 0)]))
      (.If .Equal 1 (.Imm (int_or (ptr_bits c 0 len) 1)) (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0))), l)
  else if len < 2^arch_width_bits c.arch_width then
    (list_Seq [.Assign 1 (.Const 0), .If .Test (adjust_var v1) (.Imm 1) .Skip
      (.Assign 1 (ShiftN .Lsr (.Load (real_addr c (adjust_var v1))) (arch_width_bits c.arch_width-c.len_size))),
      .If .Equal 1 (.Imm (Int.ofNat len)) (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0))], l)
  else (.Assign (adjust_var dest) (.Const 0), l)
def assign_TagEq (c : config) (_secn l dest : Nat) (_names : Option HOL.num_set) (tag v1 : Nat) : wordLang.prog × Nat :=
  if tag < 2^arch_width_bits c.arch_width / 4 then
    (list_Seq [.Assign 1 (.Var (adjust_var v1)), .If .Test (adjust_var v1) (.Imm 1) .Skip
      (.Assign 1 (ShiftN .Lsr (.Op .And [.Load (real_addr c (adjust_var v1)), .Const (tag_mask c)]) 3)),
      .If .Equal 1 (.Imm (Int.ofNat (2*tag))) (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0))], l)
  else (.Assign (adjust_var dest) (.Const 0), l)
def ShiftW8 (bits : Nat) (sh : ast.shift) (e k : wordLang.exp) : wordLang.exp :=
  match sh with
  | .Lsl => ShiftN .Lsr (.Shift .Lsl (ShiftN .Lsl e (bits-9)) k) (bits-9)
  | .Lsr => ShiftN .Lsl (.Shift .Lsr (ShiftN .Lsr e 1) k) 1
  | .Asr => ShiftN .Lsl (ShiftN .Lsr (.Shift .Asr (ShiftN .Lsl e (bits-9)) k) (bits-8)) 1
  | .Ror => .Op .Or [ShiftN .Lsl (.Shift .Lsr (ShiftN .Lsr e 1) k) 1,
      ShiftN .Lsr (.Shift .Lsl (ShiftN .Lsl e (bits-9)) (.Op .Sub [.Const 8,k])) (bits-9)]
def assign_Add (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat) : wordLang.prog × Nat :=
  (list_Seq [.Inst (.Arith (.AddOverflow 1 (adjust_var v1) (adjust_var v2) 3)),
    .Assign 3 (.Op .Or [.Var 3,.Var (adjust_var v1),.Var (adjust_var v2)]),
    .If .Test 3 (.Imm 1) .Skip (.MustTerminate (.Call (some ([1],adjust_sets (get_names names),.Skip,secn,l)) (some Add_location) [adjust_var v1,adjust_var v2] none)),
    .Move 2 [(adjust_var dest,1)]], l+1)
def assign_Sub (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat) : wordLang.prog × Nat :=
  (list_Seq [.Inst (.Arith (.SubOverflow 1 (adjust_var v1) (adjust_var v2) 3)),
    .Assign 3 (.Op .Or [.Var 3,.Var (adjust_var v1),.Var (adjust_var v2)]),
    .If .Test 3 (.Imm 1) .Skip (.MustTerminate (.Call (some ([1],adjust_sets (get_names names),.Skip,secn,l)) (some Sub_location) [adjust_var v1,adjust_var v2] none)),
    .Move 2 [(adjust_var dest,1)]], l+1)
def assign_Mult (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat) : wordLang.prog × Nat :=
  ((if c.has_imul then list_Seq [.Assign 1 (ShiftVar (arch_width_bits c.arch_width) .Asr (adjust_var v1) 1),
      .Inst (.Arith (.IMul 1 1 (adjust_var v2) 3)), .Assign 3 (.Op .Or [.Var 3,.Var (adjust_var v1),.Var (adjust_var v2)]),
      .If .Test 3 (.Imm 1) .Skip (.MustTerminate (.Call (some ([1],adjust_sets (get_names names),.Skip,secn,l)) (some Mul_location) [adjust_var v1,adjust_var v2] none)),
      .Move 2 [(adjust_var dest,1)]]
    else list_Seq [.Assign 1 (.Var (adjust_var v1)), .Inst (.Arith (.LongMul 3 1 1 (adjust_var v2))),
      .Assign 3 (.Op .Or [.Var 3,.Op .And [.Const 1,.Op .Or [.Var (adjust_var v1),.Var (adjust_var v2)]]]),
      .Assign 1 (ShiftVar (arch_width_bits c.arch_width) .Lsr 1 1), .If .Equal 3 (.Imm 0) .Skip
        (.MustTerminate (.Call (some ([1],adjust_sets (get_names names),.Skip,secn,l)) (some Mul_location) [adjust_var v1,adjust_var v2] none)),
      .Move 2 [(adjust_var dest,1)]]), l+1)
/- HOL4: assign_Div c secn l dest names v1 v2 = ... -/
def assign_Div (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat) : wordLang.prog × Nat :=
  let signed := list_Seq [SmallDivMod False v1 v2,
    .Assign 5 (ShiftVar (arch_width_bits c.arch_width) .Lsr 1 (arch_width_bits c.arch_width - 2)),
    .If .Equal 5 (.Imm 1)
      (.MustTerminate (.Call (some ([1], adjust_sets (get_names names), .Skip, secn, l+1))
        (some Div_location) [adjust_var v1, adjust_var v2] none))
      (.Assign 1 (ShiftVar (arch_width_bits c.arch_width) .Lsl 1 1))]
  if c.has_idiv then
    (list_Seq [.Assign 1 (.Op .Or [.Var (adjust_var v1), .Var (adjust_var v2)]),
      .If .Test 1 (.Imm 1)
        (if c.has_div ∨ c.has_longdiv then
          .If .Less 1 (.Imm 0) signed
            (list_Seq [if c.has_div then .Inst (.Arith (.Div 1 (adjust_var v1) (adjust_var v2)))
              else list_Seq [.Assign 1 (.Const 0), .Inst (.Arith (.LongDiv 1 3 1 (adjust_var v1) (adjust_var v2)))],
              .Assign 1 (ShiftVar (arch_width_bits c.arch_width) .Lsl 1 1)])
          else signed)
        (.MustTerminate (.Call (some ([1], adjust_sets (get_names names), .Skip, secn, l))
          (some Div_location) [adjust_var v1, adjust_var v2] none)),
      .Move 2 [(adjust_var dest,1)]], l+2)
  else
    (list_Seq [.Assign 1 (.Op .Or [.Var (adjust_var v1), .Var (adjust_var v2)]),
      .Assign 1 (.Op .Or [.Var 1, ShiftVar (arch_width_bits c.arch_width) .Lsr 1 (arch_width_bits c.arch_width - 1)]),
      .If .Test 1 (.Imm 1)
        (SmallnumDivCall False secn (l+1) dest names v1 v2)
        (list_Seq [.MustTerminate (.Call (some ([1], adjust_sets (get_names names), .Skip, secn, l))
            (some Div_location) [adjust_var v1, adjust_var v2] none), .Move 2 [(adjust_var dest,1)]])], l+2)

/- HOL4: assign_Mod c secn l dest names v1 v2 = ... -/
def assign_Mod (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat) : wordLang.prog × Nat :=
  if c.has_idiv then
    (list_Seq [.Assign 1 (.Op .Or [.Var (adjust_var v1), .Var (adjust_var v2)]),
      .If .Test 1 (.Imm 1)
        (list_Seq [if c.has_longdiv then
            .If .Less 1 (.Imm 0) (SmallDivMod True v1 v2)
              (list_Seq [.Assign 1 (.Const 0), .Inst (.Arith (.LongDiv 1 3 1 (adjust_var v1) (adjust_var v2)))])
          else SmallDivMod True v1 v2,
          .Move 2 [(adjust_var dest,3)]])
        (list_Seq [.MustTerminate (.Call (some ([1], adjust_sets (get_names names), .Skip, secn, l))
            (some Mod_location) [adjust_var v1, adjust_var v2] none), .Move 2 [(adjust_var dest,1)]])], l+2)
  else
    (list_Seq [.Assign 1 (.Op .Or [.Var (adjust_var v1), .Var (adjust_var v2)]),
      .Assign 1 (.Op .Or [.Var 1, ShiftVar (arch_width_bits c.arch_width) .Lsr 1 (arch_width_bits c.arch_width - 1)]),
      .If .Test 1 (.Imm 1)
        (SmallnumDivCall True secn (l+1) dest names v1 v2)
        (list_Seq [.MustTerminate (.Call (some ([1], adjust_sets (get_names names), .Skip, secn, l))
            (some Mod_location) [adjust_var v1, adjust_var v2] none), .Move 2 [(adjust_var dest,1)]])], l+2)
def assign_WordOpW8 (opw : backend_common.opw) (c : config) (_secn l dest : Nat) (_names : Option HOL.num_set) (v1 v2 : Nat) : wordLang.prog × Nat :=
  (.Assign (adjust_var dest) (match lookup_word_op opw with
    | .Bitwise op => .Op op [.Var (adjust_var v1),.Var (adjust_var v2)]
    | .Carried op => let k := arch_width_bits c.arch_width - 9
      ShiftN .Lsr (ShiftN .Lsl (.Op op [.Var (adjust_var v1),.Var (adjust_var v2)]) k) k), l)
def assign_WordOpW64 (opw : backend_common.opw) (c : config) (_secn l dest : Nat) (_names : Option HOL.num_set) (v1 v2 : Nat) : wordLang.prog × Nat :=
  if arch_width_bits c.arch_width = 64 then
    match encode_header c word64_tag 1 with
    | none => (GiveUp,l)
    | some h => (.Seq (.Assign 3 (.Op (match opw with | .Andw => .And | .Orw => .Or | .Xor => .Xor | .Add => .Add | .Sub => .Sub)
        [.Load (.Op .Add [real_addr c (adjust_var v1),.Const (Int.ofNat (arch_bytes c.arch_width))]),
         .Load (.Op .Add [real_addr c (adjust_var v2),.Const (Int.ofNat (arch_bytes c.arch_width))])]))
        (WriteWord64 c h dest 3), l)
  else match encode_header c word64_tag 2 with
    | none => (GiveUp,l)
    | some h => (list_Seq [.Assign 15 (real_addr c (adjust_var v1)),.Assign 17 (real_addr c (adjust_var v2)),
      .Assign 11 (.Load (.Op .Add [.Var 15,.Const (Int.ofNat (arch_bytes c.arch_width))])),
      .Assign 13 (.Load (.Op .Add [.Var 15,.Const (Int.ofNat (2*arch_bytes c.arch_width))])),
      .Assign 21 (.Load (.Op .Add [.Var 17,.Const (Int.ofNat (arch_bytes c.arch_width))])),
      .Assign 23 (.Load (.Op .Add [.Var 17,.Const (Int.ofNat (2*arch_bytes c.arch_width))])),
      WordOp64_on_32 opw, WriteWord64_on_32 c h dest 33 31], l)
/- HOL4:
  assign_WordShiftW8 sh n c secn l dest names v1 =
    (Assign (adjust_var dest)
      (case sh of
       | Lsl => ShiftN Lsr
           (ShiftN Lsl (Var (adjust_var v1)) (arch_width_bits c.arch_width - 9 + MIN n 8))
           (arch_width_bits c.arch_width - 9)
       | Lsr => ShiftN Lsl
           (ShiftN Lsr (Var (adjust_var v1)) (MIN n 8 + 1)) 1
       | Asr => ShiftN Lsl
           (ShiftN Lsr
             (ShiftN Asr
               (ShiftN Lsl (Var (adjust_var v1)) (arch_width_bits c.arch_width - 9))
               (MIN n 8))
             (arch_width_bits c.arch_width - 8)) 1
       | Ror =>
           let n = n MOD 8 in
           Op Or
             [ShiftN Lsl (ShiftVar (arch_width_bits c.arch_width) Lsr (adjust_var v1) (n + 1)) 1;
              ShiftN Lsr
                (ShiftVar (arch_width_bits c.arch_width) Lsl (adjust_var v1)
                  (arch_width_bits c.arch_width - 1 - n))
                (arch_width_bits c.arch_width - 9)]),l)
-/
def assign_WordShiftW8 (sh : ast.shift) (n : Nat) (c : config) (_secn l dest : Nat) (_names : Option HOL.num_set) (v1 : Nat) : wordLang.prog × Nat :=
  let bits := arch_width_bits c.arch_width
  (.Assign (adjust_var dest) (match sh with
    | .Lsl => ShiftN .Lsr
        (ShiftN .Lsl (.Var (adjust_var v1)) (bits - 9 + min n 8)) (bits - 9)
    | .Lsr => ShiftN .Lsl
        (ShiftN .Lsr (.Var (adjust_var v1)) (min n 8 + 1)) 1
    | .Asr => ShiftN .Lsl
        (ShiftN .Lsr
          (ShiftN .Asr (ShiftN .Lsl (.Var (adjust_var v1)) (bits - 9)) (min n 8))
          (bits - 8)) 1
    | .Ror =>
        let k := n % 8
        .Op .Or [
          ShiftN .Lsl (ShiftVar bits .Lsr (adjust_var v1) (k + 1)) 1,
          ShiftN .Lsr (ShiftVar bits .Lsl (adjust_var v1) (bits - 1 - k)) (bits - 9)]), l)
def assign_WordShiftW64 (sh : ast.shift) (n : Nat) (c : config) (_secn l dest : Nat) (_names : Option HOL.num_set) (v1 : Nat) : wordLang.prog × Nat :=
  let len := if arch_width_bits c.arch_width < 64 then 2 else 1
  match encode_header c word64_tag len with
  | none => (GiveUp,l)
  | some h => (if len = 1 then list_Seq [LoadWord64 c 3 (adjust_var v1),.Assign 3 (ShiftVar (arch_width_bits c.arch_width) sh 3 n),WriteWord64 c h dest 3]
      else list_Seq [.Assign 15 (real_addr c (adjust_var v1)),.Assign 11 (.Load (.Op .Add [.Var 15,.Const (Int.ofNat (arch_bytes c.arch_width))])),
        .Assign 13 (.Load (.Op .Add [.Var 15,.Const (Int.ofNat (2*arch_bytes c.arch_width))])),WordShift64_on_32 sh n,WriteWord64_on_32 c h dest 33 31], l)
def assign_WordShiftVarW8 (sh : ast.shift) (c : config) (_secn l dest : Nat) (_names : Option HOL.num_set) (v1 v2 : Nat) : wordLang.prog × Nat :=
  (list_Seq [.Assign 1 (ShiftN .Lsr (.Var (adjust_var v2)) 1),
    (if sh = .Ror then .Assign 1 (.Op .And [.Var 1,.Const 7]) else .If .Lower 1 (.Imm 8) .Skip (.Assign 1 (.Const 8))),
    .Assign (adjust_var dest) (ShiftW8 (arch_width_bits c.arch_width) sh (.Var (adjust_var v1)) (.Var 1))], l)
def assign_WordShiftVarW64 (sh : ast.shift) (c : config) (_secn l dest : Nat) (_names : Option HOL.num_set) (v1 v2 : Nat) : wordLang.prog × Nat :=
  let len := if arch_width_bits c.arch_width < 64 then 2 else 1
  match encode_header c word64_tag len with
  | none => (GiveUp,l)
  | some h => (if len = 2 then list_Seq [.Assign 15 (real_addr c (adjust_var v1)),.Assign 11 (.Load (.Op .Add [.Var 15,.Const (Int.ofNat (arch_bytes c.arch_width))])),
      .Assign 13 (.Load (.Op .Add [.Var 15,.Const (Int.ofNat (2*arch_bytes c.arch_width))])),.Assign 17 (real_addr c (adjust_var v2)),
      .Assign 21 (.Load (.Op .Add [.Var 17,.Const (Int.ofNat (arch_bytes c.arch_width))])),.Assign 23 (.Load (.Op .Add [.Var 17,.Const (Int.ofNat (2*arch_bytes c.arch_width))])),
      WordShiftVar64_on_32 sh,WriteWord64_on_32 c h dest 33 31]
    else list_Seq [LoadWord64 c 3 (adjust_var v1),LoadWord64 c 5 (adjust_var v2),WordShiftVar64 sh,WriteWord64 c h dest 3], l)
def assign_WordFromWord (b : Prop) (c : config) (_secn l dest : Nat) (_names : Option HOL.num_set) (v1 : Nat) : wordLang.prog × Nat :=
  if b then (list_Seq [.Assign 1 (real_addr c (adjust_var v1)),.Assign 1 (.Load (.Op .Add [.Var 1,.Const (Int.ofNat (if c.arch_width = .Arch32 then 2*arch_bytes c.arch_width else arch_bytes c.arch_width))])),
    .Assign 1 (.Op .And [.Var 1,.Const 255]),.Assign (adjust_var dest) (ShiftVar (arch_width_bits c.arch_width) .Lsl 1 1)],l)
  else let len := if arch_width_bits c.arch_width < 64 then 2 else 1
       match encode_header c word64_tag len with
       | none => (GiveUp,l)
       | some h => (if len = 1 then (list_Seq [.Assign 3 (ShiftN .Lsr (.Var (adjust_var v1)) 1),WriteWord64 c h dest 3],l)
         else (list_Seq [.Assign 5 (ShiftN .Lsr (.Var (adjust_var v1)) 1),.Assign 3 (.Const 0),WriteWord64_on_32 c h dest 5 3],l))
/- HOL4: assign_WordFromInt c secn l dest names v1 = ... -/
def assign_WordFromInt (c : config) (_secn l dest : Nat) (_names : Option HOL.num_set) (v1 : Nat) : wordLang.prog × Nat :=
  let len := if arch_width_bits c.arch_width < 64 then 2 else 1
  match encode_header c word64_tag len with
  | none => (GiveUp,l)
  | some h =>
      if len = 1 then
        let small := .Assign 3 (ShiftN .Asr (.Var (adjust_var v1)) 1)
        let big := list_Seq [LoadBignum c 1 3 (adjust_var v1),
          .If .Test 1 (.Imm 16) .Skip (.Assign 3 (.Op .Sub [.Const 0,.Var 3]))]
        (.Seq (.If .Test (adjust_var v1) (.Imm 1) small big) (WriteWord64 c h dest 3), l)
      else
        let small := list_Seq [.Assign 3 (ShiftN .Asr (.Var (adjust_var v1)) 1),
          .Assign 5 (ShiftN .Asr (.Var (adjust_var v1)) 31), WriteWord64_on_32 c h dest 3 5]
        let one_pos := .Seq (.Assign 9 (.Const 0)) (WriteWord64_on_32 c h dest 5 9)
        let one_neg := .Seq (.Assign 9 (.Const (-1)))
          (.Seq (.Assign 5 (.Op .Sub [.Const 0,.Var 5])) (WriteWord64_on_32 c h dest 5 9))
        let long_pos := .Seq (.Assign 9 (.Load (.Op .Add [.Var 1,.Const (Int.ofNat (2*arch_bytes c.arch_width))])))
          (WriteWord64_on_32 c h dest 5 9)
        let long_neg := list_Seq [.Assign 11 (.Const 0), .Assign 13 (.Const 1),
          .Assign 9 (.Load (.Op .Add [.Var 1,.Const (Int.ofNat (2*arch_bytes c.arch_width))])),
          .Assign 5 (.Op .Xor [.Const (-1),.Var 5]), .Assign 9 (.Op .Xor [.Const (-1),.Var 9]),
          .Inst (.Arith (.AddCarry 15 11 5 13)), .Inst (.Arith (.AddCarry 19 11 9 13)),
          WriteWord64_on_32 c h dest 15 19]
        let big := list_Seq [.Assign 1 (real_addr c (adjust_var v1)),
          .Assign 3 (.Load (.Var 1)),
          .Assign 5 (.Load (.Op .Add [.Var 1,.Const (Int.ofNat (arch_bytes c.arch_width))])),
          .Assign 7 (ShiftVar (arch_width_bits c.arch_width) .Lsr 3 (arch_width_bits c.arch_width-c.len_size)),
          .If .Equal 7 (.Imm 1) (.If .Test 3 (.Imm 16) one_pos one_neg)
            (.If .Test 3 (.Imm 16) long_pos long_neg)]
        (.If .Test (adjust_var v1) (.Imm 1) small big, l)
/- HOL4: assign_WordToInt c secn l dest names v = ... -/
def assign_WordToInt (c : config) (_secn l dest : Nat) (_names : Option HOL.num_set) (v : Nat) : wordLang.prog × Nat :=
  let len := if arch_width_bits c.arch_width < 64 then 2 else 1
  match encode_header c 3 len with
  | none => (GiveUp,l)
  | some h => if len = 1 then (list_Seq [LoadWord64 c 3 (adjust_var v),.Assign 1 (ShiftN .Lsr (.Var 3) 62),.If .Equal 1 (.Imm 0) (.Assign (adjust_var dest) (ShiftN .Lsl (.Var 3) 1)) (WriteWord64 c h dest 3)],l)
    else
      match encode_header c 3 1 with
      | none => (GiveUp,l)
      | some h1 =>
          (list_Seq [.Assign 15 (real_addr c (adjust_var v)),
            .Assign 13 (.Load (.Op .Add [.Var 15,.Const (Int.ofNat (arch_bytes c.arch_width))])),
            .Assign 11 (.Load (.Op .Add [.Var 15,.Const (Int.ofNat (2*arch_bytes c.arch_width))])),
            .If .NotEqual 13 (.Imm 0) (WriteWord64_on_32 c h dest 13 11)
              (list_Seq [.Assign 1 (ShiftN .Lsr (.Var 11) 30),
                .If .Equal 1 (.Imm 0) (.Assign (adjust_var dest) (ShiftN .Lsl (.Var 11) 1))
                  (WriteWord32_on_32 c h1 dest 11)])],l)
def assign_FFI (ffi_index : mlstring) (c : config) (_secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat) : wordLang.prog × Nat :=
  if ¬ c.call_empty_ffi ∧ ffi_index = mlit "" then (.Assign (adjust_var dest) Unit,l) else
    let k := arch_width_bits c.arch_width-c.len_size-arch_shift c.arch_width
    (list_Seq [.Assign 1 (.Op .Add [real_addr c (adjust_var v1),.Const (Int.ofNat (arch_bytes c.arch_width))]),
      .Assign 3 (.Op .Sub [ShiftN .Lsr (.Load (real_addr c (adjust_var v1))) k,.Const (Int.ofNat (arch_bytes c.arch_width))]),
      .Assign 5 (if ffi_index = mlit "" then .Const 0 else .Op .Add [real_addr c (adjust_var v2),.Const (Int.ofNat (arch_bytes c.arch_width))]),
      .Assign 7 (if ffi_index = mlit "" then .Const 0 else .Op .Sub [ShiftN .Lsr (.Load (real_addr c (adjust_var v2))) k,.Const (Int.ofNat (arch_bytes c.arch_width))]),
      .FFI ffi_index 1 3 5 7 (adjust_sets (get_names names)),.Assign (adjust_var dest) Unit],l)
/- HOL4: assign_EqualConst p c secn l dest names v = ... -/
def assign_EqualConst (p : closLang.const_part) (c : config) (_secn l dest : Nat) (_names : Option HOL.num_set) (v : Nat) : wordLang.prog × Nat :=
  match part_to_words c HOL.LN p 0 with
  | some ((relative,w),words) =>
      if ¬ relative then
        (.If .Equal (adjust_var v) (.Imm w)
          (.Assign (adjust_var dest) (.Const 2))
          (.Assign (adjust_var dest) (.Const 0)), l)
      else
        match p with
        | .Int _ =>
            (.If .Test (adjust_var v) (.Imm 1)
              (.Assign (adjust_var dest) (.Const 0))
              (list_Seq [.Assign 1 (.Const 0), .Assign 3 (real_addr c (adjust_var v)),
                MemEqList c 0 (words.map Prod.snd), .Assign (adjust_var dest) (.Var 1)]), l)
        | .W64 _ =>
            (list_Seq [.Assign 1 (.Const 0),
              .Assign 3 (.Op .Add [real_addr c (adjust_var v), .Const (Int.ofNat (arch_bytes c.arch_width))]),
              MemEqList c 0 ((words.drop 1).map Prod.snd), .Assign (adjust_var dest) (.Var 1)], l)
        | .Str _ =>
            (list_Seq [.Assign 1 (.Const 0), .Assign 3 (real_addr c (adjust_var v)),
              MemEqList c 0 (words.map Prod.snd), .Assign (adjust_var dest) (.Var 1)], l)
        | _ => (.Skip,l)
  | none => (.Assign (adjust_var dest) (.Const 0),l)
/- HOL4: assign_Install c secn l dest names v1 v2 v3 = ... -/
def assign_Install (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 v3 : Nat) : wordLang.prog × Nat :=
  (list_Seq [BignumHalt (adjust_var v3),
    .Assign 1 (.Lookup .BitmapBuffer),
    .Assign 3 (.Op .Sub [.Lookup .BitmapBufferEnd, .Var 1]),
    .Assign 5 (ShiftVar (arch_width_bits c.arch_width) .Lsr (adjust_var v3) 1),
    .Assign 3 (ShiftVar (arch_width_bits c.arch_width) .Lsr 3 (arch_shift c.arch_width)),
    .If .Lower 3 (.Reg 5) GiveUp .Skip,
    .Assign 1 (.Lookup .CodeBuffer),
    .Assign 3 (.Op .Sub [.Lookup .CodeBufferEnd, .Var 1]),
    .Assign 5 (real_addr c (adjust_var v1)),
    .Assign 5 (ShiftN .Lsr (.Load (.Var 5)) (arch_width_bits c.arch_width - arch_shift c.arch_width - c.len_size)),
    .Assign 5 (.Op .Sub [.Var 5, .Const (Int.ofNat (arch_bytes c.arch_width))]),
    .If .Lower 3 (.Reg 5) GiveUp .Skip,
    .Assign 1 (.Lookup .BitmapBuffer),
    .MustTerminate (.Call (some ([adjust_var dest], adjust_sets (get_names names), .Skip, secn, l))
      (some InstallData_location) [1, adjust_var v2, adjust_var v1] none)], l+1)
/- HOL4: assign_FP_cmp fpc c secn l dest names v1 v2 = ... -/
def assign_FP_cmp (fpc : fpSem.fp_cmp_t) (c : config) (_secn l dest : Nat) (_names : Option HOL.num_set) (v1 v2 : Nat) : wordLang.prog × Nat :=
  if ¬ c.has_fp_ops then (GiveUp,l)
  else if arch_width_bits c.arch_width = 64 then
    (list_Seq [.Assign 3 (.Load (.Op .Add [real_addr c (adjust_var v1), .Const (Int.ofNat (arch_bytes c.arch_width))])),
      .Assign 5 (.Load (.Op .Add [real_addr c (adjust_var v2), .Const (Int.ofNat (arch_bytes c.arch_width))])),
      .Inst (.FP (.FPMovFromReg 0 3 3)), .Inst (.FP (.FPMovFromReg 1 5 5)), .Inst (.FP (fp_cmp_inst fpc)),
      .Assign (adjust_var dest) (ShiftVar (arch_width_bits c.arch_width) .Lsl 3 1)], l)
  else
    (list_Seq [.Assign 15 (real_addr c (adjust_var v1)), .Assign 17 (real_addr c (adjust_var v2)),
      .Assign 11 (.Load (.Op .Add [.Var 15, .Const (Int.ofNat (arch_bytes c.arch_width))])),
      .Assign 13 (.Load (.Op .Add [.Var 15, .Const (Int.ofNat (2*arch_bytes c.arch_width))])),
      .Assign 21 (.Load (.Op .Add [.Var 17, .Const (Int.ofNat (arch_bytes c.arch_width))])),
      .Assign 23 (.Load (.Op .Add [.Var 17, .Const (Int.ofNat (2*arch_bytes c.arch_width))])),
      .Inst (.FP (.FPMovFromReg 0 13 11)), .Inst (.FP (.FPMovFromReg 1 23 21)), .Inst (.FP (fp_cmp_inst fpc)),
      .Assign (adjust_var dest) (ShiftVar (arch_width_bits c.arch_width) .Lsl 3 1)], l)
/- HOL4: assign_FP_top fpt c secn l dest names v1 v2 v3 = ... -/
def assign_FP_top (fpt : fpSem.fp_top) (c : config) (_secn l dest : Nat) (_names : Option HOL.num_set) (v1 v2 v3 : Nat) : wordLang.prog × Nat :=
  if ¬ c.has_fp_ops ∨ ¬ c.has_fp_tern then (GiveUp,l)
  else if arch_width_bits c.arch_width = 64 then
    match encode_header c word64_tag 1 with
    | none => (GiveUp,l)
    | some h =>
      (list_Seq [.Assign 3 (.Load (.Op .Add [real_addr c (adjust_var v1), .Const (Int.ofNat (arch_bytes c.arch_width))])),
        .Assign 5 (.Load (.Op .Add [real_addr c (adjust_var v2), .Const (Int.ofNat (arch_bytes c.arch_width))])),
        .Assign 7 (.Load (.Op .Add [real_addr c (adjust_var v3), .Const (Int.ofNat (arch_bytes c.arch_width))])),
        .Inst (.FP (.FPMovFromReg 0 3 3)), .Inst (.FP (.FPMovFromReg 1 5 5)), .Inst (.FP (.FPMovFromReg 2 7 7)),
        .Inst (.FP (fp_top_inst fpt)), .Inst (.FP (.FPMovToReg 3 5 0)), WriteWord64 c h dest 3], l)
  else
    match encode_header c word64_tag 2 with
    | none => (GiveUp,l)
    | some h =>
      (list_Seq [.Assign 15 (real_addr c (adjust_var v1)), .Assign 17 (real_addr c (adjust_var v2)), .Assign 19 (real_addr c (adjust_var v3)),
        .Assign 11 (.Load (.Op .Add [.Var 15, .Const (Int.ofNat (arch_bytes c.arch_width))])),
        .Assign 13 (.Load (.Op .Add [.Var 15, .Const (Int.ofNat (2*arch_bytes c.arch_width))])),
        .Assign 21 (.Load (.Op .Add [.Var 17, .Const (Int.ofNat (arch_bytes c.arch_width))])),
        .Assign 23 (.Load (.Op .Add [.Var 17, .Const (Int.ofNat (2*arch_bytes c.arch_width))])),
        .Assign 31 (.Load (.Op .Add [.Var 19, .Const (Int.ofNat (arch_bytes c.arch_width))])),
        .Assign 33 (.Load (.Op .Add [.Var 19, .Const (Int.ofNat (2*arch_bytes c.arch_width))])),
        .Inst (.FP (.FPMovFromReg 0 13 11)), .Inst (.FP (.FPMovFromReg 1 23 21)), .Inst (.FP (.FPMovFromReg 2 33 31)),
        .Inst (.FP (fp_top_inst fpt)), .Inst (.FP (.FPMovToReg 5 3 0)), WriteWord64_on_32 c h dest 5 3], l)
/- HOL4: assign_FP_bop fpb c secn l dest names v1 v2 = ... -/
def assign_FP_bop (fpb : fpSem.fp_bop) (c : config) (_secn l dest : Nat) (_names : Option HOL.num_set) (v1 v2 : Nat) : wordLang.prog × Nat :=
  if ¬ c.has_fp_ops then (GiveUp,l)
  else if arch_width_bits c.arch_width = 64 then
    match encode_header c word64_tag 1 with
    | none => (GiveUp,l)
    | some h =>
      (list_Seq [.Assign 3 (.Load (.Op .Add [real_addr c (adjust_var v1), .Const (Int.ofNat (arch_bytes c.arch_width))])),
        .Assign 5 (.Load (.Op .Add [real_addr c (adjust_var v2), .Const (Int.ofNat (arch_bytes c.arch_width))])),
        .Inst (.FP (.FPMovFromReg 0 3 3)), .Inst (.FP (.FPMovFromReg 1 5 5)), .Inst (.FP (fp_bop_inst fpb)),
        .Inst (.FP (.FPMovToReg 3 5 0)), WriteWord64 c h dest 3], l)
  else
    match encode_header c word64_tag 2 with
    | none => (GiveUp,l)
    | some h =>
      (list_Seq [.Assign 15 (real_addr c (adjust_var v1)), .Assign 17 (real_addr c (adjust_var v2)),
        .Assign 11 (.Load (.Op .Add [.Var 15, .Const (Int.ofNat (arch_bytes c.arch_width))])),
        .Assign 13 (.Load (.Op .Add [.Var 15, .Const (Int.ofNat (2*arch_bytes c.arch_width))])),
        .Assign 21 (.Load (.Op .Add [.Var 17, .Const (Int.ofNat (arch_bytes c.arch_width))])),
        .Assign 23 (.Load (.Op .Add [.Var 17, .Const (Int.ofNat (2*arch_bytes c.arch_width))])),
        .Inst (.FP (.FPMovFromReg 0 13 11)), .Inst (.FP (.FPMovFromReg 1 23 21)), .Inst (.FP (fp_bop_inst fpb)),
        .Inst (.FP (.FPMovToReg 5 3 0)), WriteWord64_on_32 c h dest 5 3], l)
/- HOL4: assign_FP_uop fpu c secn l dest names v1 = ... -/
def assign_FP_uop (fpu : fpSem.fp_uop) (c : config) (_secn l dest : Nat) (_names : Option HOL.num_set) (v1 : Nat) : wordLang.prog × Nat :=
  if ¬ c.has_fp_ops then (GiveUp,l)
  else if arch_width_bits c.arch_width = 64 then
    match encode_header c word64_tag 1 with
    | none => (GiveUp,l)
    | some h =>
      (list_Seq [.Assign 3 (.Load (.Op .Add [real_addr c (adjust_var v1), .Const (Int.ofNat (arch_bytes c.arch_width))])),
        .Inst (.FP (.FPMovFromReg 0 3 3)), .Inst (.FP (fp_uop_inst fpu)), .Inst (.FP (.FPMovToReg 3 5 1)),
        WriteWord64 c h dest 3], l)
  else
    match encode_header c word64_tag 2 with
    | none => (GiveUp,l)
    | some h =>
      (list_Seq [.Assign 15 (real_addr c (adjust_var v1)),
        .Assign 11 (.Load (.Op .Add [.Var 15, .Const (Int.ofNat (arch_bytes c.arch_width))])),
        .Assign 13 (.Load (.Op .Add [.Var 15, .Const (Int.ofNat (2*arch_bytes c.arch_width))])),
        .Inst (.FP (.FPMovFromReg 0 13 11)), .Inst (.FP (fp_uop_inst fpu)), .Inst (.FP (.FPMovToReg 5 3 1)),
        WriteWord64_on_32 c h dest 5 3], l)
def assign_FinaliseCons (l dest v1 : Nat) : wordLang.prog × Nat :=
  (.Assign (adjust_var dest) (.Var (adjust_var v1)), l)
def assign_Smallnum (c : config) (secn : Nat) (op : backend_common.smallnum_op) (l dest : Nat)
    (names : Option HOL.num_set) (v1 v2 : Nat) : wordLang.prog × Nat :=
  (match op with
   | .SmallAdd => .Assign (adjust_var dest) (.Op .Add [.Var (adjust_var v1), .Var (adjust_var v2)])
   | .SmallSub => .Assign (adjust_var dest) (.Op .Sub [.Var (adjust_var v1), .Var (adjust_var v2)])
   | .SmallMult => SmallnumMul c dest v1 v2
   | .SmallDiv => SmallnumDiv c False secn l dest names v1 v2
   | .SmallMod => SmallnumDiv c True secn l dest names v1 v2
   | .SmallLess => SmallnumCompare .Less dest v1 v2
   | .SmallLessEq => SmallnumCompare .NotLess dest v2 v1
   | .SmallGreater => SmallnumCompare .Less dest v2 v1
   | .SmallGreaterEq => SmallnumCompare .NotLess dest v1 v2
   | .SmallEqual => SmallnumCompare .Equal dest v1 v2,
   l + if ¬ c.has_idiv ∧ (op = .SmallDiv ∨ op = .SmallMod) then 1 else 0)

/- HOL4: StoreAnyConsts r1 r2 r3 ws (relative,w) = ... -/
def StoreAnyConsts (r1 r2 r3 : Nat) (ws : List (Prop × Int)) (rw : Prop × Int) : wordLang.prog :=
  let (relative, w) := rw
  let p := .Seq (.Set .NextFree (.Var r2))
    (.Assign r1 (if relative then .Op .Add [.Const w, .Var r3] else .Const w))
  if ws = [] then p else .Seq (.StoreConsts r2 r3 r2 r3 ws) p

/- HOL4: lookup_mem m a = case lookup a m of NONE => (F,0) | SOME x => x -/
def lookup_mem (m : HOL.num_map (Prop × Int)) (a : Nat) : Prop × Int :=
  match sptree.lookup a m with | none => (False, 0) | some x => x

/- HOL4: byte_len bits num_bytes = if bits = 32 then num_bytes DIV 4 + 1 else num_bytes DIV 8 + 1 -/
def byte_len (bits num_bytes : Nat) : Nat := if bits = 32 then num_bytes / 4 + 1 else num_bytes / 8 + 1

/- HOL4: make_byte_header conf cmp_by_contents len = encoded byte-array header -/
def make_byte_header (c : config) (cmp_by_contents : Prop) (len : Nat) : Nat :=
  let tag := if cmp_by_contents then 7 else 23
  if c.arch_width = .Arch32 then (len + 4) * 2^(arch_width_bits c.arch_width - 2 - c.len_size) + tag
  else (len + 8) * 2^(arch_width_bits c.arch_width - 3 - c.len_size) + tag

/- HOL4: Smallnum i = 2 * i -/
def Smallnum (i : Int) : Int := 2*i

/- HOL4: make_cons_ptr conf nf tag len = ... -/
def make_cons_ptr (c : config) (nf : Int) (tag len : Nat) : Int :=
  int_or (nf * Int.ofNat (2^(shift_length c - arch_shift c.arch_width))) (get_lowerbits c (ptr_bits c tag len))

/- HOL4: make_ptr conf nf tag len = ... -/
def make_ptr {α β : Type} (c : config) (nf : Int) (_tag : α) (_len : β) : Int :=
  int_or (nf * Int.ofNat (2^(shift_length c - arch_shift c.arch_width))) 1

/- HOL4: small_int bits i ⇔ -&(2 ** bits DIV 4) ≤ i ∧ i < &(2 ** bits DIV 4) -/
def small_int (bits : Nat) (i : Int) : Prop :=
  -Int.ofNat (2^bits / 4) ≤ i ∧ i < Int.ofNat (2^bits / 4)

/- HOL4: write_bytes c bs [] = [], recursive conversion of byte chunks otherwise -/
def write_bytes (c : config) (bs : List HOL.word8) : List Int → List Int
  | [] => []
  | w :: ws =>
      let k := arch_bytes c.arch_width
      let w' := if c.arch_width = .Arch32 then
          HOL.w2i (HOL.bytes_to_word k (0 : HOL.word32) bs (HOL.i2w w) c.be)
        else
          HOL.w2i (HOL.bytes_to_word k (0 : HOL.word64) bs (HOL.i2w w) c.be)
      w' :: write_bytes c (bs.drop k) ws

/- HOL4: part_to_words converts a constant part to a pointer and payload words -/
def part_to_words (c : config) (m : HOL.num_map (Prop × Int)) (p : closLang.const_part) (offset : Int) :
    Option ((Prop × Int) × List (Prop × Int)) :=
  match p with
  | .Int i =>
      if small_int (arch_width_bits c.arch_width) i then
        some ((False, Smallnum i), [])
      else
        let sgws32 : Prop × List HOL.word32 := HOL.i2mw i
        let sgws64 : Prop × List HOL.word64 := HOL.i2mw i
        let sign := if c.arch_width = .Arch32 then sgws32.1 else sgws64.1
        let ws : List Int := if c.arch_width = .Arch32 then sgws32.2.map HOL.w2i else sgws64.2.map HOL.w2i
        match encode_header c (if sign then 7 else 3) ws.length with
        | none => none
        | some hd => some ((True, make_ptr c offset 0 ws.length),
            (False, Int.ofNat hd) :: ws.map (fun w => (False, w)))
  | .Con t ns =>
      if ns = [] ∧ ¬ backend_common.is_exn_tag t then
        if t < 2 ^ arch_width_bits c.arch_width / 4 then
          some ((False, Int.ofNat (2 * t)), [])
        else none
      else
        match encode_header c (4 * t) ns.length with
        | none => none
        | some hd =>
            some ((True, offset * Int.ofNat (2 ^ (shift_length c - arch_shift c.arch_width)) +
              int_or (ptr_bits c t ns.length) 1),
              (False, Int.ofNat hd) :: ns.map (lookup_mem m))
  | .W64 w =>
      let ws : List Int := if c.arch_width = .Arch32 then
          [Int.ofNat (HOL.w2n w / 2 ^ 32), Int.ofNat (HOL.w2n w % 2 ^ 32)]
        else [Int.ofNat (HOL.w2n w)]
      match encode_header c word64_tag ws.length with
      | none => none
      | some hd => some ((True, make_ptr c offset 0 ws.length),
          (False, Int.ofNat hd) :: ws.map (fun x => (False, x)))
  | .Str s =>
      let bytes : List HOL.word8 := (mlstring.explode s).map (fun ch => HOL.n2w (ORD ch))
      let n := bytes.length
      let hd := make_byte_header c True n
      let k := byte_len (arch_width_bits c.arch_width) n
      let ws := write_bytes c bytes (List.replicate k 0)
      if k < 2 ^ (arch_width_bits c.arch_width - 4) ∧ k < 2 ^ c.len_size then
        some ((True, make_ptr c offset 0 k),
          (False, Int.ofNat hd) :: ws.map (fun x => (False, x)))
      else none

/- HOL4: parts_to_words c m i [] off = SOME (lookup_mem m (i - 1), []) -/
def parts_to_words (c : config) (m : HOL.num_map (Prop × Int)) (i : Nat) :
    List closLang.const_part → Int → Option ((Prop × Int) × List (Prop × Int))
  | [], off => some (lookup_mem m (i - 1), [])
  | x :: parts, off =>
      match part_to_words c m x off with
      | none => none
      | some (w, xs) =>
          match parts_to_words c (sptree.insert i w m) (i + 1) parts
              (off + Int.ofNat (arch_bytes c.arch_width * xs.length)) with
          | none => none
          | some (r, ys) => some (r, xs ++ ys)

/- HOL4: const_parts_to_words c parts = parts_to_words c LN 0 parts 0 -/
def const_parts_to_words (c : config) (parts : List closLang.const_part) :
    Option ((Prop × Int) × List (Prop × Int)) := parts_to_words c HOL.LN 0 parts 0

/- HOL4: assign maps a closLang operation to its word-level implementation -/
def arg1 {α β : Type} (vs : List α) (f : α → β) (x : β) : β := match vs with | [a] => f a | _ => x
def arg2 {α β : Type} (vs : List α) (f : α → α → β) (x : β) : β := match vs with | [a,b] => f a b | _ => x
def arg3 {α β : Type} (vs : List α) (f : α → α → α → β) (x : β) : β := match vs with | [a,b,c] => f a b c | _ => x
def arg4 {α β : Type} (vs : List α) (f : α → α → α → α → β) (x : β) : β := match vs with | [a,b,c,d] => f a b c d | _ => x

def assign (c : config) (secn l dest : Nat) (op : closLang.op) (args : List Nat)
    (names : Option HOL.num_set) : wordLang.prog × Nat :=
  match op with
  | .IntOp (.Const i) => assign_Const i l dest
  | .IntOp (.IsSmallnum allow) => arg1 args (assign_IsSmallnum c.arch_width allow l dest) (Skip,l)
  | .IntOp (.Smallnum sop) => match args with
      | [v1,v2] | [v1,v2,_] => assign_Smallnum c secn sop l dest names v1 v2
      | _ => (Skip,l)
  | .IntOp .Add => arg2 args (assign_Add c secn l dest names) (Skip,l)
  | .IntOp .Sub => arg2 args (assign_Sub c secn l dest names) (Skip,l)
  | .IntOp .Mult => arg2 args (assign_Mult c secn l dest names) (Skip,l)
  | .IntOp .Div => arg2 args (assign_Div c secn l dest names) (Skip,l)
  | .IntOp .Mod => arg2 args (assign_Mod c secn l dest names) (Skip,l)
  | .IntOp .Less => arg2 args (assign_Less c secn l dest names) (Skip,l)
  | .IntOp .LessEq => arg2 args (assign_LessEq c secn l dest names) (Skip,l)
  | .GlobOp .GlobalsPtr => (.Assign (adjust_var dest) (.Lookup .Globals),l)
  | .GlobOp .SetGlobalsPtr => arg1 args (assign_SetGlobalsPtr c l dest) (Skip,l)
  | .GlobOp (.SetGlobal n) => arg1 args (assign_SetGlobal c n l dest) (Skip,l)
  | .GlobOp (.Global n) => assign_Global c n l dest
  | .MemOp .El => arg2 args (assign_El c l dest) (Skip,l)
  | .BlockOp (.ElemAt n) => arg1 args (assign_ElemAt c n l dest) (Skip,l)
  | .MemOp (.ScanByte neq) => arg4 args (assign_ScanByte c secn l dest names neq) (Skip,l)
  | .MemOp .DerefByte => arg2 args (assign_DerefByte c l dest) (Skip,l)
  | .MemOp .DerefBit => arg2 args (assign_DerefBit c l dest) (Skip,l)
  | .MemOp .Update | .MemOp .UpdateCons => arg3 args (assign_Update c l dest) (Skip,l)
  | .MemOp .UpdateByte => arg3 args (assign_UpdateByte c l dest) (Skip,l)
  | .MemOp .UpdateBit => arg3 args (assign_UpdateBit c l dest) (Skip,l)
  | .BlockOp .ListAppend => arg2 args (assign_ListAppend c secn l dest names) (Skip,l)
  | .BlockOp (.Cons tag) => assign_Cons c l dest tag args
  | .MemOp (.MutCons tag _) => assign_MutCons c l dest tag args
  | .MemOp .ConfigGC => arg2 args (assign_ConfigGC c secn l dest names) (Skip,l)
  | .BlockOp (.Build ps) => assign_Build c secn l dest names ps
  | .BlockOp (.ConsExtend tag) => assign_ConsExtend c secn l dest names tag args
  | .MemOp .Ref => assign_Ref c secn l dest names args
  | .ThunkOp (.AllocThunk ev) => arg1 args (assign_AllocThunk ev c secn l dest names) (Skip,l)
  | .ThunkOp (.UpdateThunk ev) => arg2 args (assign_UpdateThunk ev c l dest) (Skip,l)
  | .MemOp (.RefByte imm) => arg2 args (assign_RefByte c secn l dest names imm) (Skip,l)
  | .MemOp .XorByte => arg2 args (assign_XorByte c secn l dest names) (Skip,l)
  | .MemOp (.StringCmp b cmp) => arg2 args (assign_StringCmp c secn l dest names b cmp) (Skip,l)
  | .MemOp (.CopyWord _) => assign_CopyWord c secn l dest names args
  | .MemOp (.CopyByte _) => assign_CopyByte c secn l dest names args
  | .MemOp .FinaliseCons => arg1 args (assign_FinaliseCons l dest) (Skip,l)
  | .Label n => (.LocValue (adjust_var dest) n,l)
  | .MemOp .RefArray => arg2 args (assign_RefArray c secn l dest names) (Skip,l)
  | .BlockOp (.BoolTest test) => arg2 args (assign_BoolTest l dest test) (Skip,l)
  | .BlockOp .PtrEqual => arg2 args (assign_PtrEq l dest) (Skip,l)
  | .BlockOp .BoolNot => arg1 args (assign_BoolNot l dest) (Skip,l)
  | .WordOp (.WordTest _ test) => arg2 args (assign_WordTest l dest test) (Skip,l)
  | .BlockOp (.FromList tag) => arg2 args (assign_FromList c secn l dest names tag) (Skip,l)
  | .MemOp (.BoundsCheckByte leq) => arg2 args (assign_BoundsCheckByte c secn l dest names leq) (Skip,l)
  | .MemOp .BoundsCheckArray => arg2 args (assign_BoundsCheckArray c secn l dest names) (Skip,l)
  | .MemOp .BoundsCheckBit => arg2 args (assign_BoundsCheckBit c secn l dest names) (Skip,l)
  | .BlockOp .BoundsCheckBlock => arg2 args (assign_BoundsCheckBlock c secn l dest names) (Skip,l)
  | .BlockOp .Equal => arg2 args (assign_Equal c secn l dest names) (Skip,l)
  | .BlockOp .PolyCompare => arg2 args (assign_PolyCompare c secn l dest names) (Skip,l)
  | .BlockOp (.TagLenEq tag len) => arg1 args (assign_TagLenEq c secn l dest names tag len) (Skip,l)
  | .BlockOp (.LenEq len) => arg1 args (assign_LenEq c secn l dest names len) (Skip,l)
  | .BlockOp (.TagEq tag) => arg1 args (assign_TagEq c secn l dest names tag) (Skip,l)
  | .BlockOp .LengthBlock => arg1 args (assign_LengthBlock c secn l dest names) (Skip,l)
  | .MemOp .Length => arg1 args (assign_Length c secn l dest names) (Skip,l)
  | .MemOp .LengthByte => arg1 args (assign_LengthByte c secn l dest names) (Skip,l)
  | .WordOp (.WordOpw .W8 opw) => arg2 args (assign_WordOpW8 opw c secn l dest names) (Skip,l)
  | .WordOp (.WordOpw .W64 opw) => arg2 args (assign_WordOpW64 opw c secn l dest names) (Skip,l)
  | .WordOp (.WordShift .W8 sh n) => arg1 args (assign_WordShiftW8 sh n c secn l dest names) (Skip,l)
  | .WordOp (.WordShift .W64 sh n) => arg1 args (assign_WordShiftW64 sh n c secn l dest names) (Skip,l)
  | .WordOp (.WordShiftVar .W8 sh) => arg2 args (assign_WordShiftVarW8 sh c secn l dest names) (Skip,l)
  | .WordOp (.WordShiftVar .W64 sh) => arg2 args (assign_WordShiftVarW64 sh c secn l dest names) (Skip,l)
  | .WordOp (.WordFromWord b) => arg1 args (assign_WordFromWord b c secn l dest names) (Skip,l)
  | .WordOp .WordFromInt => arg1 args (assign_WordFromInt c secn l dest names) (Skip,l)
  | .WordOp .WordToInt => arg1 args (assign_WordToInt c secn l dest names) (Skip,l)
  | .FFI ffi => arg2 args (assign_FFI ffi c secn l dest names) (Skip,l)
  | .BlockOp (.EqualConst p) => arg1 args (assign_EqualConst p c secn l dest names) (Skip,l)
  | .Install => arg3 args (assign_Install c secn l dest names) (Skip,l)
  | .WordOp (.FP_cmp fpc) => arg2 args (assign_FP_cmp fpc c secn l dest names) (Skip,l)
  | .WordOp (.FP_top fpt) => arg3 args (assign_FP_top fpt c secn l dest names) (Skip,l)
  | .WordOp (.FP_bop fpb) => arg2 args (assign_FP_bop fpb c secn l dest names) (Skip,l)
  | .WordOp (.FP_uop fpu) => arg1 args (assign_FP_uop fpu c secn l dest names) (Skip,l)
  | _ => (Skip,l)

/- HOL4: force_thunk c secn l ret loc v1 = ... -/
def force_thunk (c : config) (secn l : Nat) (ret : Option (Nat × HOL.num_set)) (loc v1 : Nat) : wordLang.prog × Nat :=
  match encode_header c (8 + 6) 1 with
  | none => (GiveUp, l)
  | some header =>
      (.If .Test (adjust_var v1) (.Imm 1)
        (match ret with
         | none => .Return 0 [adjust_var v1]
         | some (dest, _) => .Assign (adjust_var dest) (.Var (adjust_var v1)))
        (list_Seq [
          .Assign 1 (real_addr c (adjust_var v1)),
          .Assign 3 (.Op .And [.Load (.Var 1), .Const (Int.ofNat 60)]),
          .If .Equal 3 (.Imm (Int.ofNat ((8 + 6) * 4)))
            (match ret with
             | none => list_Seq [.Assign 1 (.Load (.Op .Add [.Var 1, .Const (Int.ofNat (arch_bytes c.arch_width))])),
                                 .Return 0 [1]]
             | some (dest, _) => .Assign (adjust_var dest)
                 (.Load (.Op .Add [.Var 1, .Const (Int.ofNat (arch_bytes c.arch_width))])))
            (.If .NotEqual 3 (.Imm (Int.ofNat ((0 + 6) * 4)))
              (match ret with
               | none => .Return 0 [adjust_var v1]
               | some (dest, _) => .Assign (adjust_var dest) (.Var (adjust_var v1)))
              (list_Seq [
                .Assign 5 (.Load (.Op .Add [.Var 1, .Const (Int.ofNat (arch_bytes c.arch_width))])),
                (match ret with
                 | none => .Call none (some loc) [0, adjust_var v1, 5] none
                 | some (r, ns) => .Call (some ([adjust_var r], adjust_sets ns, .Skip, secn, l))
                     (some loc) [adjust_var v1, 5] none)]))]), l + 1)

/- HOL4: comp translates a dataLang program -/
def comp (c : config) (secn l : Nat) (p : dataLang.prog) : wordLang.prog × Nat :=
  match p with
  | .Skip => (.Skip, l)
  | .Tick => (.Tick, l)
  | .Raise n => (.Raise (adjust_var n), l)
  | .Return ns => (.Return 0 (ns.map adjust_var), l)
  | .Move n1 n2 => (.Move 0 [(adjust_var n1, adjust_var n2)], l)
  | .Seq p q => let (p', l') := comp c secn l p; let (q', l'') := comp c secn l' q; (.Seq p' q', l'')
  | .If n p q => let (p', l') := comp c secn l p; let (q', l'') := comp c secn l' q; (.If .Equal (adjust_var n) (.Imm 2) p' q', l'')
  | .MakeSpace n names =>
      let k := arch_bytes c.arch_width
      let w : Int := if n * k < 2 ^ arch_width_bits c.arch_width then Int.ofNat (n * k) else -1
      (.Seq (.Assign 1 (.Op .Sub [.Lookup .TriggerGC, .Lookup .NextFree]))
        (.If .Lower 1 (.Imm w)
          (list_Seq [SilentFFI c 3 (adjust_sets names), .Assign 1 (.Const w),
                     .Alloc 1 (adjust_sets names), SilentFFI c 3 (adjust_sets names)])
          .Skip), l)
  | .Assign d op args names => assign c secn l d op args names
  | .Force ret loc v => force_thunk c secn l ret loc v
  | .Call ret target args handler =>
      match ret with
      | none => (.Call none target (0 :: args.map adjust_var) none, l)
      | some (ns, rnames) =>
          let wr := some (ns.map adjust_var, adjust_sets rnames, .Skip, secn, l)
          match handler with
          | none => (.Call wr target (args.map adjust_var) none, l+1)
          | some (n, hp) =>
              let (hq, hl) := comp c secn (l+2) hp
              (.Call wr target (args.map adjust_var) (some (adjust_var n, hq, secn, l+1)), hl)

/- HOL4: compile_part c (n,arg_count,p,md) = (n,arg_count+1,FST(comp c n 2 p),md) -/
def compile_part (c : config) {α : Type} (x : Nat × Nat × dataLang.prog × α) : Nat × Nat × wordLang.prog × α :=
  let (n, a, p, md) := x
  let (q, _) := comp c n 2 p
  (n, a + 1, q, md)

/- HOL4: AnyArith_call_tree is the precomputed call tree for the arithmetic stub -/
def AnyArith_call_tree : word_depth.call_tree :=
  .Branch (.Call 12 .Leaf)
    (.Branch (.Call 12 .Leaf)
      (.Branch (.Branch (.Call 12 (.Call 11 .Leaf)) (.Call 12 .Leaf))
        (.Branch (.Call 12 (.Call 45 .Leaf))
          (.Call 12
            (.Branch
              (.Branch
                (.Branch (.Branch (.Call 45 (.Call 46 .Leaf)) (.Call 45 .Leaf))
                  (.Branch (.Call 45 (.Call 47 .Leaf)) (.Call 45 .Leaf)))
                (.Branch (.Branch (.Call 45 (.Call 48 .Leaf)) (.Call 45 .Leaf))
                  (.Branch (.Branch (.Branch (.Call 45 (.Call 49 .Leaf)) (.Call 45 .Leaf))
                    (.Branch (.Call 45 (.Call 50 .Leaf)) (.Call 45 .Leaf)))
                    (.Branch (.Call 45 (.Call 51 .Leaf)) (.Call 45 .Leaf)))))
              (.Branch
                (.Branch (.Branch (.Call 45 (.Call 52 .Leaf)) (.Call 45 .Leaf))
                  (.Branch (.Branch (.Call 45 (.Call 53 .Leaf))
                    (.Call 45 (.Branch (.Call 53 (.Call 54 .Leaf)) (.Call 53 .Leaf))))
                    (.Branch (.Call 45 (.Call 51 .Leaf)) (.Call 45 .Leaf))))
                (.Branch
                  (.Branch
                    (.Branch (.Branch (.Call 45 (.Call 52 .Leaf)) (.Call 45 .Leaf))
                      (.Branch (.Call 45 (.Call 55 .Leaf)) (.Call 45 .Leaf)))
                    (.Branch
                      (.Branch (.Call 45 (.Call 56 .Leaf))
                        (.Call 45 (.Branch (.Call 56 (.Call 23 .Leaf)) (.Call 56 (.Call 22 .Leaf)))))
                      (.Branch (.Branch (.Call 45 (.Call 57 .Leaf)) (.Call 45 .Leaf))
                        (.Branch (.Branch (.Call 45 (.Call 58 .Leaf)) (.Call 45 .Leaf))
                          (.Branch (.Branch (.Call 45 (.Call 59 .Leaf)) (.Call 45 .Leaf))
                            (.Branch
                              (.Branch (.Call 45 (.Call 60 .Leaf))
                                (.Call 45
                                  (.Branch
                                    (.Branch (.Branch (.Call 60 (.Call 23 .Leaf)) (.Call 60 (.Call 22 .Leaf)))
                                      (.Branch (.Call 60 (.Call 61 .Leaf)) (.Call 60 .Leaf)))
                                    (.Branch (.Branch (.Call 60 (.Call 62 .Leaf)) (.Call 60 .Leaf))
                                      (.Branch (.Call 60 (.Call 63 .Leaf)) (.Call 60 .Leaf))))))
                              (.Branch
                                (.Branch (.Call 45 (.Call 64 .Leaf))
                                  (.Call 45 (.Branch (.Call 64 (.Call 23 .Leaf)) (.Call 64 (.Call 22 .Leaf)))))
                                (.Branch (.Branch (.Call 45 (.Call 51 .Leaf)) (.Call 45 .Leaf))
                                  (.Branch (.Call 45 (.Call 65 .Leaf)) (.Call 45 .Leaf))))))))))
                  (.Branch
                    (.Branch (.Branch (.Call 45 (.Call 51 .Leaf)) (.Call 45 .Leaf))
                      (.Branch (.Call 45 (.Call 66 .Leaf)) (.Call 45 .Leaf)))
                    (.Branch (.Branch (.Call 45 (.Call 67 .Leaf)) (.Call 45 .Leaf))
                      (.Branch (.Call 45 (.Call 51 .Leaf)) (.Call 45 .Leaf)))))))))))

/- HOL4: structure_le compares two call trees structurally -/
def structure_le : word_depth.call_tree → word_depth.call_tree → Prop
  | .Leaf, _ => True
  | _, .Unknown => True
  | .Const k t, .Const k' t' => k ≤ k' ∧ structure_le t t'
  | .Call n t, .Call m u => n = m ∧ structure_le t u
  | .Branch t u, .Branch t' u' => structure_le t t' ∧ structure_le u u'
  | _, _ => False

/- HOL4: generated word_op_type_CASE -/
def word_op_type_CASE {α : Type} (x : word_op_type) (f g : asm.binop → α) : α :=
  match x with | .Bitwise b => f b | .Carried b => g b

/- HOL4: generated gc_kind_CASE -/
def gc_kind_CASE {α : Type} (x : gc_kind) (v v0 : α) (f : List Nat → α) : α :=
  match x with | .None => v | .Simple => v0 | .Generational xs => f xs

/- HOL4: get_gen_size aw [] = -&(arch_bytes aw), otherwise the generation size -/
def get_gen_size (aw : asm.arch_width) : List Nat → Int
  | [] => -Int.ofNat (arch_bytes aw)
  | x :: _ => if arch_bytes aw * x < 2^arch_width_bits aw then Int.ofNat (arch_bytes aw*x) else -Int.ofNat (arch_bytes aw)

/- HOL4: the following runtime-code definitions are word programs. -/
def code0 (_ : config) : wordLang.prog := .Skip
def AddNumSize (c : config) (src : Nat) : wordLang.prog :=
  .If .Equal (adjust_var src) (.Imm 0) .Skip
    (.If .Test (adjust_var src) (.Imm 1)
      (.Assign 1 (.Op .Add [.Var 1,.Const 2]))
      (.Assign 1 (.Op .Add [.Var 1, ShiftN .Lsl (ShiftN .Lsr (.Load (real_addr c (adjust_var src)))
        (arch_width_bits c.arch_width-c.len_size)) 1])))
def AnyHeader (c : config) (r : Nat) (a : Prop) (t1 t2 t3 : HOL.word (Fin 5)) : wordLang.prog :=
  .If .Equal r (.Imm 0)
    (list_Seq [.Assign 7 (.Const 0), .Set (.Temp t1) (.Var r), .Set (.Temp t2) (.Var r), .Set (.Temp t3) (.Var r)])
    (.If .NotTest r (.Imm 1)
      (list_Seq [.Assign 7 (real_addr c r), .Set (.Temp t2) (.Op .Add [.Var 7,.Const (Int.ofNat (arch_bytes c.arch_width))]),
        .Set (.Temp t1) (.Op .Add [ShiftN .Lsl (ShiftN .Lsr (.Load (.Var 7)) (arch_width_bits c.arch_width-c.len_size)) 1,
          .Op .And [.Const 1,ShiftN .Lsr (.Load (.Var 7)) 4]]), .Set (.Temp t3) (.Const 0)])
      (.If .NotLess r (.Imm 0)
        (list_Seq [.Set (.Temp t1) (.Const 2), .Set (.Temp t2) (.Lookup (if a then .OtherHeap else .NextFree)),
          .Set (.Temp t3) (ShiftN .Lsr (.Var r) 1), .Assign 7 (.Const 0)])
        (list_Seq [.Set (.Temp t1) (.Const 3), .Set (.Temp t2) (.Lookup (if a then .OtherHeap else .NextFree)),
          .Set (.Temp t3) (.Op .Sub [.Const 0,ShiftN .Asr (.Var r) 1]), .Assign 7 (.Const 0)])))
def MakeBytes (c : config) (n : Nat) : wordLang.prog :=
  list_Seq [.Assign n (ShiftN .Lsr (.Var n) 1), .Assign n (.Op .Or [.Var n,ShiftN .Lsl (.Var n) 8]),
    .Assign n (.Op .Or [.Var n,ShiftN .Lsl (.Var n) 16]),
    if arch_width_bits c.arch_width = 32 then .Skip else .Assign n (.Op .Or [.Var n,ShiftN .Lsl (.Var n) 32])]
def SmallLsr (e : wordLang.exp) (n : Nat) : wordLang.exp := if n = 0 then e else ShiftN .Lsr e n
/- HOL4: WriteLastByte_aux offset a b n p =
    If Equal n (Imm offset) Skip
      (Seq (Inst (Mem Store8 b (Addr a offset))) p) -/
def WriteLastByte_aux (offset : Int) (a b n : Nat) (p : wordLang.prog) : wordLang.prog :=
  .If .Equal n (.Imm offset) .Skip
    (.Seq (.Inst (.Mem .Store8 b (.Addr a offset))) p)
def WriteLastBytes (c : config) (a b n : Nat) : wordLang.prog :=
  WriteLastByte_aux 0 a b n (WriteLastByte_aux 1 a b n (WriteLastByte_aux 2 a b n
    (WriteLastByte_aux 3 a b n (if arch_width_bits c.arch_width = 32 then .Skip
      else WriteLastByte_aux 4 a b n (WriteLastByte_aux 5 a b n
        (WriteLastByte_aux 6 a b n (WriteLastByte_aux 7 a b n .Skip)))))))
def RefByte_code (c : config) : wordLang.prog :=
  let limit := min (2^c.len_size) (2^arch_width_bits c.arch_width / 16)
  let h := .Op .Add [ShiftN .Lsr (.Var 2) 1, .Const (Int.ofNat (arch_bytes c.arch_width))]
  let x := SmallLsr h (arch_shift c.arch_width - 1)
  let y := ShiftN .Lsl h (arch_width_bits c.arch_width - arch_shift c.arch_width - c.len_size)
  list_Seq [BignumHalt 2, .Assign 1 x, AllocVar c limit (sptree.fromList [(),(),()]),
    .Assign 5 (ShiftN .Lsr h (arch_shift c.arch_width)), .Assign 7 (ShiftN .Lsl (.Var 5) 1),
    .Assign 9 (.Lookup .NextFree),
    .Assign 1 (.Op .Add [.Var 9, ShiftN .Lsl (.Var 5) (arch_shift c.arch_width)]),
    .Set .NextFree (.Op .Add [.Var 1, .Const (Int.ofNat (arch_bytes c.arch_width))]),
    .Assign 3 (.Op .Or [ShiftN .Lsl (.Op .Sub [.Var 9,.Lookup .CurrHeap])
      (shift_length c - arch_shift c.arch_width), .Const 1]),
    .Assign 5 (.Op .Or [.Op .Or [y,.Const 7], .Var 6]), MakeBytes c 4,
    .Store (.Var 9) 5,
    .Assign 11 (.Op .And [ShiftN .Lsr (.Var 2) 1,
      .Const (Int.ofNat (arch_bytes c.arch_width) - 1)]), .Assign 13 (.Const 0),
    .Store (.Var 1) 13, WriteLastBytes c 1 4 11, .Assign 7 (.Op .Sub [.Var 7,.Const 2]),
    .Call none (some Replicate_location) [0,9,4,7,3] none]
def FromList_code (c : config) : wordLang.prog :=
  let limit := min (2^c.len_size) (2^arch_width_bits c.arch_width / 16)
  let h := ShiftN .Lsl (.Var 2) (arch_width_bits c.arch_width - c.len_size - 1)
  let immediate := list_Seq [.Assign 6 (ShiftN .Lsr (.Var 6) 3), .Return 0 [6]]
  list_Seq [.If .Equal 2 (.Imm 0) (.If .Lower 6 (.Imm 160) immediate
      (.If .Test 6 (.Imm 16) .Skip immediate)) .Skip,
    BignumHalt 2, .Assign 1 (.Var 2), AllocVar c limit (sptree.fromList [(),(),()]),
    .Assign 1 (.Lookup .NextFree), .Assign 5 (.Op .Or [h,.Const 3,.Var 6]),
    .Assign 7 (ShiftN .Lsr (.Var 2) 1), .Assign 9 (ShiftN .Lsr (.Var 6) 4),
    Make_ptr_bits_code c 9 7 3,
    .Call none (some FromList1_location) [0,1,4,2,3,5] none]
def FromList1_code (c : config) : wordLang.prog :=
  list_Seq [.Store (.Var 2) 10, .Assign 2 (.Op .Add [.Var 2,.Const (Int.ofNat (arch_bytes c.arch_width))]),
    .If .Equal 6 (.Imm 0)
      (list_Seq [.Set .NextFree (.Var 2), .Return 0 [8]])
      (list_Seq [.Assign 4 (real_addr c 4),
        .Assign 10 (.Load (.Op .Add [.Var 4,.Const (Int.ofNat (arch_bytes c.arch_width))])),
        .Assign 4 (.Load (.Op .Add [.Var 4,.Const (Int.ofNat (2*arch_bytes c.arch_width))])),
        .Assign 6 (.Op .Sub [.Var 6,.Const 2]),
        .Call none (some FromList1_location) [0,2,4,6,8,10] none])]
def RefArray_code (c : config) : wordLang.prog :=
  list_Seq [.Assign 1 (ShiftN .Lsl (.Op .Add [ShiftN .Lsr (.Var 2) 1,.Const 1]) (arch_shift c.arch_width)),
    .Set .TriggerGC (.Op .Sub [.Lookup .TriggerGC,.Var 1]),
    .Assign 1 (.Op .Sub [.Lookup .EndOfHeap,.Var 1]), .Set .EndOfHeap (.Var 1),
    .Assign 3 (.Op .Or [ShiftN .Lsl (.Op .Sub [.Var 1,.Lookup .CurrHeap])
      (shift_length c - arch_shift c.arch_width), .Const 1]),
    .Assign 5 (.Op .Or [ShiftN .Lsl (.Var 2) (arch_width_bits c.arch_width-c.len_size-1),
      .Const (Int.ofNat (make_header c 2 0))]), .Store (.Var 1) 5,
    .Call none (some Replicate_location) [0,1,4,2,3] none]
def Replicate_code (c : config) : wordLang.prog :=
  .If .Equal 6 (.Imm 0) (.Return 0 [8])
    (list_Seq [.Assign 2 (.Op .Add [.Var 2,.Const (Int.ofNat (arch_bytes c.arch_width))]),
      .Store (.Var 2) 4, .Assign 6 (.Op .Sub [.Var 6,.Const 2]),
      .Call none (some Replicate_location) [0,2,4,6,8] none])
def AnyArith_code (c : config) : wordLang.prog :=
  list_Seq [.Assign 1 (.Const 2), AddNumSize c 0, AddNumSize c 1, .Set (.Temp 29) (.Var 1),
    AllocVar c (2^c.len_size) (sptree.fromList [(),(),()]),
    AnyHeader c 2 False 0 31 12, AnyHeader c 4 True 1 30 11,
    .Get 1 (.Temp 11), .Store (.Lookup .OtherHeap) 1,
    .Get 1 (.Temp 12), .Store (.Lookup .NextFree) 1,
    .Get 1 (.Temp 29), .Assign 2 (.Lookup .NextFree), .Set (.Temp 29) (.Var 2),
    .Set (.Temp 3) (ShiftN .Lsr (.Var 6) 1), .Assign 3 (.Const 0),
    .Call (some ([0], (sptree.fromList [()], HOL.LN), .Skip, AnyArith_location, 2))
      (some Replicate_location) [2,3,1,0] none,
    .Set (.Temp 29) (.Op .Add [.Lookup (.Temp 29), .Const (Int.ofNat (arch_bytes c.arch_width))]),
    .Call (some ([1], (sptree.fromList [()], HOL.LN), .Skip, AnyArith_location, 3))
      (some Bignum_location) [] none,
    .Get 1 (.Temp 10), .If .Test 1 (.Reg 1) (.Return 0 [1]) .Skip,
    .Assign 3 (.Load (.Op .Add [.Lookup .NextFree,.Const (Int.ofNat (arch_bytes c.arch_width))])),
    .If .Equal 1 (.Imm 2)
      (.Seq (.Assign 5 (ShiftN .Lsr (.Var 3) (arch_width_bits c.arch_width-2)))
        (.If .Test 5 (.Reg 5) (.Seq (.Assign 1 (ShiftN .Lsl (.Var 3) 1)) (.Return 0 [1])) .Skip))
      (.If .Equal 1 (.Imm 3)
        (.Seq (.Assign 5 (ShiftN .Lsr (.Op .Sub [.Var 3,.Const 1]) (arch_width_bits c.arch_width-2)))
          (.If .Test 5 (.Reg 5)
            (.Seq (.Assign 1 (.Op .Sub [.Const 0,ShiftN .Lsl (.Var 3) 1])) (.Return 0 [1])) .Skip))
        (.Assign 5 (.Const 0))),
    .Assign 5 (.Lookup .NextFree), .Assign 6 (ShiftVar (arch_width_bits c.arch_width) .Lsr 1 1),
    .Assign 8 (.Op .And [.Var 1,.Const 1]),
    .Assign 7 (.Op .Or [.Const 15,
      ShiftVar (arch_width_bits c.arch_width) .Lsl 6 (arch_width_bits c.arch_width-c.len_size),
      ShiftVar (arch_width_bits c.arch_width) .Lsl 8 4]), .Store (.Var 5) 7,
    .Assign 1 (.Op .Sub [.Var 5,.Lookup .CurrHeap]),
    .Assign 1 (.Op .Or [ShiftVar (arch_width_bits c.arch_width) .Lsl 1 (shift_length c-arch_shift c.arch_width),.Const 1]),
    .Set .NextFree (.Op .Add [.Var 5,.Const (Int.ofNat (arch_bytes c.arch_width)),
      ShiftVar (arch_width_bits c.arch_width) .Lsl 6 (arch_shift c.arch_width)]), .Return 0 [1]]
def Add_code : wordLang.prog := .Seq (.Assign 6 (.Const 0)) (.Call none (some AnyArith_location) [0,2,4,6] none)
def Sub_code : wordLang.prog := .Seq (.Assign 6 (.Const 2)) (.Call none (some AnyArith_location) [0,2,4,6] none)
def Mul_code : wordLang.prog := .Seq (.Assign 6 (.Const 8)) (.Call none (some AnyArith_location) [0,2,4,6] none)
def Div_code : wordLang.prog := .Seq (.Assign 6 (.Const 10)) (.Call none (some AnyArith_location) [0,2,4,6] none)
def Mod_code : wordLang.prog := .Seq (.Assign 6 (.Const 12)) (.Call none (some AnyArith_location) [0,2,4,6] none)
/- HOL4: Install_code c =
      list_Seq [Assign 1 (Lookup BitmapBuffer);
                Assign 5 (Lookup CodeBuffer);
                Assign 3 (real_addr c 4);
                Assign 7 (ShiftN Lsr (Load (Var 3))
                            ((arch_width_bits c.arch_width) - arch_shift c.arch_width - c.len_size));
                Assign 7 (Op Sub [Var 7; Const (& (arch_bytes c.arch_width))]);
                Assign 3 (Op Add [Var 3; Const (& (arch_bytes c.arch_width))]);
                Set BitmapBuffer (Var 2);
                Set CodeBuffer (Op Add [Var 5; Var 7]);
                Install 3 7 5 1 2 (LS (),LN);
                Return 0 [3]] :wordLang$prog -/
def Install_code (c : config) : wordLang.prog :=
  list_Seq [.Assign 1 (.Lookup .BitmapBuffer), .Assign 5 (.Lookup .CodeBuffer),
    .Assign 3 (real_addr c 4), .Assign 7 (ShiftN .Lsr (.Load (.Var 3))
      (arch_width_bits c.arch_width-arch_shift c.arch_width-c.len_size)),
    .Assign 7 (.Op .Sub [.Var 7,.Const (Int.ofNat (arch_bytes c.arch_width))]),
    .Assign 3 (.Op .Add [.Var 3,.Const (Int.ofNat (arch_bytes c.arch_width))]),
    .Set .BitmapBuffer (.Var 2), .Set .CodeBuffer (.Op .Add [.Var 5,.Var 7]),
    .Install 3 7 5 1 2 (HOL.LS (),HOL.LN), .Return 0 [3]]
def InstallData_code (c : config) : wordLang.prog :=
  .If .Test 4 (.Imm 1)
    (list_Seq [.Call none (some Install_location) [0,2,6] none])
    (list_Seq [.Assign 3 (real_addr c 4),
      .Assign 4 (.Load (.Op .Add [.Var 3,.Const (Int.ofNat (arch_bytes c.arch_width))])),
      .Assign 4 (real_addr c 4),
      .Assign 4 (.Load (.Op .Add [.Var 4,.Const (Int.ofNat (arch_bytes c.arch_width))])),
      .DataBufferWrite 2 4, .Assign 2 (.Op .Add [.Var 2,.Const (Int.ofNat (arch_bytes c.arch_width))]),
      .Assign 4 (.Load (.Op .Add [.Var 3,.Const (Int.ofNat (2*arch_bytes c.arch_width))])),
      .Call none (some InstallData_location) [0,2,4,6] none])
def Compare1_code (c : config) : wordLang.prog :=
  .If .Equal 2 (.Imm 0) (.Seq (.Assign 2 (.Const 1)) (.Return 0 [2]))
    (list_Seq [.Assign 8 (.Load (.Var 4)), .Assign 9 (.Load (.Var 6)),
      .If .Equal 8 (.Reg 9)
        (list_Seq [.Assign 2 (.Op .Sub [.Var 2,.Const 1]),
          .Assign 4 (.Op .Sub [.Var 4,.Const (Int.ofNat (arch_bytes c.arch_width))]),
          .Assign 6 (.Op .Sub [.Var 6,.Const (Int.ofNat (arch_bytes c.arch_width))]),
          .Call none (some Compare1_location) [0,2,4,6] none])
        (.If .Lower 8 (.Reg 9) (.Seq (.Assign 2 (.Const 0)) (.Return 0 [2]))
          (.Seq (.Assign 2 (.Const 2)) (.Return 0 [2])))] )
def Compare_code (c : config) : wordLang.prog :=
  let answer (n : Int) : wordLang.prog := .Seq (.Assign 2 (.Const n)) (.Return 0 [2])
  let cmp (t : asm.cmp) (x y : Nat) : wordLang.prog :=
    .If .Equal x (.Reg y) (answer 1) (.If t x (.Reg y) (answer 0) (answer 2))
  let small1 : wordLang.prog :=
    list_Seq [.Assign 1 (.Load (real_addr c 4)),
      .If .Test 1 (.Imm 16) (answer 0) (answer 2)]
  let small2 : wordLang.prog :=
    list_Seq [.Assign 1 (.Load (real_addr c 2)),
      .If .Test 1 (.Imm 16) (answer 2) (answer 0)]
  let both : wordLang.prog :=
    list_Seq [.Assign 11 (real_addr c 2), .Assign 1 (.Load (.Var 11)),
      .Assign 13 (real_addr c 4), .Assign 3 (.Load (.Var 13)),
      .Assign 6 (ShiftN .Lsr (.Var 1) (arch_width_bits c.arch_width-c.len_size)),
      .Assign 8 (ShiftN .Lsr (.Var 3) (arch_width_bits c.arch_width-c.len_size)),
      .If .Equal 1 (.Reg 3)
        (list_Seq [.Assign 2 (.Op .Add [.Var 11,ShiftN .Lsl (.Var 6) (arch_shift c.arch_width)]),
          .Assign 4 (.Op .Add [.Var 13,ShiftN .Lsl (.Var 6) (arch_shift c.arch_width)]),
          .If .Test 1 (.Imm 16) (.Call none (some Compare1_location) [0,6,2,4] none)
            (.Call none (some Compare1_location) [0,6,4,2] none)])
        (.If .Test 1 (.Imm 16)
          (.If .Test 3 (.Imm 16)
            (.If .Lower 6 (.Reg 8) (answer 0) (answer 2))
            (answer 2))
          (.If .Test 3 (.Imm 16)
            (answer 0) (.If .Lower 6 (.Reg 8) (answer 2) (answer 0))))]
  .If .Test 2 (.Imm 1) small1
    (.If .Test 4 (.Imm 1) small2 both)
def Equal1_code (c : config) : wordLang.prog :=
  list_Seq [.If .Equal 2 (.Imm 0) (.Seq (.Assign 2 (.Const 1)) (.Return 0 [2])) .Skip,
    .Assign 1 (.Load (.Var 4)), .Assign 3 (.Load (.Var 6)),
    .Call (some ([5], (sptree.list_insert [0,2,4,6] HOL.LN, HOL.LN), .Skip, Equal1_location, 2))
      (some Equal_location) [1,3] none,
    .If .Equal 5 (.Imm 1) .Skip (.Return 0 [5]),
    .Assign 2 (.Op .Sub [.Var 2,.Const 1]),
    .Assign 4 (.Op .Add [.Var 4,.Const (Int.ofNat (arch_bytes c.arch_width))]),
    .Assign 6 (.Op .Add [.Var 6,.Const (Int.ofNat (arch_bytes c.arch_width))]),
    .Call none (some Equal1_location) [0,2,4,6] none]
def Equal_code (c : config) : wordLang.prog :=
  let answer (n : Int) := .Seq (.Assign 2 (.Const n)) (.Return 0 [2])
  let cmp (test : asm.cmp) (left right : Nat) :=
    .If .Equal left (.Reg right) (answer 1)
      (.If test left (.Reg right) (answer 0) (answer 2))
  let bytes := Int.ofNat (arch_bytes c.arch_width)
  let len_shift := arch_width_bits c.arch_width-c.len_size
  let byte_names := sptree.list_insert [0,6,8,10,20,40] HOL.LN
  list_Seq [.If .Equal 2 (.Reg 4) (answer 1) .Skip,
    .Assign 1 (.Op .Or [.Var 2,.Var 4]), .If .Test 1 (.Imm 1) (cmp .Less 2 4) .Skip,
    .If .Test 2 (.Imm 1)
      (list_Seq [.Assign 1 (.Load (real_addr c 4)),
        .If .Test 1 (.Imm 12)
          (list_Seq [.Assign 6 (ShiftN .Lsr (.Var 1) len_shift),
            .If .Equal 6 (.Imm 0)
              (list_Seq [.Assign 6 (ShiftN .Lsr (.Var 2) 1),
                .Assign 8 (ShiftN .Lsr (.Op .And [.Var 1,.Const (tag_mask c)]) 4),
                cmp .Lower 6 8]) (answer 0)])
          (.Call none (some Compare_location) [0,2,4] none)]) .Skip,
    .If .Test 4 (.Imm 1)
      (list_Seq [.Assign 1 (.Load (real_addr c 2)),
        .If .Test 1 (.Imm 12) (answer 2)
          (.Call none (some Compare_location) [0,2,4] none)]) .Skip,
    .Assign 20 (real_addr c 2), .Assign 40 (real_addr c 4),
    .Assign 21 (.Load (.Var 20)), .Assign 41 (.Load (.Var 40)),
    .If .Test 21 (.Imm 12)
      (list_Seq [.Assign 6 (ShiftN .Lsr (.Var 21) len_shift),
        .If .Equal 6 (.Imm 0) .Skip (list_Seq [
          .Assign 1 (.Op .And [.Var 21,.Const (int_or (tag_mask c) 2)]),
          .If .Equal 1 (.Imm (Int.ofNat (16*backend_common.closure_tag+2))) (answer 1) .Skip,
          .If .Equal 1 (.Imm (Int.ofNat (16*backend_common.partial_app_tag+2))) (answer 1) .Skip]),
        .Assign 8 (ShiftN .Lsr (.Var 41) len_shift),
        .If .Equal 21 (.Reg 41)
          (list_Seq [.Assign 20 (.Op .Add [.Var 20,.Const bytes]),
            .Assign 40 (.Op .Add [.Var 40,.Const bytes]),
            .Call none (some Equal1_location) [0,6,20,40] none]) .Skip,
        .Assign 23 (ShiftN .Lsr (.Op .And [.Var 21,.Const (tag_mask c)]) 4),
        .Assign 43 (ShiftN .Lsr (.Op .And [.Var 41,.Const (tag_mask c)]) 4),
        .If .Lower 23 (.Imm 10) .Skip (.If .Test 23 (.Imm 1) (answer 2) .Skip),
        .If .Equal 23 (.Reg 43) (cmp .Lower 6 8) .Skip,
        .If .Equal 6 (.Imm 0) (answer 0) .Skip, .If .Equal 8 (.Imm 0) (answer 2) .Skip,
        cmp .Lower 23 43]) .Skip,
    .If .Test 21 (.Imm 4) (answer 2) .Skip,
    .If .Test 21 (.Imm 8)
      (list_Seq [.If .NotTest 21 (.Imm 16) (answer 2) .Skip,
        .Assign 6 (ShiftN .Lsr (.Var 21) (len_shift-arch_shift c.arch_width)),
        .Assign 8 (ShiftN .Lsr (.Var 41) (len_shift-arch_shift c.arch_width)), .Assign 10 (.Var 6),
        .If .Lower 8 (.Reg 6) (.Assign 10 (.Var 8)) .Skip,
        .Assign 20 (.Op .Add [.Var 20,.Const bytes]), .Assign 40 (.Op .Add [.Var 40,.Const bytes]),
        .Loop byte_names (.If .Equal 10 (.Imm bytes) (cmp .Lower 6 8)
          (list_Seq [.Inst (.Mem .Load8 1 (.Addr 20 0)), .Inst (.Mem .Load8 3 (.Addr 40 0)),
            .If .Equal 1 (.Reg 3) .Skip (cmp .Lower 1 3),
            .Assign 20 (.Op .Add [.Var 20,.Const 1]), .Assign 40 (.Op .Add [.Var 40,.Const 1]),
            .Assign 10 (.Op .Sub [.Var 10,.Const 1])])) byte_names]) .Skip,
    .Assign 1 (.Op .And [.Var 21,.Const (tag_mask c)]),
    .If .Equal 1 (.Imm (Int.ofNat (4*word64_tag)))
      (list_Seq [.Assign 1 (.Load (.Op .Add [.Var 20,.Const bytes])),
        .Assign 3 (.Load (.Op .Add [.Var 40,.Const bytes])),
        .If .Equal 1 (.Reg 3) .Skip (cmp .Lower 1 3),
        (if c.arch_width = .Arch32 then list_Seq [
          .Assign 1 (.Load (.Op .Add [.Var 20,.Const (2*bytes)])),
          .Assign 3 (.Load (.Op .Add [.Var 40,.Const (2*bytes)]))] else .Skip), cmp .Lower 1 3]) .Skip,
    .Call none (some Compare_location) [0,2,4] none]
def LongDiv_code (c : config) : wordLang.prog :=
  if c.has_longdiv then list_Seq [.Inst (.Arith (.LongDiv 1 3 2 4 6)), .Set (.Temp 28) (.Var 3), .Return 0 [1]]
  else .Seq (.Assign 10 (.Const 0)) (.Seq (.Assign 11 (.Const (Int.ofNat (arch_width_bits c.arch_width))))
    (.Call none (some LongDiv1_location) [0,11,6,10,10,4,2] none))
def LongDiv1_code (c : config) : wordLang.prog :=
  if c.has_longdiv then .Skip else
    .If .Test 2 (.Reg 2) (.Seq (.Set (.Temp 28) (.Var 10)) (.Return 0 [8]))
      (list_Seq [.Assign 6 (.Op .Or [ShiftVar (arch_width_bits c.arch_width) .Lsr 6 1,
          ShiftVar (arch_width_bits c.arch_width) .Lsl 4 (arch_width_bits c.arch_width-1)]),
        .Assign 4 (ShiftVar (arch_width_bits c.arch_width) .Lsr 4 1),
        .Assign 8 (ShiftVar (arch_width_bits c.arch_width) .Lsl 8 1),
        .Assign 2 (.Op .Sub [.Var 2,.Const 1]),
        .If .Lower 12 (.Reg 4) (.Call none (some LongDiv1_location) [0,2,4,6,8,10,12] none) .Skip,
        .If .Equal 12 (.Reg 4) (.If .Lower 10 (.Reg 6)
          (.Call none (some LongDiv1_location) [0,2,4,6,8,10,12] none) .Skip) .Skip,
        .Assign 8 (.Op .Add [.Var 8,.Const 1]), .Assign 16 (.Op .Xor [.Var 6,.Const (-1)]),
        .Assign 14 (.Op .Xor [.Var 4,.Const (-1)]), .Assign 1 (.Const 1),
        .Inst (.Arith (.AddCarry 10 10 16 1)), .Inst (.Arith (.AddCarry 12 12 14 1)),
        .Call none (some LongDiv1_location) [0,2,4,6,8,10,12] none])
def Append_code (c : config) : wordLang.prog :=
  match encode_header c 0 2 with
  | none => .Skip
  | some header => .If .Test 4 (.Imm 1) (.Return 0 [2])
      (list_Seq [.Set (.Temp 0) (.Var 2), .Set (.Temp 1) (.Var 4),
        .Assign 1 (.Lookup .NextFree), .Assign 3 (.Const (Int.ofNat header)),
        .Assign 5 (.Op .Sub [.Lookup .TriggerGC,.Var 1]),
        .Assign 7 (.Op .Or [ShiftN .Lsl (.Op .Sub [.Var 1,.Lookup .CurrHeap])
          (shift_length c-arch_shift c.arch_width), .Const (get_lowerbits c (ptr_bits c 0 2))]),
        .Set (.Temp 2) (.Var 7), .Call none (some AppendMainLoop_location) [0,1,4,3,5,7] none])
def AppendMainLoop_code (c : config) : wordLang.prog :=
  list_Seq [.Assign 1 (real_addr c 4), .Assign 3 (.Load (.Op .Add [.Var 1,.Const (Int.ofNat (arch_bytes c.arch_width))])),
    .Assign 5 (.Load (.Op .Add [.Var 1,.Const (Int.ofNat (2*arch_bytes c.arch_width))])),
    .If .Lower 8 (.Imm (Int.ofNat (3*arch_bytes c.arch_width)))
      (.Seq (.Assign 1 (.Const 0)) (.Call none (some AppendLenLoop_location) [0,4,1] none)) .Skip,
    .Store (.Var 2) 6, .Store (.Op .Add [.Var 2,.Const (Int.ofNat (arch_bytes c.arch_width))]) 3,
    .If .Test 5 (.Imm 1) .Skip
      (list_Seq [.Assign 10 (.Op .Add [.Var 10,.Const (Int.ofNat (3*2^shift_length c))]),
        .Assign 8 (.Op .Sub [.Var 8,.Const (Int.ofNat (3*arch_bytes c.arch_width))]),
        .Store (.Op .Add [.Var 2,.Const (Int.ofNat (2*arch_bytes c.arch_width))]) 10,
        .Assign 2 (.Op .Add [.Var 2,.Const (Int.ofNat (3*arch_bytes c.arch_width))]),
        .Call none (some AppendMainLoop_location) [0,2,5,6,8,10] none]),
    .Assign 1 (.Lookup (.Temp 0)), .Assign 3 (.Lookup (.Temp 2)),
    .Store (.Op .Add [.Var 2,.Const (Int.ofNat (2*arch_bytes c.arch_width))]) 1,
    .Set .NextFree (.Op .Add [.Var 2,.Const (Int.ofNat (3*arch_bytes c.arch_width))]), .Return 0 [3]]
def AppendLenLoop_code (c : config) : wordLang.prog :=
  .If .Test 2 (.Imm 1)
    (list_Seq [.Assign 1 (.Op .Sub [.Lookup .TriggerGC,.Lookup .NextFree]),
      .Assign 1 (.Op .Add [.Var 4,ShiftVar (arch_width_bits c.arch_width) .Lsr 1 (arch_shift c.arch_width-1)]),
      .Assign 4 (.Lookup (.Temp 0)), .Assign 2 (.Lookup (.Temp 1)),
      AllocVar c (2^arch_width_bits c.arch_width / 8 - 1) (sptree.fromList [(),()]),
      .Call none (some Append_location) [0,4,2] none])
    (list_Seq [.Assign 2 (.Load (.Op .Add [real_addr c 2,.Const (Int.ofNat (2*arch_bytes c.arch_width))])),
      .Assign 4 (.Op .Add [.Var 4,.Const 6]), .Call none (some AppendLenLoop_location) [0,2,4] none])
def XorLoop_code (c : config) : wordLang.prog :=
  .If .Lower 6 (.Imm 2)
    (.If .Equal 6 (.Imm 0) (list_Seq [.Assign 1 (.Const 0),.Return 0 [1]])
      (list_Seq [.Assign 5 (.Load (.Var 4)),.Assign 3 (.Load (.Var 2)),
        .Assign 7 (.Op .Xor [.Var 5,.Var 3]),.Store (.Var 2) 7,.Assign 1 (.Const 0),.Return 0 [1]]))
    (list_Seq [.Assign 5 (.Load (.Var 4)),.Assign 3 (.Load (.Var 2)),
      .Assign 9 (.Load (.Op .Add [.Var 4,.Const (Int.ofNat (arch_bytes c.arch_width))])),
      .Assign 7 (.Load (.Op .Add [.Var 2,.Const (Int.ofNat (arch_bytes c.arch_width))])),
      .Assign 6 (.Op .Sub [.Var 6,.Const 2]), .Assign 5 (.Op .Xor [.Var 5,.Var 3]),
      .Assign 9 (.Op .Xor [.Var 9,.Var 7]), .Store (.Var 2) 5,
      .Store (.Op .Add [.Var 2,.Const (Int.ofNat (arch_bytes c.arch_width))]) 9,
      .Assign 4 (.Op .Add [.Var 4,.Const (Int.ofNat (2*arch_bytes c.arch_width))]),
      .Assign 2 (.Op .Add [.Var 2,.Const (Int.ofNat (2*arch_bytes c.arch_width))]),
      .Call none (some XorLoop_location) [0,2,4,6] none])
def StringCmpLoop_code (c : config) : wordLang.prog :=
  .If .Equal 6 (.Imm (Int.ofNat (arch_bytes c.arch_width))) (.Return 0 [8,10])
    (list_Seq [.Inst (.Mem .Load8 1 (.Addr 2 0)), .Inst (.Mem .Load8 3 (.Addr 4 0)),
      .If .NotEqual 1 (.Reg 3) (.Return 0 [1,3]) .Skip,
      .Assign 2 (.Op .Add [.Var 2,.Const 1]), .Assign 4 (.Op .Add [.Var 4,.Const 1]),
      .Assign 6 (.Op .Sub [.Var 6,.Const 1]), .Call none (some StringCmpLoop_location) [0,2,4,6,8,10] none])
def ScanByte_step (neq : Prop) : wordLang.prog :=
  list_Seq [.Inst (.Mem .Load8 1 (.Addr 4 0)),
    .If (if neq then .NotEqual else .Equal) 1 (.Reg 2) (.Return 0 [8]) .Skip,
    .Assign 4 (.Op .Add [.Var 4,.Const 1]), .Assign 6 (.Op .Sub [.Var 6,.Const 1]),
    .Assign 8 (.Op .Add [.Var 8,.Const 2])]
def ScanByte_tail_code (neq : Prop) : wordLang.prog :=
  let names := sptree.fromAList [(0,()),(2,()),(4,()),(6,()),(8,())]
  .Loop names (.If .Equal 6 (.Imm 0) (.Return 0 [8]) (ScanByte_step neq)) names
def ScanByte_word_body (c : config) (neq : Prop) : wordLang.prog :=
  let bytes := arch_bytes c.arch_width
  let ones : Int := if bytes = 4 then 0x01010101 else 0x0101010101010101
  .If .Lower 6 (.Imm (Int.ofNat bytes)) (.Break 0)
    (list_Seq [.Assign 1 (.Op .Xor [.Load (.Var 4),.Var 10]),
      (if neq then .If .NotEqual 1 (.Imm 0) (.Break 0) .Skip else
        list_Seq [.Assign 3 (.Op .And [.Op .Sub [.Var 1,.Const ones],.Op .Xor [.Var 1,.Const (-1)]]),
          .If .NotTest 3 (.Imm (128*ones)) (.Break 0) .Skip]),
      .Assign 4 (.Op .Add [.Var 4,.Const (Int.ofNat bytes)]),
      .Assign 6 (.Op .Sub [.Var 6,.Const (Int.ofNat bytes)]), .Assign 8 (.Op .Add [.Var 8,.Const (Int.ofNat (2*bytes))])])
def ScanByte_bulk (c : config) (neq : Prop) : wordLang.prog :=
  let names := sptree.fromAList [(0,()),(2,()),(4,()),(6,()),(8,())]
  .Seq (.Loop (sptree.insert 10 () names) (ScanByte_word_body c neq) names) (ScanByte_tail_code neq)
def ScanByte_code (c : config) (neq : Prop) : wordLang.prog :=
  let bytes := arch_bytes c.arch_width
  let names := sptree.fromAList [(0,()),(2,()),(4,()),(6,()),(8,())]
  list_Seq [.Loop names (.If .Equal 6 (.Imm 0) (.Return 0 [8])
      (.If .Test 4 (.Imm (Int.ofNat bytes-1)) (.Break 0) (ScanByte_step neq))) names,
    .If .Lower 6 (.Imm (Int.ofNat bytes)) (ScanByte_tail_code neq)
      (list_Seq [.Assign 10 (.Op .Or [.Var 2,ShiftN .Lsl (.Var 2) 8]),
        .Assign 10 (.Op .Or [.Var 10,ShiftN .Lsl (.Var 10) 16]),
        (if bytes = 4 then .Skip else .Assign 10 (.Op .Or [.Var 10,ShiftN .Lsl (.Var 10) 32])),
        ScanByte_bulk c neq])]
def ScanEq_code (c : config) : wordLang.prog := ScanByte_code c False
def ScanNeq_code (c : config) : wordLang.prog := ScanByte_code c True
def SmallnumDivLoop (bits : Nat) : Nat → wordLang.prog
  | 0 => .Skip
  | k+1 => .Seq (list_Seq [
      .Assign 3 (.Op .Add [ShiftVar bits .Lsl 3 1, ShiftVar bits .Lsr 5 (bits-1)]),
      .Assign 5 (ShiftVar bits .Lsl 5 1), .Assign 1 (ShiftVar bits .Lsl 1 1),
      .If .Lower 3 (.Reg 7) .Skip
        (list_Seq [.Assign 3 (.Op .Sub [.Var 3,.Var 7]), .Assign 1 (.Op .Add [.Var 1,.Const 1])])])
      (SmallnumDivLoop bits k)
def SmallnumUnsignedDiv (c : config) : wordLang.prog :=
  if c.has_div then list_Seq [.Inst (.Arith (.Div 1 5 7)), .Inst (.Arith (.LongMul 9 3 1 7)),
    .Assign 3 (.Op .Sub [.Var 5,.Var 3])]
  else if c.has_longdiv then list_Seq [.Assign 3 (.Const 0), .Inst (.Arith (.LongDiv 1 3 3 5 7))]
  else list_Seq [.Assign 1 (.Const 0), .Assign 3 (.Const 0),
    SmallnumDivLoop (arch_width_bits c.arch_width) (arch_width_bits c.arch_width)]
def SmallnumDivMod (c : config) : wordLang.prog :=
  list_Seq [.If .Less 2 (.Imm 0) (.Assign 5 (.Op .Sub [.Const 0,ShiftVar (arch_width_bits c.arch_width) .Asr 2 1]))
      (.Assign 5 (ShiftVar (arch_width_bits c.arch_width) .Asr 2 1)),
    .If .Less 4 (.Imm 0) (.Assign 7 (.Op .Sub [.Const 0,ShiftVar (arch_width_bits c.arch_width) .Asr 4 1]))
      (.Assign 7 (ShiftVar (arch_width_bits c.arch_width) .Asr 4 1)),
    SmallnumUnsignedDiv c, .Assign 3 (ShiftVar (arch_width_bits c.arch_width) .Lsl 3 1),
    .If .Less 2 (.Imm 0) (.Assign 3 (.Op .Sub [.Const 0,.Var 3])) .Skip,
    .Assign 5 (.Op .Xor [.Var 2,.Var 4]), .If .Less 5 (.Imm 0) (.Assign 1 (.Op .Sub [.Const 0,.Var 1])) .Skip,
    .If .Equal 3 (.Imm 0) .Skip (list_Seq [.Assign 5 (.Op .Xor [.Var 3,.Var 4]),
      .If .Less 5 (.Imm 0) (list_Seq [.Assign 1 (.Op .Sub [.Var 1,.Const 1]),.Assign 3 (.Op .Add [.Var 3,.Var 4])]) .Skip]),
    .Assign 1 (ShiftVar (arch_width_bits c.arch_width) .Lsl 1 1)]
def SmallnumDivMod_code (c : config) : wordLang.prog :=
  if c.has_idiv then .Skip else .Seq (SmallnumDivMod c) (.Return 0 [1,3])
def MemCopy_code (c : config) : wordLang.prog :=
  .If .Test 2 (.Reg 2) (.Return 0 [8])
    (list_Seq [.Assign 1 (.Load (.Var 4)), .Assign 2 (.Op .Sub [.Var 2,.Const 2]),
      .Assign 4 (.Op .Add [.Var 4,.Const (Int.ofNat (arch_bytes c.arch_width))]), .Store (.Var 6) 1,
      .Assign 6 (.Op .Add [.Var 6,.Const (Int.ofNat (arch_bytes c.arch_width))]),
      .Call none (some MemCopy_location) [0,2,4,6,8] none])
def ByteCopyWords_code (c : config) : wordLang.prog :=
  let k := Int.ofNat (arch_bytes c.arch_width)
  list_Seq [.Assign 1 (.Load (.Var 4)), .Assign 3 (.Load (.Op .Add [.Var 4,.Const k])),
    .Assign 5 (.Load (.Op .Add [.Var 4,.Const (2*k)])), .Store (.Var 6) 1,
    .Store (.Op .Add [.Var 6,.Const k]) 3, .Store (.Op .Add [.Var 6,.Const (2*k)]) 5]
def ByteCopyShiftWords_code (c : config) : wordLang.prog :=
  let k := Int.ofNat (arch_bytes c.arch_width)
  let push := if c.be then .Lsr else .Lsl
  let pull := if c.be then .Lsl else .Lsr
  list_Seq [.Assign 1 (.Load (.Var 4)), .Assign 3 (.Load (.Op .Add [.Var 4,.Const k])),
    .Assign 5 (.Load (.Op .Add [.Var 4,.Const (2*k)])),
    .Assign 7 (.Op .Or [.Var 10,.Shift push (.Var 1) (.Var 12)]), .Store (.Var 6) 7,
    .Assign 7 (.Op .Or [.Shift pull (.Var 1) (.Var 14),.Shift push (.Var 3) (.Var 12)]),
    .Store (.Op .Add [.Var 6,.Const k]) 7,
    .Assign 7 (.Op .Or [.Shift pull (.Var 3) (.Var 14),.Shift push (.Var 5) (.Var 12)]),
    .Store (.Op .Add [.Var 6,.Const (2*k)]) 7, .Assign 10 (.Shift pull (.Var 5) (.Var 14))]
def ByteCopyAlign_code (c : config) : wordLang.prog :=
  let k := Int.ofNat (arch_bytes c.arch_width)
  let pull := if c.be then .Lsl else .Lsr
  .If .Lower 2 (.Imm (3*k)) (.Call none (some ByteCopyAdd_location) [0,2,4,6,8] none)
    (.If .Test 4 (.Imm (k-1))
      (list_Seq [.Assign 12 (ShiftN .Lsl (.Op .And [.Var 6,.Const (k-1)]) 3),
        .Assign 14 (.Op .Sub [.Const (Int.ofNat (arch_width_bits c.arch_width)),.Var 12]),
        .If .Equal 12 (.Imm 0)
          (list_Seq [.Assign 10 (.Const 0),.Assign 14 (.Const 0)])
          (list_Seq [.Assign 6 (.Op .And [.Var 6,.Const (-k)]),
            .Assign 10 (.Op .And [.Load (.Var 6),.Shift pull (.Const (-1)) (.Var 14)])]),
        .Call none (some ByteCopyLoop_location) [0,2,4,6,8,10,12,14] none])
      (list_Seq [.Inst (.Mem .Load8 1 (.Addr 4 0)), .Inst (.Mem .Store8 1 (.Addr 6 0)),
        .Assign 2 (.Op .Sub [.Var 2,.Const 1]), .Assign 4 (.Op .Add [.Var 4,.Const 1]),
        .Assign 6 (.Op .Add [.Var 6,.Const 1]), .Call none (some ByteCopyAlign_location) [0,2,4,6,8] none]))
def ByteCopyLoop_code (c : config) : wordLang.prog :=
  let k := Int.ofNat (arch_bytes c.arch_width)
  let push := if c.be then .Lsr else .Lsl
  .If .Lower 2 (.Imm (3*k))
    (list_Seq [.If .Equal 12 (.Imm 0) .Skip
      (list_Seq [.Assign 1 (.Op .Or [.Var 10,.Op .And [.Load (.Var 6),.Shift push (.Const (-1)) (.Var 12)]]),
        .Store (.Var 6) 1, .Assign 6 (.Op .Add [.Var 6,ShiftN .Lsr (.Var 12) 3])]),
      .Call none (some ByteCopyAdd_location) [0,2,4,6,8] none])
    (list_Seq [.If .Equal 12 (.Imm 0) (ByteCopyWords_code c) (ByteCopyShiftWords_code c),
      .Assign 2 (.Op .Sub [.Var 2,.Const (3*k)]), .Assign 4 (.Op .Add [.Var 4,.Const (3*k)]),
      .Assign 6 (.Op .Add [.Var 6,.Const (3*k)]), .Call none (some ByteCopyLoop_location) [0,2,4,6,8,10,12,14] none])
def ByteCopy_code (c : config) : wordLang.prog :=
  let fast := .Call none (some ByteCopyAlign_location) [0,6,2,8,1] none
  let slow := .If .Lower 4 (.Reg 10)
    (list_Seq [.Assign 3 (.Op .Sub [.Var 6,.Const 1]),.Assign 2 (.Op .Add [.Var 2,.Var 3]),
      .Assign 8 (.Op .Add [.Var 8,.Var 3]),.Call none (some ByteCopySub_location) [0,6,2,8,1] none])
    (.Call none (some ByteCopyAdd_location) [0,6,2,8,1] none)
  list_Seq [.Assign 4 (ShiftVar (arch_width_bits c.arch_width) .Lsr 4 1),
    .Assign 6 (ShiftVar (arch_width_bits c.arch_width) .Lsr 6 1),
    .Assign 10 (ShiftVar (arch_width_bits c.arch_width) .Lsr 10 1), .Assign 1 Unit,
    .Assign 2 (.Op .Add [real_addr c 2,.Const (Int.ofNat (arch_bytes c.arch_width)),.Var 4]),
    .Assign 8 (.Op .Add [real_addr c 8,.Const (Int.ofNat (arch_bytes c.arch_width)),.Var 10]),
    .Assign 3 (.Op .Sub [.Var 8,.Var 2]), .Assign 5 (.Op .Sub [.Var 2,.Var 8]),
    .If .NotLower 3 (.Reg 6) (.If .NotLower 5 (.Reg 6) fast slow) slow]
/- HOL4:
  ByteCopyAdd_code =
  If Lower 2 (Imm 4)
    (If Lower 2 (Imm 2)
       (If Equal 2 (Imm 0) (Return 0 [8])
          (list_Seq [Inst (Mem Load8 1 (Addr 4 0)); Inst (Mem Store8 1 (Addr 6 0)); Return 0 [8]]))
       (list_Seq
          [Inst (Mem Load8 1 (Addr 4 0)); Inst (Mem Load8 3 (Addr 4 1));
           If Equal 2 (Imm 2) (list_Seq [Inst (Mem Store8 1 (Addr 6 0)); Inst (Mem Store8 3 (Addr 6 1)); Return 0 [8]])
             (list_Seq
                [Inst (Mem Load8 5 (Addr 4 2)); Inst (Mem Store8 1 (Addr 6 0)); Inst (Mem Store8 3 (Addr 6 1));
                 Inst (Mem Store8 5 (Addr 6 2)); Return 0 [8]])]))
    (list_Seq
       [Inst (Mem Load8 1 (Addr 4 0)); Inst (Mem Load8 3 (Addr 4 1)); Inst (Mem Load8 5 (Addr 4 2));
        Inst (Mem Load8 7 (Addr 4 3)); Inst (Mem Store8 1 (Addr 6 0)); Inst (Mem Store8 3 (Addr 6 1));
        Inst (Mem Store8 5 (Addr 6 2)); Inst (Mem Store8 7 (Addr 6 3)); Assign 9 (Op Sub [Var 2; Const 4]);
        Assign 11 (Op Add [Var 4; Const 4]); Assign 13 (Op Add [Var 6; Const 4]);
        Call NONE (SOME ByteCopyAdd_location) [0; 9; 11; 13; 8] NONE])
-/
def ByteCopyAdd_code : wordLang.prog :=
  let one := list_Seq [.Inst (.Mem .Load8 1 (.Addr 4 0)),.Inst (.Mem .Store8 1 (.Addr 6 0)),.Return 0 [8]]
  let two := list_Seq [.Inst (.Mem .Store8 1 (.Addr 6 0)),.Inst (.Mem .Store8 3 (.Addr 6 1)),.Return 0 [8]]
  let small := .If .Lower 2 (.Imm 2) (.If .Equal 2 (.Imm 0) (.Return 0 [8]) one)
    (list_Seq [.Inst (.Mem .Load8 1 (.Addr 4 0)),.Inst (.Mem .Load8 3 (.Addr 4 1)),
      .If .Equal 2 (.Imm 2) two (list_Seq [.Inst (.Mem .Load8 5 (.Addr 4 2)),.Inst (.Mem .Store8 1 (.Addr 6 0)),.Inst (.Mem .Store8 3 (.Addr 6 1)),.Inst (.Mem .Store8 5 (.Addr 6 2)),.Return 0 [8]])])
  .If .Lower 2 (.Imm 4) small
    (list_Seq [.Inst (.Mem .Load8 1 (.Addr 4 0)),.Inst (.Mem .Load8 3 (.Addr 4 1)),.Inst (.Mem .Load8 5 (.Addr 4 2)),.Inst (.Mem .Load8 7 (.Addr 4 3)),
      .Inst (.Mem .Store8 1 (.Addr 6 0)),.Inst (.Mem .Store8 3 (.Addr 6 1)),.Inst (.Mem .Store8 5 (.Addr 6 2)),.Inst (.Mem .Store8 7 (.Addr 6 3)),
      .Assign 9 (.Op .Sub [.Var 2,.Const 4]),.Assign 11 (.Op .Add [.Var 4,.Const 4]),.Assign 13 (.Op .Add [.Var 6,.Const 4]),
      .Call none (some ByteCopyAdd_location) [0,9,11,13,8] none])
/- HOL4:
  ByteCopySub_code =
  If Lower 2 (Imm 4)
    (If Lower 2 (Imm 2)
       (If Equal 2 (Imm 0) (Return 0 [8])
          (list_Seq [Inst (Mem Load8 1 (Addr 4 0)); Inst (Mem Store8 1 (Addr 6 0)); Return 0 [8]]))
       (list_Seq
          [Inst (Mem Load8 1 (Addr 4 0)); Inst (Mem Load8 3 (Addr 4 (-1)));
           If Equal 2 (Imm 2) (list_Seq [Inst (Mem Store8 1 (Addr 6 0)); Inst (Mem Store8 3 (Addr 6 (-1))); Return 0 [8]])
             (list_Seq
                [Inst (Mem Load8 5 (Addr 4 (-2))); Inst (Mem Store8 1 (Addr 6 0)); Inst (Mem Store8 3 (Addr 6 (-1)));
                 Inst (Mem Store8 5 (Addr 6 (-2))); Return 0 [8]])]))
    (list_Seq
       [Inst (Mem Load8 1 (Addr 4 0)); Inst (Mem Load8 3 (Addr 4 (-1))); Inst (Mem Load8 5 (Addr 4 (-2)));
        Inst (Mem Load8 7 (Addr 4 (-3))); Inst (Mem Store8 1 (Addr 6 0)); Inst (Mem Store8 3 (Addr 6 (-1)));
        Inst (Mem Store8 5 (Addr 6 (-2))); Inst (Mem Store8 7 (Addr 6 (-3))); Assign 9 (Op Sub [Var 2; Const 4]);
        Assign 11 (Op Sub [Var 4; Const 4]); Assign 13 (Op Sub [Var 6; Const 4]);
        Call NONE (SOME ByteCopySub_location) [0; 9; 11; 13; 8] NONE])
-/
def ByteCopySub_code : wordLang.prog :=
  let one := list_Seq [.Inst (.Mem .Load8 1 (.Addr 4 0)),.Inst (.Mem .Store8 1 (.Addr 6 0)),.Return 0 [8]]
  let two := list_Seq [.Inst (.Mem .Store8 1 (.Addr 6 0)),.Inst (.Mem .Store8 3 (.Addr 6 (-1))),.Return 0 [8]]
  let small := .If .Lower 2 (.Imm 2) (.If .Equal 2 (.Imm 0) (.Return 0 [8]) one)
    (list_Seq [.Inst (.Mem .Load8 1 (.Addr 4 0)),.Inst (.Mem .Load8 3 (.Addr 4 (-1))),
      .If .Equal 2 (.Imm 2) two (list_Seq [.Inst (.Mem .Load8 5 (.Addr 4 (-2))),.Inst (.Mem .Store8 1 (.Addr 6 0)),.Inst (.Mem .Store8 3 (.Addr 6 (-1))),.Inst (.Mem .Store8 5 (.Addr 6 (-2))),.Return 0 [8]])])
  .If .Lower 2 (.Imm 4) small
    (list_Seq [.Inst (.Mem .Load8 1 (.Addr 4 0)),.Inst (.Mem .Load8 3 (.Addr 4 (-1))),.Inst (.Mem .Load8 5 (.Addr 4 (-2))),.Inst (.Mem .Load8 7 (.Addr 4 (-3))),
      .Inst (.Mem .Store8 1 (.Addr 6 0)),.Inst (.Mem .Store8 3 (.Addr 6 (-1))),.Inst (.Mem .Store8 5 (.Addr 6 (-2))),.Inst (.Mem .Store8 7 (.Addr 6 (-3))),
      .Assign 9 (.Op .Sub [.Var 2,.Const 4]),.Assign 11 (.Op .Sub [.Var 4,.Const 4]),.Assign 13 (.Op .Sub [.Var 6,.Const 4]),
      .Call none (some ByteCopySub_location) [0,9,11,13,8] none])
def ByteCopyNewInit_code (c : config) : wordLang.prog :=
  let k := Int.ofNat (arch_bytes c.arch_width)
  let h := .Op .Add [ShiftN .Lsr (.Var 6) 1,.Const k]
  list_Seq [.Assign 9 (.Lookup .NextFree), .Assign 5 (.Op .Or [.Const 7,ShiftN .Lsl h (arch_width_bits c.arch_width-arch_shift c.arch_width-c.len_size)]),
    .Store (.Var 9) 5, .Assign 7 (ShiftN .Lsr h (arch_shift c.arch_width)),
    .Assign 11 (.Op .Add [.Var 9,ShiftN .Lsl (.Var 7) (arch_shift c.arch_width)]), .Assign 13 (.Const 0),
    .Store (.Var 11) 13, .If .Lower 7 (.Imm 2) .Skip (.Store (.Op .Sub [.Var 11,.Const k]) 13),
    .If .Lower 7 (.Imm 3) .Skip (.Store (.Op .Sub [.Var 11,.Const (2*k)]) 13),
    .If .Lower 7 (.Imm 4) .Skip (.Store (.Op .Sub [.Var 11,.Const (3*k)]) 13),
    .Store (.Op .Add [.Var 9,.Const k]) 13, .Set .NextFree (.Op .Add [.Var 11,.Const k])]
def ByteCopyNew_code (c : config) : wordLang.prog :=
  let k := Int.ofNat (arch_bytes c.arch_width)
  let limit := min (2^c.len_size) (2^arch_width_bits c.arch_width / 16)
  let h := .Op .Add [ShiftN .Lsr (.Var 6) 1,.Const k]
  list_Seq [BignumHalt 6, .Assign 1 (SmallLsr h (arch_shift c.arch_width-1)),
    AllocVar c limit (sptree.fromList [(),(),()]), ByteCopyNewInit_code c,
    .Assign 8 (.Op .Or [.Const 1,ShiftN .Lsl (.Op .Sub [.Var 9,.Lookup .CurrHeap]) (shift_length c-arch_shift c.arch_width)]),
    .Assign 4 (.Op .Add [real_addr c 2,.Const k,ShiftN .Lsr (.Var 4) 1]),
    .Assign 6 (ShiftN .Lsr (.Var 6) 1), .Assign 9 (.Op .Add [.Var 9,.Const k]),
    .Call none (some ByteCopyAlign_location) [0,6,4,9,8] none]
def WordCopy_code (c : config) : wordLang.prog :=
  .If .Equal 2 (.Imm 0) (.Return 0 [8])
    (list_Seq [.Assign 1 (ShiftN .Lsl (.Var 2) (arch_shift c.arch_width-1)),
      .Assign 3 (.Op .Sub [.Var 6,.Var 4]), .If .Lower 3 (.Reg 1)
        (list_Seq [.Assign 4 (.Op .Add [.Var 4,.Var 1]),.Assign 6 (.Op .Add [.Var 6,.Var 1]),.Call none (some WordCopySub_location) [0,2,4,6,8] none])
        (list_Seq [.Assign 3 (.Op .Sub [.Var 4,.Var 6]),.If .Lower 3 (.Reg 1)
          (.Call none (some WordCopyAdd_location) [0,2,4,6,8] none)
          (.Call none (some WordCopyLoop_location) [0,2,4,6,8] none)])])
def WordCopyLoop_code (c : config) : wordLang.prog :=
  let loads := (List.range 6).map (fun i => .Assign (2*i+1)
    (.Load (.Op .Add [.Var 4,.Const (Int.ofNat (i*arch_bytes c.arch_width))])))
  let stores := (List.range 6).map (fun i => .Store
    (.Op .Add [.Var 6,.Const (Int.ofNat (i*arch_bytes c.arch_width))]) (2*i+1))
  .If .Lower 2 (.Imm 12) (.Call none (some WordCopyAdd_location) [0,2,4,6,8] none)
    (list_Seq (loads ++ stores ++ [.Assign 2 (.Op .Sub [.Var 2,.Const 12]),
      .Assign 4 (.Op .Add [.Var 4,.Const (Int.ofNat (6*arch_bytes c.arch_width))]),
      .Assign 6 (.Op .Add [.Var 6,.Const (Int.ofNat (6*arch_bytes c.arch_width))]),
      .Call none (some WordCopyLoop_location) [0,2,4,6,8] none]))
def WordCopyAdd_code (c : config) : wordLang.prog :=
  .If .Equal 2 (.Imm 0) (.Return 0 [8])
    (list_Seq [.Assign 1 (.Load (.Var 4)),.Store (.Var 6) 1,.Assign 2 (.Op .Sub [.Var 2,.Const 2]),
      .Assign 4 (.Op .Add [.Var 4,.Const (Int.ofNat (arch_bytes c.arch_width))]),
      .Assign 6 (.Op .Add [.Var 6,.Const (Int.ofNat (arch_bytes c.arch_width))]),.Call none (some WordCopyAdd_location) [0,2,4,6,8] none])
def WordCopySub_code (c : config) : wordLang.prog :=
  .If .Equal 2 (.Imm 0) (.Return 0 [8])
    (list_Seq [.Assign 4 (.Op .Sub [.Var 4,.Const (Int.ofNat (arch_bytes c.arch_width))]),
      .Assign 6 (.Op .Sub [.Var 6,.Const (Int.ofNat (arch_bytes c.arch_width))]),.Assign 1 (.Load (.Var 4)),
      .Store (.Var 6) 1,.Assign 2 (.Op .Sub [.Var 2,.Const 2]),.Call none (some WordCopySub_location) [0,2,4,6,8] none])

/- HOL4: stub_names () is the runtime stub name table -/
def stub_names (_ : _root_.Unit) : List (Nat × mlstring) :=
  [(FromList_location, mlit "_FromList"), (FromList1_location, mlit "_FromList1"),
   (RefByte_location, mlit "_RefByte"), (RefArray_location, mlit "_RefArray"),
   (Replicate_location, mlit "_Replicate"), (AnyArith_location, mlit "_AnyArith"),
   (Add_location, mlit "_Add"), (Sub_location, mlit "_Sub"), (Mul_location, mlit "_Mul"),
   (Div_location, mlit "_Div"), (Mod_location, mlit "_Mod"),
   (Compare1_location, mlit "_Compare1"), (Compare_location, mlit "_Compare"),
   (Equal1_location, mlit "_Equal1"), (Equal_location, mlit "_Equal"),
   (LongDiv1_location, mlit "_LongDiv1"), (LongDiv_location, mlit "_LongDiv"),
   (Install_location, mlit "_Install"), (ByteCopyAlign_location, mlit "_ByteCopyAlign"),
   (InstallData_location, mlit "_InstallData"), (Append_location, mlit "_Append"),
   (AppendMainLoop_location, mlit "_AppendMainLoop"), (AppendLenLoop_location, mlit "_AppendLenLoop"),
   (XorLoop_location, mlit "_XorLoop"), (SmallnumDivMod_location, mlit "_SmallnumDivMod"),
   (StringCmpLoop_location, mlit "_StringCmpLoop"), (ScanEq_location, mlit "_ScanEq"),
   (ScanNeq_location, mlit "_ScanNeq"), (MemCopy_location, mlit "_MemCopy"),
   (ByteCopy_location, mlit "_ByteCopy"), (ByteCopyAdd_location, mlit "_ByteCopyAdd"),
   (ByteCopySub_location, mlit "_ByteCopySub"), (ByteCopyNew_location, mlit "_ByteCopyNew"),
   (WordCopy_location, mlit "_WordCopy"), (WordCopyLoop_location, mlit "_WordCopyLoop"),
   (WordCopyAdd_location, mlit "_WordCopyAdd"), (WordCopySub_location, mlit "_WordCopySub"),
   (ByteCopyLoop_location, mlit "_ByteCopyLoop")] ++
   (List.range (data_num_stubs - Bignum_location)).map (fun i => (i + Bignum_location, mlit "_Bignum"))

/- HOL4: stubs data_conf is the list of runtime stubs -/
def stubs (c : config) : List (Nat × Nat × wordLang.prog) :=
  [(FromList_location,4,FromList_code c), (FromList1_location,6,FromList1_code c),
   (RefByte_location,4,RefByte_code c), (RefArray_location,3,RefArray_code c),
   (Replicate_location,5,Replicate_code c), (AnyArith_location,4,AnyArith_code c),
   (Add_location,3,Add_code), (Sub_location,3,Sub_code), (Mul_location,3,Mul_code),
   (Div_location,3,Div_code), (Mod_location,3,Mod_code),
   (Compare1_location,4,Compare1_code c), (Compare_location,3,Compare_code c),
   (Equal1_location,4,Equal1_code c), (Equal_location,3,Equal_code c),
   (LongDiv1_location,7,LongDiv1_code c), (LongDiv_location,4,LongDiv_code c),
   (Install_location,3,Install_code c), (ByteCopyAlign_location,5,ByteCopyAlign_code c),
   (InstallData_location,4,InstallData_code c), (Append_location,3,Append_code c),
   (AppendMainLoop_location,6,AppendMainLoop_code c), (AppendLenLoop_location,3,AppendLenLoop_code c),
   (XorLoop_location,4,XorLoop_code c), (SmallnumDivMod_location,3,SmallnumDivMod_code c),
   (StringCmpLoop_location,6,StringCmpLoop_code c), (ScanEq_location,5,ScanEq_code c),
   (ScanNeq_location,5,ScanNeq_code c), (MemCopy_location,5,MemCopy_code c),
   (ByteCopy_location,6,ByteCopy_code c), (ByteCopyAdd_location,5,ByteCopyAdd_code),
   (ByteCopySub_location,5,ByteCopySub_code), (ByteCopyNew_location,4,ByteCopyNew_code c),
   (WordCopy_location,5,WordCopy_code c), (WordCopyLoop_location,5,WordCopyLoop_code c),
   (WordCopyAdd_location,5,WordCopyAdd_code c), (WordCopySub_location,5,WordCopySub_code c),
   (ByteCopyLoop_location,8,ByteCopyLoop_code c)] ++
   word_bignum.generated_bignum_stubs (arch_width_bits c.arch_width) Bignum_location

/- HOL4: stubs_md data_conf attaches Metadata and Stub annotation to stubs -/
def stubs_md (c : config) : List (Nat × Nat × wordLang.prog × backend_common.metadata) :=
  (stubs c).map (fun (n,a,p) =>
    (n,a,p, Metadata (match (stub_names ()).find? (fun x => x.1 = n) with
      | some x => x.2 | none => mlit "") [.Stub]))

/- HOL4: LoadWord64 c i j = Assign i (Load (Op Add [real_addr c j; Const (&arch_bytes ...)])) -/
def LoadWord64 (c : config) (i j : Nat) : wordLang.prog :=
  .Assign i (.Load (.Op .Add [real_addr c j, .Const (Int.ofNat (arch_bytes c.arch_width))]))

/- HOL4: LoadBignum c header word1 k = list_Seq [Assign ...] -/
def LoadBignum (c : config) (header word1 k : Nat) : wordLang.prog :=
  list_Seq [.Assign word1 (real_addr c k), .Assign header (.Load (.Var word1)),
    .Assign word1 (.Load (.Op .Add [.Var word1, .Const (Int.ofNat (arch_bytes c.arch_width))]))]

/- HOL4: WriteWord64 c header dest i = ... -/
def WriteWord64 (c : config) (header dest i : Nat) : wordLang.prog :=
  list_Seq [.Assign 1 (.Lookup .NextFree),
    .Store (.Op .Add [.Var 1, .Const (Int.ofNat (arch_bytes c.arch_width))]) i,
    .Assign 3 (.Const (Int.ofNat header)), .Store (.Var 1) 3,
    .Set .NextFree (.Op .Add [.Var 1, .Const (Int.ofNat (2 * arch_bytes c.arch_width))]),
    .Assign (adjust_var dest) (.Op .Or [ShiftN .Lsl (.Op .Sub [.Var 1, .Lookup .CurrHeap])
      (shift_length c - arch_shift c.arch_width), .Const 1])]

/- HOL4: WriteWord64_on_32 c header dest i1 i2 = ... -/
def WriteWord64_on_32 (c : config) (header dest i1 i2 : Nat) : wordLang.prog :=
  list_Seq [.Assign 1 (.Lookup .NextFree),
    .Store (.Op .Add [.Var 1, .Const (Int.ofNat (arch_bytes c.arch_width))]) i2,
    .Store (.Op .Add [.Var 1, .Const (Int.ofNat (2 * arch_bytes c.arch_width))]) i1,
    .Assign 3 (.Const (Int.ofNat header)), .Store (.Var 1) 3,
    .Set .NextFree (.Op .Add [.Var 1, .Const (Int.ofNat (3 * arch_bytes c.arch_width))]),
    .Assign (adjust_var dest) (.Op .Or [ShiftN .Lsl (.Op .Sub [.Var 1, .Lookup .CurrHeap])
      (shift_length c - arch_shift c.arch_width), .Const 1])]

/- HOL4: WriteWord32_on_32 c header dest i1 = ... -/
def WriteWord32_on_32 (c : config) (header dest i1 : Nat) : wordLang.prog :=
  list_Seq [.Assign 1 (.Lookup .NextFree),
    .Store (.Op .Add [.Var 1, .Const (Int.ofNat (arch_bytes c.arch_width))]) i1,
    .Assign 3 (.Const (Int.ofNat header)), .Store (.Var 1) 3,
    .Set .NextFree (.Op .Add [.Var 1, .Const (Int.ofNat (2 * arch_bytes c.arch_width))]),
    .Assign (adjust_var dest) (.Op .Or [ShiftN .Lsl (.Op .Sub [.Var 1, .Lookup .CurrHeap])
      (shift_length c - arch_shift c.arch_width), .Const 1])]

/- HOL4: WordOp64_on_32 opw = operation on the two halves of a word -/
def WordOp64_on_32 (opw : backend_common.opw) : wordLang.prog :=
  match opw with
  | .Andw => list_Seq [.Assign 29 (.Const 0), .Assign 27 (.Const 0), .Assign 33 (.Op .And [.Var 13,.Var 23]), .Assign 31 (.Op .And [.Var 11,.Var 21])]
  | .Orw => list_Seq [.Assign 29 (.Const 0), .Assign 27 (.Const 0), .Assign 33 (.Op .Or [.Var 13,.Var 23]), .Assign 31 (.Op .Or [.Var 11,.Var 21])]
  | .Xor => list_Seq [.Assign 29 (.Const 0), .Assign 27 (.Const 0), .Assign 33 (.Op .Xor [.Var 13,.Var 23]), .Assign 31 (.Op .Xor [.Var 11,.Var 21])]
  | .Add => list_Seq [.Assign 29 (.Const 0), .Assign 27 (.Const 0), .Inst (.Arith (.AddCarry 33 13 23 29)), .Inst (.Arith (.AddCarry 31 11 21 29))]
  | .Sub => list_Seq [.Assign 29 (.Const 1), .Assign 27 (.Op .Xor [.Const (-1),.Var 23]), .Inst (.Arith (.AddCarry 33 13 27 29)), .Assign 27 (.Op .Xor [.Const (-1),.Var 21]), .Inst (.Arith (.AddCarry 31 11 27 29))]

/- HOL4: WordShift64_on_32 sh n = shift a 64-bit value represented by two words -/
/- HOL4: WordShift64_on_32 sh n = list_Seq (...) -/
def WordShift64_on_32 (sh : ast.shift) (n : Nat) : wordLang.prog :=
  if sh = .Ror then
    let k := n % 64
    if k < 32 then
      list_Seq [.Assign 33 (.Op .Or [ShiftVar 32 .Lsl 11 (32-k), ShiftVar 32 .Lsr 13 k]),
        .Assign 31 (.Op .Or [ShiftVar 32 .Lsl 13 (32-k), ShiftVar 32 .Lsr 11 k])]
    else
      list_Seq [.Assign 33 (.Op .Or [ShiftVar 32 .Lsl 13 (64-k), ShiftVar 32 .Lsr 11 (k-32)]),
        .Assign 31 (.Op .Or [ShiftVar 32 .Lsl 11 (64-k), ShiftVar 32 .Lsr 13 (k-32)])]
  else if n < 32 then
    match sh with
    | .Lsl => list_Seq [.Assign 33 (ShiftVar 32 .Lsl 13 n),
        .Assign 31 (.Op .Or [ShiftVar 32 .Lsr 13 (32-n), ShiftVar 32 .Lsl 11 n])]
    | .Lsr => list_Seq [.Assign 33 (.Op .Or [ShiftVar 32 .Lsl 11 (32-n), ShiftVar 32 .Lsr 13 n]),
        .Assign 31 (ShiftVar 32 .Lsr 11 n)]
    | .Asr => list_Seq [.Assign 33 (.Op .Or [ShiftVar 32 .Lsl 11 (32-n), ShiftVar 32 .Lsr 13 n]),
        .Assign 31 (ShiftVar 32 .Asr 11 n)]
    | .Ror => .Skip
  else
    match sh with
    | .Lsl => list_Seq [.Assign 33 (.Const 0), .Assign 31 (ShiftVar 32 .Lsl 13 (n-32))]
    | .Lsr => list_Seq [.Assign 33 (ShiftVar 32 .Lsr 11 (n-32)), .Assign 31 (.Const 0)]
    | .Asr => list_Seq [.Assign 33 (ShiftVar 32 .Asr 11 (n-32)), .Assign 31 (ShiftVar 32 .Asr 11 32)]
    | .Ror => .Skip

/- HOL4: WordShiftVar64 sh = variable 64-bit shift -/
def WordShiftVar64 (sh : ast.shift) : wordLang.prog :=
  match sh with
  | .Ror => .Assign 3 (.Shift .Ror (.Var 3) (.Op .And [.Var 5, .Const 63]))
  | _ => .If .Lower 5 (.Imm 64) (.Assign 3 (.Shift sh (.Var 3) (.Var 5)))
      (.Assign 3 (if sh = .Asr then ShiftN .Asr (.Var 3) 63 else .Const 0))

/- HOL4: WordShiftVar64_on_32 sh = variable shift on two words -/
/- HOL4: WordShiftVar64_on_32 sh = list_Seq (...) -/
def WordShiftVar64_on_32 (sh : ast.shift) : wordLang.prog :=
  list_Seq [
    (if sh = .Ror then .Assign 23 (.Op .And [.Var 23, .Const 63])
     else .Seq (.If .Equal 21 (.Imm 0) .Skip (.Assign 23 (.Const 64)))
       (.If .Lower 23 (.Imm 64) .Skip
         (list_Seq ((if sh = .Asr then [] else [.Assign 11 (.Const 0), .Assign 13 (.Const 0)]) ++
           [.Assign 23 (.Const 63)])))),
    .If .Lower 23 (.Imm 32) .Skip
      (list_Seq [WordShift64_on_32 sh 32, .Move 0 [(11,31),(13,33)],
        .Assign 23 (.Op .Sub [.Var 23, .Const 32])]),
    .Assign 33 (if sh = .Lsl then .Shift .Lsl (.Var 13) (.Var 23)
      else .Op .Or [.Shift .Lsr (.Var 13) (.Var 23),
        .Shift .Lsl (ShiftN .Lsl (.Var 11) 1) (.Op .Sub [.Const 31, .Var 23])]),
    .Assign 31 (match sh with
      | .Lsl => .Op .Or [.Shift .Lsl (.Var 11) (.Var 23),
          .Shift .Lsr (ShiftN .Lsr (.Var 13) 1) (.Op .Sub [.Const 31, .Var 23])]
      | .Ror => .Op .Or [.Shift .Lsr (.Var 11) (.Var 23),
          .Shift .Lsl (ShiftN .Lsl (.Var 13) 1) (.Op .Sub [.Const 31, .Var 23])]
      | _ => .Shift sh (.Var 11) (.Var 23))]

/- HOL4: MemEqList c a [] = Assign 1 TRUE_CONST, recursive comparison otherwise -/
def MemEqList (c : config) (a : Int) : List Int → wordLang.prog
  | [] => .Assign 1 (.Const 2)
  | w :: ws => .Seq (.Assign 5 (.Load (.Op .Add [.Var 3, .Const a])))
      (.If .Equal 5 (.Imm w) (MemEqList c (a + Int.ofNat (arch_bytes c.arch_width)) ws) .Skip)

/- HOL4: fp_cmp_inst ... -/
def fp_cmp_inst : fpSem.fp_cmp_t → asm.fp := fun x => match x with
  | .FP_Less => .FPLess 3 0 1 | .FP_LessEqual => .FPLessEqual 3 0 1
  | .FP_Greater => .FPLess 3 1 0 | .FP_GreaterEqual => .FPLessEqual 3 1 0 | .FP_Equal => .FPEqual 3 0 1
/- HOL4: fp_top_inst FP_Fma = FPFma 0 1 2 -/
def fp_top_inst : fpSem.fp_top → asm.fp | .FP_Fma => .FPFma 0 1 2
/- HOL4: fp_bop_inst maps floating point binary operations to instructions -/
def fp_bop_inst : fpSem.fp_bop → asm.fp
  | .FP_Add => .FPAdd 0 0 1 | .FP_Sub => .FPSub 0 0 1 | .FP_Mul => .FPMul 0 0 1 | .FP_Div => .FPDiv 0 0 1
/- HOL4: fp_uop_inst maps floating point unary operations to instructions -/
def fp_uop_inst : fpSem.fp_uop → asm.fp
  | .FP_Neg => .FPNeg 1 0 | .FP_Abs => .FPAbs 1 0 | .FP_Sqrt => .FPSqrt 1 0

/- HOL4: compile_0 data_conf (asm_conf:asm_config) prog =
    let data_conf = (data_conf with
                      <| has_fp_ops := (1 < asm_conf.fp_reg_count);
                         has_fp_tern := (asm_conf.ISA = ARMv7 /\
                                         2 < asm_conf.fp_reg_count) |>)
    in stubs_md data_conf ++ MAP (compile_part data_conf) prog -/
def compile_0 (data_conf : config) (asm_conf : asm.asm_config)
    (prog : List (Nat × Nat × dataLang.prog × backend_common.metadata)) :
    List (Nat × Nat × wordLang.prog × backend_common.metadata) :=
  let data_conf := { data_conf with
    has_fp_ops := 1 < asm_conf.fp_reg_count
    has_fp_tern := asm_conf.ISA = .ARMv7 ∧ 2 < asm_conf.fp_reg_count }
  stubs_md data_conf ++ prog.map (compile_part data_conf)

/- HOL4: compile data_conf word_conf asm_conf prog =
    let data_conf =
      (data_conf with <| has_fp_ops := (1 < asm_conf.fp_reg_count);
                      has_fp_tern := (asm_conf.ISA = ARMv7 /\ 2 < asm_conf.fp_reg_count) |>) in
    let p = stubs_md data_conf ++ MAP (compile_part data_conf) prog in
      word_to_word$compile word_conf (asm_conf:asm_config) p -/
def compile (data_conf : config) (word_conf : word_to_word.config) (asm_conf : asm.asm_config)
    (prog : List (Nat × Nat × dataLang.prog × backend_common.metadata)) :
    List (Option (HOL.num_map Nat)) × List (Nat × Nat × wordLang.prog × backend_common.metadata) :=
  word_to_word.compile word_conf asm_conf (compile_0 data_conf asm_conf prog)

end

/- HOL4: arch_bytes aw = arch_width_bits aw DIV 8 /\ arch_shift aw = shift (arch_width_bits aw) -/
theorem arch_size (aw : asm.arch_width) :
  arch_bytes aw = arch_width_bits aw / 8 ∧ arch_shift aw = (if arch_width_bits aw = 32 then 2 else 3) := by
  cases aw <;> decide

/- HOL4: FromList_location = 7 -/
theorem FromList_location_eq : FromList_location = 7 := by rfl
/- HOL4: FromList1_location = 8 -/
theorem FromList1_location_eq : FromList1_location = 8 := by rfl
/- HOL4: RefByte_location = 9 -/
theorem RefByte_location_eq : RefByte_location = 9 := by rfl
/- HOL4: RefArray_location = 10 -/
theorem RefArray_location_eq : RefArray_location = 10 := by rfl
/- HOL4: Replicate_location = 11 -/
theorem Replicate_location_eq : Replicate_location = 11 := by rfl
/- HOL4: AnyArith_location = 12 -/
theorem AnyArith_location_eq : AnyArith_location = 12 := by rfl
/- HOL4: Add_location = 13 -/
theorem Add_location_eq : Add_location = 13 := by rfl
/- HOL4: Sub_location = 14 -/
theorem Sub_location_eq : Sub_location = 14 := by rfl
/- HOL4: Mul_location = 15 -/
theorem Mul_location_eq : Mul_location = 15 := by rfl
/- HOL4: Div_location = 16 -/
theorem Div_location_eq : Div_location = 16 := by rfl
/- HOL4: Mod_location = 17 -/
theorem Mod_location_eq : Mod_location = 17 := by rfl
/- HOL4: Compare1_location = 18 -/
theorem Compare1_location_eq : Compare1_location = 18 := by rfl
/- HOL4: Compare_location = 19 -/
theorem Compare_location_eq : Compare_location = 19 := by rfl
/- HOL4: Equal1_location = 20 -/
theorem Equal1_location_eq : Equal1_location = 20 := by rfl
/- HOL4: Equal_location = 21 -/
theorem Equal_location_eq : Equal_location = 21 := by rfl
/- HOL4: LongDiv1_location = 22 -/
theorem LongDiv1_location_eq : LongDiv1_location = 22 := by rfl
/- HOL4: LongDiv_location = 23 -/
theorem LongDiv_location_eq : LongDiv_location = 23 := by rfl
/- HOL4: MemCopy_location = 24 -/
theorem MemCopy_location_eq : MemCopy_location = 24 := by rfl
/- HOL4: ByteCopy_location = 25 -/
theorem ByteCopy_location_eq : ByteCopy_location = 25 := by rfl
/- HOL4: ByteCopyAdd_location = 26 -/
theorem ByteCopyAdd_location_eq : ByteCopyAdd_location = 26 := by rfl
/- HOL4: ByteCopySub_location = 27 -/
theorem ByteCopySub_location_eq : ByteCopySub_location = 27 := by rfl
/- HOL4: ByteCopyNew_location = 28 -/
theorem ByteCopyNew_location_eq : ByteCopyNew_location = 28 := by rfl
/- HOL4: Install_location = 29 -/
theorem Install_location_eq : Install_location = 29 := by rfl
/- HOL4: ByteCopyAlign_location = 30 -/
theorem ByteCopyAlign_location_eq : ByteCopyAlign_location = 30 := by rfl
/- HOL4: InstallData_location = 31 -/
theorem InstallData_location_eq : InstallData_location = 31 := by rfl
/- HOL4: ByteCopyLoop_location = 32 -/
theorem ByteCopyLoop_location_eq : ByteCopyLoop_location = 32 := by rfl
/- HOL4: Append_location = 33 -/
theorem Append_location_eq : Append_location = 33 := by rfl
/- HOL4: AppendMainLoop_location = 34 -/
theorem AppendMainLoop_location_eq : AppendMainLoop_location = 34 := by rfl
/- HOL4: AppendLenLoop_location = 35 -/
theorem AppendLenLoop_location_eq : AppendLenLoop_location = 35 := by rfl
/- HOL4: XorLoop_location = 36 -/
theorem XorLoop_location_eq : XorLoop_location = 36 := by rfl
/- HOL4: SmallnumDivMod_location = 37 -/
theorem SmallnumDivMod_location_eq : SmallnumDivMod_location = 37 := by rfl
/- HOL4: StringCmpLoop_location = 38 -/
theorem StringCmpLoop_location_eq : StringCmpLoop_location = 38 := by rfl
/- HOL4: ScanEq_location = 39 -/
theorem ScanEq_location_eq : ScanEq_location = 39 := by rfl
/- HOL4: ScanNeq_location = 40 -/
theorem ScanNeq_location_eq : ScanNeq_location = 40 := by rfl
/- HOL4: WordCopy_location = 41 -/
theorem WordCopy_location_eq : WordCopy_location = 41 := by rfl
/- HOL4: WordCopyLoop_location = 42 -/
theorem WordCopyLoop_location_eq : WordCopyLoop_location = 42 := by rfl
/- HOL4: WordCopyAdd_location = 43 -/
theorem WordCopyAdd_location_eq : WordCopyAdd_location = 43 := by rfl
/- HOL4: WordCopySub_location = 44 -/
theorem WordCopySub_location_eq : WordCopySub_location = 44 := by rfl
/- HOL4: Bignum_location = 45 -/
theorem Bignum_location_eq : Bignum_location = 45 := by rfl

end data_to_word
namespace data_to_word
open HOL dataLang wordLang word_bignum backend_common asm int_bitwise word_depth mlstring
/- HOL4: arg2 vs f x = PMATCH vs [PMATCH_ROW (λ(v1,v2). [v1; v2]) (λ(v1,v2). T) (λ(v1,v2). f v1 v2); PMATCH_ROW (λ_0. _0) (λ_0. T) (λ_0. x)] -/
theorem arg2_pmatch {α β : Type} [Nonempty β] (vs : List α) (f : α → α → β) (x : β) :
    arg2 vs f x = HOL.PMATCH vs [HOL.PMATCH_ROW (fun (v1,v2) => [v1, v2]) (fun _ => True) (fun (v1,v2) => f v1 v2), HOL.PMATCH_ROW (fun z => z) (fun _ => True) (fun _ => x)] := by
  cases vs with
  | nil => simp [arg2, HOL.PMATCH, HOL.PMATCH_ROW, HOL.PMATCH_ROW_COND, HOL.option_some]
  | cons a vs =>
    cases vs with
    | nil => simp [arg2, HOL.PMATCH, HOL.PMATCH_ROW, HOL.PMATCH_ROW_COND, HOL.option_some]
    | cons b vs =>
      cases vs with
      | nil =>
        letI : Nonempty (α × α) := ⟨(a,b)⟩
        have hp := Classical.epsilon_spec (p := HOL.PMATCH_ROW_COND (fun z : α × α => [z.1, z.2]) (fun _ => True) [a,b])
          (show ∃ z : α × α, HOL.PMATCH_ROW_COND (fun z => [z.1,z.2]) (fun _ => True) [a,b] z by exact ⟨(a,b), by simp [HOL.PMATCH_ROW_COND]⟩)
        have hab : [((Classical.epsilon _ : α × α)).1, (Classical.epsilon _ : α × α).2] = [a,b] := hp.1
        have hab' : (Classical.epsilon (HOL.PMATCH_ROW_COND (fun z : α × α => [z.1,z.2]) (fun _ => True) [a,b])).1 = a ∧
            (Classical.epsilon (HOL.PMATCH_ROW_COND (fun z : α × α => [z.1,z.2]) (fun _ => True) [a,b])).2 = b := by simpa using hab
        have ha := hab'.1
        have hb := hab'.2
        simp [arg2, HOL.PMATCH, HOL.PMATCH_ROW, HOL.PMATCH_ROW_COND, HOL.option_some, ha, hb]
      | cons c vs => simp [arg2, HOL.PMATCH, HOL.PMATCH_ROW, HOL.PMATCH_ROW_COND, HOL.option_some]
/- HOL4: arg3 vs f x = PMATCH vs [PMATCH_ROW (λ(v1,v2,v3). [v1; v2; v3]) (λ(v1,v2,v3). T) (λ(v1,v2,v3). f v1 v2 v3); PMATCH_ROW (λ_0. _0) (λ_0. T) (λ_0. x)] -/
theorem arg3_pmatch {α β : Type} [Nonempty β] (vs : List α) (f : α → α → α → β) (x : β) :
    arg3 vs f x = HOL.PMATCH vs [HOL.PMATCH_ROW (fun (v1,v2,v3) => [v1, v2, v3]) (fun _ => True) (fun (v1,v2,v3) => f v1 v2 v3), HOL.PMATCH_ROW (fun z => z) (fun _ => True) (fun _ => x)] := by
  cases vs with
  | nil => simp [arg3, HOL.PMATCH, HOL.PMATCH_ROW, HOL.PMATCH_ROW_COND, HOL.option_some]
  | cons a vs =>
    cases vs with
    | nil => simp [arg3, HOL.PMATCH, HOL.PMATCH_ROW, HOL.PMATCH_ROW_COND, HOL.option_some]
    | cons b vs =>
      cases vs with
      | nil => simp [arg3, HOL.PMATCH, HOL.PMATCH_ROW, HOL.PMATCH_ROW_COND, HOL.option_some]
      | cons c vs =>
        cases vs with
        | nil =>
          letI : Nonempty (α × α × α) := ⟨(a,b,c)⟩
          have hp := Classical.epsilon_spec (p := HOL.PMATCH_ROW_COND (fun z : α × α × α => [z.1, z.2.1, z.2.2]) (fun _ => True) [a,b,c])
            (show ∃ z : α × α × α, HOL.PMATCH_ROW_COND (fun z => [z.1,z.2.1,z.2.2]) (fun _ => True) [a,b,c] z by exact ⟨(a,b,c), by simp [HOL.PMATCH_ROW_COND]⟩)
          have habc : [((Classical.epsilon _ : α × α × α)).1, (Classical.epsilon _ : α × α × α).2.1, (Classical.epsilon _ : α × α × α).2.2] = [a,b,c] := hp.1
          have habc' : (Classical.epsilon (HOL.PMATCH_ROW_COND (fun z : α × α × α => [z.1,z.2.1,z.2.2]) (fun _ => True) [a,b,c])).1 = a ∧
              (Classical.epsilon (HOL.PMATCH_ROW_COND (fun z : α × α × α => [z.1,z.2.1,z.2.2]) (fun _ => True) [a,b,c])).2.1 = b ∧
              (Classical.epsilon (HOL.PMATCH_ROW_COND (fun z : α × α × α => [z.1,z.2.1,z.2.2]) (fun _ => True) [a,b,c])).2.2 = c := by simpa using habc
          simp [arg3, HOL.PMATCH, HOL.PMATCH_ROW, HOL.PMATCH_ROW_COND, HOL.option_some, habc'.1, habc'.2.1, habc'.2.2]
        | cons d vs => simp [arg3, HOL.PMATCH, HOL.PMATCH_ROW, HOL.PMATCH_ROW_COND, HOL.option_some]
/- HOL4: arg4 vs f x = PMATCH vs [PMATCH_ROW (λ(v1,v2,v3,v4). [v1; v2; v3; v4]) (λ(v1,v2,v3,v4). T) (λ(v1,v2,v3,v4). f v1 v2 v3 v4); PMATCH_ROW (λ_0. _0) (λ_0. T) (λ_0. x)] -/
theorem arg4_pmatch {α β : Type} [Nonempty β] (vs : List α) (f : α → α → α → α → β) (x : β) :
    arg4 vs f x = HOL.PMATCH vs [HOL.PMATCH_ROW (fun (v1,v2,v3,v4) => [v1, v2, v3, v4]) (fun _ => True) (fun (v1,v2,v3,v4) => f v1 v2 v3 v4), HOL.PMATCH_ROW (fun z => z) (fun _ => True) (fun _ => x)] := by
  cases vs with
  | nil => simp [arg4, HOL.PMATCH, HOL.PMATCH_ROW, HOL.PMATCH_ROW_COND, HOL.option_some]
  | cons a vs =>
    cases vs with
    | nil => simp [arg4, HOL.PMATCH, HOL.PMATCH_ROW, HOL.PMATCH_ROW_COND, HOL.option_some]
    | cons b vs =>
      cases vs with
      | nil => simp [arg4, HOL.PMATCH, HOL.PMATCH_ROW, HOL.PMATCH_ROW_COND, HOL.option_some]
      | cons c vs =>
        cases vs with
        | nil => simp [arg4, HOL.PMATCH, HOL.PMATCH_ROW, HOL.PMATCH_ROW_COND, HOL.option_some]
        | cons d vs =>
          cases vs with
          | nil =>
            letI : Nonempty (α × α × α × α) := ⟨(a,b,c,d)⟩
            have hp := Classical.epsilon_spec (p := HOL.PMATCH_ROW_COND (fun z : α × α × α × α => [z.1, z.2.1, z.2.2.1, z.2.2.2]) (fun _ => True) [a,b,c,d])
              (show ∃ z : α × α × α × α, HOL.PMATCH_ROW_COND (fun z => [z.1,z.2.1,z.2.2.1,z.2.2.2]) (fun _ => True) [a,b,c,d] z by exact ⟨(a,b,c,d), by simp [HOL.PMATCH_ROW_COND]⟩)
            have habcd : [((Classical.epsilon _ : α × α × α × α)).1, (Classical.epsilon _ : α × α × α × α).2.1, (Classical.epsilon _ : α × α × α × α).2.2.1, (Classical.epsilon _ : α × α × α × α).2.2.2] = [a,b,c,d] := hp.1
            have habcd' : (Classical.epsilon (HOL.PMATCH_ROW_COND (fun z : α × α × α × α => [z.1,z.2.1,z.2.2.1,z.2.2.2]) (fun _ => True) [a,b,c,d])).1 = a ∧
                (Classical.epsilon (HOL.PMATCH_ROW_COND (fun z : α × α × α × α => [z.1,z.2.1,z.2.2.1,z.2.2.2]) (fun _ => True) [a,b,c,d])).2.1 = b ∧
                (Classical.epsilon (HOL.PMATCH_ROW_COND (fun z : α × α × α × α => [z.1,z.2.1,z.2.2.1,z.2.2.2]) (fun _ => True) [a,b,c,d])).2.2.1 = c ∧
                (Classical.epsilon (HOL.PMATCH_ROW_COND (fun z : α × α × α × α => [z.1,z.2.1,z.2.2.1,z.2.2.2]) (fun _ => True) [a,b,c,d])).2.2.2 = d := by simpa using habcd
            simp [arg4, HOL.PMATCH, HOL.PMATCH_ROW, HOL.PMATCH_ROW_COND, HOL.option_some, habcd'.1, habcd'.2.1, habcd'.2.2.1, habcd'.2.2.2]
          | cons e vs => simp [arg4, HOL.PMATCH, HOL.PMATCH_ROW, HOL.PMATCH_ROW_COND, HOL.option_some]
/- HOL4:
(∀c secn op l dest names v1 v2.
     assign_Smallnum c secn op l dest names v1 v2 =
     ((case op of
         SmallAdd => Assign (adjust_var dest) (Op Add [Var (adjust_var v1); Var (adjust_var v2)])
       | SmallSub => Assign (adjust_var dest) (Op Sub [Var (adjust_var v1); Var (adjust_var v2)])
       | SmallMult => SmallnumMul c dest v1 v2
       | SmallDiv => SmallnumDiv c F secn l dest names v1 v2
       | SmallMod => SmallnumDiv c T secn l dest names v1 v2
       | SmallLess => SmallnumCompare Less dest v1 v2
       | SmallLessEq => SmallnumCompare NotLess dest v2 v1
       | SmallGreater => SmallnumCompare Less dest v2 v1
       | SmallGreaterEq => SmallnumCompare NotLess dest v1 v2
       | SmallEqual => SmallnumCompare Equal dest v1 v2),
      l + if ¬c.has_idiv ∧ (op = SmallDiv ∨ op = SmallMod) then 1 else 0)) ∧
  (∀l dest v1. assign_FinaliseCons l dest v1 = (Assign (adjust_var dest) (Var (adjust_var v1)),l)) ∧
  (∀fpu c secn l dest names v1.
     assign_FP_uop fpu c secn l dest names v1 =
     if ¬c.has_fp_ops then (GiveUp,l)
     else if arch_width_bits c.arch_width = 64 then
       case encode_header c word64_tag 1 of
         NONE => (GiveUp,l)
       | SOME header =>
         (list_Seq
            [Assign 3 (Load (Op Add [real_addr c (adjust_var v1); Const (&arch_bytes c.arch_width)]));
             Inst (FP (FPMovFromReg 0 3 3)); Inst (FP (fp_uop_inst fpu)); Inst (FP (FPMovToReg 3 5 1));
             WriteWord64 c header dest 3],l)
     else
       case encode_header c word64_tag 2 of
         NONE => (GiveUp,l)
       | SOME header =>
         (list_Seq
            [Assign 15 (real_addr c (adjust_var v1));
             Assign 11 (Load (Op Add [Var 15; Const (&arch_bytes c.arch_width)]));
             Assign 13 (Load (Op Add [Var 15; Const (2 * &arch_bytes c.arch_width)])); Inst (FP (FPMovFromReg 0 13 11));
             Inst (FP (fp_uop_inst fpu)); Inst (FP (FPMovToReg 5 3 1)); WriteWord64_on_32 c header dest 5 3],l)) ∧
  (∀fpb c secn l dest names v1 v2.
     assign_FP_bop fpb c secn l dest names v1 v2 =
     if ¬c.has_fp_ops then (GiveUp,l)
     else if arch_width_bits c.arch_width = 64 then
       case encode_header c word64_tag 1 of
         NONE => (GiveUp,l)
       | SOME header =>
         (list_Seq
            [Assign 3 (Load (Op Add [real_addr c (adjust_var v1); Const (&arch_bytes c.arch_width)]));
             Assign 5 (Load (Op Add [real_addr c (adjust_var v2); Const (&arch_bytes c.arch_width)]));
             Inst (FP (FPMovFromReg 0 3 3)); Inst (FP (FPMovFromReg 1 5 5)); Inst (FP (fp_bop_inst fpb));
             Inst (FP (FPMovToReg 3 5 0)); WriteWord64 c header dest 3],l)
     else
       case encode_header c word64_tag 2 of
         NONE => (GiveUp,l)
       | SOME header =>
         (list_Seq
            [Assign 15 (real_addr c (adjust_var v1)); Assign 17 (real_addr c (adjust_var v2));
             Assign 11 (Load (Op Add [Var 15; Const (&arch_bytes c.arch_width)]));
             Assign 13 (Load (Op Add [Var 15; Const (2 * &arch_bytes c.arch_width)]));
             Assign 21 (Load (Op Add [Var 17; Const (&arch_bytes c.arch_width)]));
             Assign 23 (Load (Op Add [Var 17; Const (2 * &arch_bytes c.arch_width)])); Inst (FP (FPMovFromReg 0 13 11));
             Inst (FP (FPMovFromReg 1 23 21)); Inst (FP (fp_bop_inst fpb)); Inst (FP (FPMovToReg 5 3 0));
             WriteWord64_on_32 c header dest 5 3],l)) ∧
  (∀fpt c secn l dest names v1 v2 v3.
     assign_FP_top fpt c secn l dest names v1 v2 v3 =
     if ¬c.has_fp_ops ∨ ¬c.has_fp_tern then (GiveUp,l)
     else if arch_width_bits c.arch_width = 64 then
       case encode_header c word64_tag 1 of
         NONE => (GiveUp,l)
       | SOME header =>
         (list_Seq
            [Assign 3 (Load (Op Add [real_addr c (adjust_var v1); Const (&arch_bytes c.arch_width)]));
             Assign 5 (Load (Op Add [real_addr c (adjust_var v2); Const (&arch_bytes c.arch_width)]));
             Assign 7 (Load (Op Add [real_addr c (adjust_var v3); Const (&arch_bytes c.arch_width)]));
             Inst (FP (FPMovFromReg 0 3 3)); Inst (FP (FPMovFromReg 1 5 5)); Inst (FP (FPMovFromReg 2 7 7));
             Inst (FP (fp_top_inst fpt)); Inst (FP (FPMovToReg 3 5 0)); WriteWord64 c header dest 3],l)
     else
       case encode_header c word64_tag 2 of
         NONE => (GiveUp,l)
       | SOME header =>
         (list_Seq
            [Assign 15 (real_addr c (adjust_var v1)); Assign 17 (real_addr c (adjust_var v2));
             Assign 19 (real_addr c (adjust_var v3));
             Assign 11 (Load (Op Add [Var 15; Const (&arch_bytes c.arch_width)]));
             Assign 13 (Load (Op Add [Var 15; Const (2 * &arch_bytes c.arch_width)]));
             Assign 21 (Load (Op Add [Var 17; Const (&arch_bytes c.arch_width)]));
             Assign 23 (Load (Op Add [Var 17; Const (2 * &arch_bytes c.arch_width)]));
             Assign 31 (Load (Op Add [Var 19; Const (&arch_bytes c.arch_width)]));
             Assign 33 (Load (Op Add [Var 19; Const (2 * &arch_bytes c.arch_width)])); Inst (FP (FPMovFromReg 0 13 11));
             Inst (FP (FPMovFromReg 1 23 21)); Inst (FP (FPMovFromReg 2 33 31)); Inst (FP (fp_top_inst fpt));
             Inst (FP (FPMovToReg 5 3 0)); WriteWord64_on_32 c header dest 5 3],l)) ∧
  (∀fpc c secn l dest names v1 v2.
     assign_FP_cmp fpc c secn l dest names v1 v2 =
     if ¬c.has_fp_ops then (GiveUp,l)
     else if arch_width_bits c.arch_width = 64 then
       (list_Seq
          [Assign 3 (Load (Op Add [real_addr c (adjust_var v1); Const (&arch_bytes c.arch_width)]));
           Assign 5 (Load (Op Add [real_addr c (adjust_var v2); Const (&arch_bytes c.arch_width)]));
           Inst (FP (FPMovFromReg 0 3 3)); Inst (FP (FPMovFromReg 1 5 5)); Inst (FP (fp_cmp_inst fpc));
           Assign (adjust_var dest) (ShiftVar (arch_width_bits c.arch_width) Lsl 3 1)],l)
     else
       (list_Seq
          [Assign 15 (real_addr c (adjust_var v1)); Assign 17 (real_addr c (adjust_var v2));
           Assign 11 (Load (Op Add [Var 15; Const (&arch_bytes c.arch_width)]));
           Assign 13 (Load (Op Add [Var 15; Const (2 * &arch_bytes c.arch_width)]));
           Assign 21 (Load (Op Add [Var 17; Const (&arch_bytes c.arch_width)]));
           Assign 23 (Load (Op Add [Var 17; Const (2 * &arch_bytes c.arch_width)])); Inst (FP (FPMovFromReg 0 13 11));
           Inst (FP (FPMovFromReg 1 23 21)); Inst (FP (fp_cmp_inst fpc));
           Assign (adjust_var dest) (ShiftVar (arch_width_bits c.arch_width) Lsl 3 1)],l)) ∧
  (∀c secn l dest names v1 v2 v3.
     assign_Install c secn l dest names v1 v2 v3 =
     (list_Seq
        [BignumHalt (adjust_var v3); Assign 1 (Lookup BitmapBuffer); Assign 3 (Op Sub [Lookup BitmapBufferEnd; Var 1]);
         Assign 5 (ShiftVar (arch_width_bits c.arch_width) Lsr (adjust_var v3) 1);
         Assign 3 (ShiftVar (arch_width_bits c.arch_width) Lsr 3 (arch_shift c.arch_width));
         If Lower 3 (Reg 5) GiveUp Skip; Assign 1 (Lookup CodeBuffer); Assign 3 (Op Sub [Lookup CodeBufferEnd; Var 1]);
         Assign 5 (real_addr c (adjust_var v1));
         Assign 5 (ShiftN Lsr (Load (Var 5)) (arch_width_bits c.arch_width − arch_shift c.arch_width − c.len_size));
         Assign 5 (Op Sub [Var 5; Const (&arch_bytes c.arch_width)]); If Lower 3 (Reg 5) GiveUp Skip;
         Assign 1 (Lookup BitmapBuffer);
         MustTerminate
           (Call (SOME ([adjust_var dest],adjust_sets (get_names names),Skip,secn,l)) (SOME InstallData_location)
              [1; adjust_var v2; adjust_var v1] NONE)],l + 1)) ∧
  (∀p c secn l dest names v.
     assign_EqualConst p c secn l dest names v =
     case part_to_words c LN p 0 of
       NONE => (Assign (adjust_var dest) FALSE_CONST,l)
     | SOME ((T,w),v11) =>
       ((case p of
           Con v6 v7 => Skip
         | Int v8 =>
           If Test (adjust_var v) (Imm 1) (Assign (adjust_var dest) FALSE_CONST)
             (list_Seq
                [Assign 1 FALSE_CONST; Assign 3 (real_addr c (adjust_var v)); MemEqList c 0 (MAP SND v11);
                 Assign (adjust_var dest) (Var 1)])
         | Str v9 =>
           list_Seq
             [Assign 1 FALSE_CONST; Assign 3 (real_addr c (adjust_var v)); MemEqList c 0 (MAP SND v11);
              Assign (adjust_var dest) (Var 1)]
         | W64 v10 =>
           list_Seq
             [Assign 1 FALSE_CONST; Assign 3 (Op Add [real_addr c (adjust_var v); Const (&arch_bytes c.arch_width)]);
              MemEqList c 0 (MAP SND (TL v11)); Assign (adjust_var dest) (Var 1)]),l)
     | SOME ((F,w),v11) =>
       (If Equal (adjust_var v) (Imm w) (Assign (adjust_var dest) TRUE_CONST) (Assign (adjust_var dest) FALSE_CONST),l)) ∧
  (∀ffi_index c secn l dest names v1 v2.
     assign_FFI ffi_index c secn l dest names v1 v2 =
     if ¬c.call_empty_ffi ∧ ffi_index = «» then (Assign (adjust_var dest) Unit,l)
     else
       (let
          addr1 = real_addr c (adjust_var v1);
          header1 = Load addr1;
          k = arch_width_bits c.arch_width − arch_shift c.arch_width − c.len_size;
          fakelen1 = ShiftN Lsr header1 k;
          addr2 = real_addr c (adjust_var v2);
          header2 = Load addr2;
          fakelen2 = ShiftN Lsr header2 k
        in
          (list_Seq
             [Assign 1 (Op Add [addr1; Const (&arch_bytes c.arch_width)]);
              Assign 3 (Op Sub [fakelen1; Const (&arch_bytes c.arch_width)]);
              Assign 5 (if ffi_index = «» then FALSE_CONST else Op Add [addr2; Const (&arch_bytes c.arch_width)]);
              Assign 7 (if ffi_index = «» then FALSE_CONST else Op Sub [fakelen2; Const (&arch_bytes c.arch_width)]);
              FFI ffi_index 1 3 5 7 (adjust_sets (case names of NONE => LN | SOME names => names));
              Assign (adjust_var dest) Unit],l))) ∧
  (∀c secn l dest names v.
     assign_WordToInt c secn l dest names v =
     (let
        len = if arch_width_bits c.arch_width < 64 then 2 else 1
      in
        case encode_header c 3 len of
          NONE => (GiveUp,l)
        | SOME header =>
          if len = 1 then
            (list_Seq
               [LoadWord64 c 3 (adjust_var v); Assign 1 (ShiftN Lsr (Var 3) 62);
                If Equal 1 (Imm 0) (Assign (adjust_var dest) (ShiftN Lsl (Var 3) 1)) (WriteWord64 c header dest 3)],l)
          else
            case encode_header c 3 1 of
              NONE => (GiveUp,l)
            | SOME header1 =>
              (list_Seq
                 [Assign 15 (real_addr c (adjust_var v));
                  Assign 13 (Load (Op Add [Var 15; Const (&arch_bytes c.arch_width)]));
                  Assign 11 (Load (Op Add [Var 15; Const (2 * &arch_bytes c.arch_width)]));
                  If NotEqual 13 (Imm 0) (WriteWord64_on_32 c header dest 13 11)
                    (list_Seq
                       [Assign 1 (ShiftN Lsr (Var 11) 30);
                        If Equal 1 (Imm 0) (Assign (adjust_var dest) (ShiftN Lsl (Var 11) 1))
                          (WriteWord32_on_32 c header1 dest 11)])],l))) ∧
  (∀c secn l dest names v1.
     assign_WordFromInt c secn l dest names v1 =
     (let
        len = if arch_width_bits c.arch_width < 64 then 2 else 1
      in
        case encode_header c word64_tag len of
          NONE => (GiveUp,l)
        | SOME header =>
          (if len = 1 then
             Seq
               (If Test (adjust_var v1) (Imm 1) (Assign 3 (ShiftN Asr (Var (adjust_var v1)) 1))
                  (Seq (LoadBignum c 1 3 (adjust_var v1))
                     (If Test 1 (Imm 16) Skip (Assign 3 (Op Sub [FALSE_CONST; Var 3]))))) (WriteWord64 c header dest 3)
           else
             If Test (adjust_var v1) (Imm 1)
               (list_Seq
                  [Assign 3 (ShiftN Asr (Var (adjust_var v1)) 1); Assign 5 (ShiftN Asr (Var (adjust_var v1)) 31);
                   WriteWord64_on_32 c header dest 3 5])
               (list_Seq
                  [Assign 1 (real_addr c (adjust_var v1)); Assign 3 (Load (Var 1));
                   Assign 5 (Load (Op Add [Var 1; Const (&arch_bytes c.arch_width)]));
                   Assign 7 (ShiftVar (arch_width_bits c.arch_width) Lsr 3 (arch_width_bits c.arch_width − c.len_size));
                   If Equal 7 (Imm 1)
                     (If Test 3 (Imm 16) (Seq (Assign 9 FALSE_CONST) (WriteWord64_on_32 c header dest 5 9))
                        (Seq (Assign 9 (Const (-1)))
                           (Seq (Assign 5 (Op Sub [FALSE_CONST; Var 5])) (WriteWord64_on_32 c header dest 5 9))))
                     (If Test 3 (Imm 16)
                        (Seq (Assign 9 (Load (Op Add [Var 1; Const (2 * &arch_bytes c.arch_width)])))
                           (WriteWord64_on_32 c header dest 5 9))
                        (list_Seq
                           [Assign 11 FALSE_CONST; Assign 13 (Const 1);
                            Assign 9 (Load (Op Add [Var 1; Const (2 * &arch_bytes c.arch_width)]));
                            Assign 5 (Op Xor [Const (-1); Var 5]); Assign 9 (Op Xor [Const (-1); Var 9]);
                            Inst (Arith (AddCarry 15 11 5 13)); Inst (Arith (AddCarry 19 11 9 13));
                            WriteWord64_on_32 c header dest 15 19]))]),l))) ∧
  (∀b c secn l dest names v1.
     assign_WordFromWord b c secn l dest names v1 =
     if b then
       (list_Seq
          [Assign 1 (real_addr c (adjust_var v1));
           Assign 1
             (Load
                (Op Add
                   [Var 1;
                    Const (&if c.arch_width = Arch32 then 2 * arch_bytes c.arch_width else arch_bytes c.arch_width)]));
           Assign 1 (Op And [Var 1; Const 255]);
           Assign (adjust_var dest) (ShiftVar (arch_width_bits c.arch_width) Lsl 1 1)],l)
     else
       (let
          len = if arch_width_bits c.arch_width < 64 then 2 else 1
        in
          case encode_header c word64_tag len of
            NONE => (GiveUp,l)
          | SOME header =>
            if len = 1 then (list_Seq [Assign 3 (ShiftN Lsr (Var (adjust_var v1)) 1); WriteWord64 c header dest 3],l)
            else
              (list_Seq
                 [Assign 5 (ShiftN Lsr (Var (adjust_var v1)) 1); Assign 3 FALSE_CONST;
                  WriteWord64_on_32 c header dest 5 3],l))) ∧
  (∀sh c secn l dest names v1 v2.
     assign_WordShiftVarW64 sh c secn l dest names v1 v2 =
     ((case encode_header c word64_tag (if arch_width_bits c.arch_width < 64 then 2 else 1) of
         NONE => GiveUp
       | SOME header =>
         if arch_width_bits c.arch_width < 64 then
           list_Seq
             [Assign 15 (real_addr c (adjust_var v1));
              Assign 11 (Load (Op Add [Var 15; Const (&arch_bytes c.arch_width)]));
              Assign 13 (Load (Op Add [Var 15; Const (2 * &arch_bytes c.arch_width)]));
              Assign 17 (real_addr c (adjust_var v2));
              Assign 21 (Load (Op Add [Var 17; Const (&arch_bytes c.arch_width)]));
              Assign 23 (Load (Op Add [Var 17; Const (2 * &arch_bytes c.arch_width)])); WordShiftVar64_on_32 sh;
              WriteWord64_on_32 c header dest 33 31]
         else
           list_Seq
             [LoadWord64 c 3 (adjust_var v1); LoadWord64 c 5 (adjust_var v2); WordShiftVar64 sh;
              WriteWord64 c header dest 3]),l)) ∧
  (∀sh c secn l dest names v1 v2.
     assign_WordShiftVarW8 sh c secn l dest names v1 v2 =
     (list_Seq
        [Assign 1 (ShiftN Lsr (Var (adjust_var v2)) 1);
         if sh = Ror then Assign 1 (Op And [Var 1; Const 7]) else If Lower 1 (Imm 8) Skip (Assign 1 (Const 8));
         Assign (adjust_var dest) (ShiftW8 (arch_width_bits c.arch_width) sh (Var (adjust_var v1)) (Var 1))],l)) ∧
  (∀sh n c secn l dest names v1.
     assign_WordShiftW64 sh n c secn l dest names v1 =
     (let
        len = if arch_width_bits c.arch_width < 64 then 2 else 1
      in
        case encode_header c word64_tag len of
          NONE => (GiveUp,l)
        | SOME header =>
          (if len = 1 then
             list_Seq
               [LoadWord64 c 3 (adjust_var v1); Assign 3 (ShiftVar (arch_width_bits c.arch_width) sh 3 n);
                WriteWord64 c header dest 3]
           else
             list_Seq
               [Assign 15 (real_addr c (adjust_var v1));
                Assign 11 (Load (Op Add [Var 15; Const (&arch_bytes c.arch_width)]));
                Assign 13 (Load (Op Add [Var 15; Const (2 * &arch_bytes c.arch_width)])); WordShift64_on_32 sh n;
                WriteWord64_on_32 c header dest 33 31],l))) ∧
  (∀sh n c secn l dest names v1.
     assign_WordShiftW8 sh n c secn l dest names v1 =
     (Assign (adjust_var dest)
        (case sh of
           Lsl =>
             ShiftN Lsr (ShiftN Lsl (Var (adjust_var v1)) (arch_width_bits c.arch_width − 9 + MIN n 8))
               (arch_width_bits c.arch_width − 9)
         | Lsr => ShiftN Lsl (ShiftN Lsr (Var (adjust_var v1)) (MIN n 8 + 1)) 1
         | Asr =>
           ShiftN Lsl
             (ShiftN Lsr (ShiftN Asr (ShiftN Lsl (Var (adjust_var v1)) (arch_width_bits c.arch_width − 9)) (MIN n 8))
                (arch_width_bits c.arch_width − 8)) 1
         | Ror =>
           (let
              n = n MOD 8
            in
              Op Or
                [ShiftN Lsl (ShiftVar (arch_width_bits c.arch_width) Lsr (adjust_var v1) (n + 1)) 1;
                 ShiftN Lsr
                   (ShiftVar (arch_width_bits c.arch_width) Lsl (adjust_var v1) (arch_width_bits c.arch_width − 1 − n))
                   (arch_width_bits c.arch_width − 9)])),l)) ∧
  (∀opw c secn l dest names v1 v2.
     assign_WordOpW64 opw c secn l dest names v1 v2 =
     if arch_width_bits c.arch_width = 64 then
       case encode_header c word64_tag 1 of
         NONE => (GiveUp,l)
       | SOME header =>
         (Seq
            (Assign 3
               (Op (case opw of Andw => And | Orw => Or | Xor => Xor | Add => Add | Sub => Sub)
                  [Load (Op Add [real_addr c (adjust_var v1); Const (&arch_bytes c.arch_width)]);
                   Load (Op Add [real_addr c (adjust_var v2); Const (&arch_bytes c.arch_width)])]))
            (WriteWord64 c header dest 3),l)
     else
       case encode_header c word64_tag 2 of
         NONE => (GiveUp,l)
       | SOME header =>
         (list_Seq
            [Assign 15 (real_addr c (adjust_var v1)); Assign 17 (real_addr c (adjust_var v2));
             Assign 11 (Load (Op Add [Var 15; Const (&arch_bytes c.arch_width)]));
             Assign 13 (Load (Op Add [Var 15; Const (2 * &arch_bytes c.arch_width)]));
             Assign 21 (Load (Op Add [Var 17; Const (&arch_bytes c.arch_width)]));
             Assign 23 (Load (Op Add [Var 17; Const (2 * &arch_bytes c.arch_width)])); WordOp64_on_32 opw;
             WriteWord64_on_32 c header dest 33 31],l)) ∧
  (∀opw c secn l dest names v1 v2.
     assign_WordOpW8 opw c secn l dest names v1 v2 =
     (Assign (adjust_var dest)
        (case lookup_word_op opw of
           Bitwise op => Op op [Var (adjust_var v1); Var (adjust_var v2)]
         | Carried op' =>
           (let
              k = arch_width_bits c.arch_width − 9
            in
              ShiftN Lsr (ShiftN Lsl (Op op' [Var (adjust_var v1); Var (adjust_var v2)]) k) k)),l)) ∧
  (∀c secn l dest names v1 v2.
     assign_Mod c secn l dest names v1 v2 =
     (if c.has_idiv then
        list_Seq
          [Assign 1 (Op Or [Var (adjust_var v1); Var (adjust_var v2)]);
           If Test 1 (Imm 1)
             (list_Seq
                [if c.has_longdiv then
                   If Less 1 (Imm 0) (SmallDivMod T v1 v2)
                     (list_Seq [Assign 1 FALSE_CONST; Inst (Arith (LongDiv 1 3 1 (adjust_var v1) (adjust_var v2)))])
                 else SmallDivMod T v1 v2; Move 2 [(adjust_var dest,3)]])
             (list_Seq
                [MustTerminate
                   (Call (SOME ([1],adjust_sets (get_names names),Skip,secn,l)) (SOME Mod_location)
                      [adjust_var v1; adjust_var v2] NONE); Move 2 [(adjust_var dest,1)]])]
      else
        list_Seq
          [Assign 1 (Op Or [Var (adjust_var v1); Var (adjust_var v2)]);
           Assign 1 (Op Or [Var 1; ShiftVar (arch_width_bits c.arch_width) Lsr 1 (arch_width_bits c.arch_width − 1)]);
           If Test 1 (Imm 1) (SmallnumDivCall T secn (l + 1) dest names v1 v2)
             (list_Seq
                [MustTerminate
                   (Call (SOME ([1],adjust_sets (get_names names),Skip,secn,l)) (SOME Mod_location)
                      [adjust_var v1; adjust_var v2] NONE); Move 2 [(adjust_var dest,1)]])],l + 2)) ∧
  (∀c secn l dest names v1 v2.
     assign_Div c secn l dest names v1 v2 =
     (if c.has_idiv then
        (let
           signed =
             list_Seq
               [SmallDivMod F v1 v2;
                Assign 5 (ShiftVar (arch_width_bits c.arch_width) Lsr 1 (arch_width_bits c.arch_width − 2));
                If Equal 5 (Imm 1)
                  (MustTerminate
                     (Call (SOME ([1],adjust_sets (get_names names),Skip,secn,l + 1)) (SOME Div_location)
                        [adjust_var v1; adjust_var v2] NONE))
                  (Assign 1 (ShiftVar (arch_width_bits c.arch_width) Lsl 1 1))]
         in
           list_Seq
             [Assign 1 (Op Or [Var (adjust_var v1); Var (adjust_var v2)]);
              If Test 1 (Imm 1)
                (if c.has_div ∨ c.has_longdiv then
                   If Less 1 (Imm 0) signed
                     (list_Seq
                        [if c.has_div then Inst (Arith (Div 1 (adjust_var v1) (adjust_var v2)))
                         else
                           list_Seq [Assign 1 FALSE_CONST; Inst (Arith (LongDiv 1 3 1 (adjust_var v1) (adjust_var v2)))];
                         Assign 1 (ShiftVar (arch_width_bits c.arch_width) Lsl 1 1)])
                 else signed)
                (MustTerminate
                   (Call (SOME ([1],adjust_sets (get_names names),Skip,secn,l)) (SOME Div_location)
                      [adjust_var v1; adjust_var v2] NONE)); Move 2 [(adjust_var dest,1)]])
      else
        list_Seq
          [Assign 1 (Op Or [Var (adjust_var v1); Var (adjust_var v2)]);
           Assign 1 (Op Or [Var 1; ShiftVar (arch_width_bits c.arch_width) Lsr 1 (arch_width_bits c.arch_width − 1)]);
           If Test 1 (Imm 1) (SmallnumDivCall F secn (l + 1) dest names v1 v2)
             (list_Seq
                [MustTerminate
                   (Call (SOME ([1],adjust_sets (get_names names),Skip,secn,l)) (SOME Div_location)
                      [adjust_var v1; adjust_var v2] NONE); Move 2 [(adjust_var dest,1)]])],l + 2)) ∧
  (∀c secn l dest names v1 v2.
     assign_Mult c secn l dest names v1 v2 =
     (if c.has_imul then
        list_Seq
          [Assign 1 (ShiftVar (arch_width_bits c.arch_width) Asr (adjust_var v1) 1);
           Inst (Arith (IMul 1 1 (adjust_var v2) 3));
           Assign 3 (Op Or [Var 3; Var (adjust_var v1); Var (adjust_var v2)]);
           If Test 3 (Imm 1) Skip
             (MustTerminate
                (Call (SOME ([1],adjust_sets (get_names names),Skip,secn,l)) (SOME Mul_location)
                   [adjust_var v1; adjust_var v2] NONE)); Move 2 [(adjust_var dest,1)]]
      else
        list_Seq
          [Assign 1 (Var (adjust_var v1)); Inst (Arith (LongMul 3 1 1 (adjust_var v2)));
           Assign 3 (Op Or [Var 3; Op And [Const 1; Op Or [Var (adjust_var v1); Var (adjust_var v2)]]]);
           Assign 1 (ShiftVar (arch_width_bits c.arch_width) Lsr 1 1);
           If Equal 3 (Imm 0) Skip
             (MustTerminate
                (Call (SOME ([1],adjust_sets (get_names names),Skip,secn,l)) (SOME Mul_location)
                   [adjust_var v1; adjust_var v2] NONE)); Move 2 [(adjust_var dest,1)]],l + 1)) ∧
  (∀c secn l dest names v1 v2.
     assign_Sub c secn l dest names v1 v2 =
     (list_Seq
        [Inst (Arith (SubOverflow 1 (adjust_var v1) (adjust_var v2) 3));
         Assign 3 (Op Or [Var 3; Var (adjust_var v1); Var (adjust_var v2)]);
         If Test 3 (Imm 1) Skip
           (MustTerminate
              (Call (SOME ([1],adjust_sets (get_names names),Skip,secn,l)) (SOME Sub_location)
                 [adjust_var v1; adjust_var v2] NONE)); Move 2 [(adjust_var dest,1)]],l + 1)) ∧
  (∀c secn l dest names v1 v2.
     assign_Add c secn l dest names v1 v2 =
     (list_Seq
        [Inst (Arith (AddOverflow 1 (adjust_var v1) (adjust_var v2) 3));
         Assign 3 (Op Or [Var 3; Var (adjust_var v1); Var (adjust_var v2)]);
         If Test 3 (Imm 1) Skip
           (MustTerminate
              (Call (SOME ([1],adjust_sets (get_names names),Skip,secn,l)) (SOME Add_location)
                 [adjust_var v1; adjust_var v2] NONE)); Move 2 [(adjust_var dest,1)]],l + 1)) ∧
  (∀c secn l dest names tag v1.
     assign_TagEq c secn l dest names tag v1 =
     if tag < 2 ** arch_width_bits c.arch_width DIV 4 then
       (list_Seq
          [Assign 1 (Var (adjust_var v1));
           If Test (adjust_var v1) (Imm 1) Skip
             (Assign 1
                (let v = adjust_var v1; h = Load (real_addr c v) in ShiftN Lsr (Op And [h; Const (tag_mask c)]) 3));
           If Equal 1 (Imm (&(2 * tag))) (Assign (adjust_var dest) TRUE_CONST) (Assign (adjust_var dest) FALSE_CONST)],l)
     else (Assign (adjust_var dest) FALSE_CONST,l)) ∧
  (∀c secn l dest names len v1.
     assign_LenEq c secn l dest names len v1 =
     if len = 0 then
       (list_Seq
          [Assign 1 FALSE_CONST;
           If Test (adjust_var v1) (Imm 1) Skip
             (Assign 1 (ShiftN Lsr (Load (real_addr c (adjust_var v1))) (arch_width_bits c.arch_width − c.len_size)));
           If Equal 1 (Imm 0) (Assign (adjust_var dest) TRUE_CONST) (Assign (adjust_var dest) FALSE_CONST)],l)
     else if len < 2 ** c.len_bits − 1 then
       (Seq (Assign 1 (Op And [Var (adjust_var v1); Const (all_ones (c.len_bits + 1) 0)]))
          (If Equal 1 (Imm (int_or (ptr_bits c 0 len) 1)) (Assign (adjust_var dest) TRUE_CONST)
             (Assign (adjust_var dest) FALSE_CONST)),l)
     else if len < 2 ** arch_width_bits c.arch_width then
       (list_Seq
          [Assign 1 FALSE_CONST;
           If Test (adjust_var v1) (Imm 1) Skip
             (Assign 1
                (let
                   addr = real_addr c (adjust_var v1);
                   header = Load addr;
                   k = arch_width_bits c.arch_width − c.len_size;
                   len = ShiftN Lsr header k
                 in
                   len));
           If Equal 1 (Imm (&len)) (Assign (adjust_var dest) TRUE_CONST) (Assign (adjust_var dest) FALSE_CONST)],l)
     else (Assign (adjust_var dest) FALSE_CONST,l)) ∧
  (∀c secn l dest names tag len v1.
     assign_TagLenEq c secn l dest names tag len v1 =
     if len = 0 ∧ ¬is_exn_tag tag then
       if tag < 2 ** arch_width_bits c.arch_width DIV 4 then
         (If Equal (adjust_var v1) (Imm (&(2 * tag))) (Assign (adjust_var dest) TRUE_CONST)
            (Assign (adjust_var dest) FALSE_CONST),l)
       else (Assign (adjust_var dest) FALSE_CONST,l)
     else if tag < 2 ** c.tag_bits − 1 ∧ len < 2 ** c.len_bits − 1 then
       (Seq (Assign 1 (Op And [Var (adjust_var v1); Const (all_ones (small_shift_length c) 0)]))
          (If Equal 1 (Imm (int_or (ptr_bits c tag len) 1)) (Assign (adjust_var dest) TRUE_CONST)
             (Assign (adjust_var dest) FALSE_CONST)),l)
     else
       case encode_header c (4 * tag) len of
         NONE => (Assign (adjust_var dest) FALSE_CONST,l)
       | SOME h =>
         (list_Seq
            [Assign 1 FALSE_CONST; If Test (adjust_var v1) (Imm 1) Skip (Assign 1 (Load (real_addr c (adjust_var v1))));
             If Equal 1 (Imm (&h)) (Assign (adjust_var dest) TRUE_CONST) (Assign (adjust_var dest) FALSE_CONST)],l)) ∧
  (∀c secn l dest names v1.
     assign_LengthByte c secn l dest names v1 =
     (Assign (adjust_var dest)
        (let
           addr = real_addr c (adjust_var v1);
           header = Load addr;
           k = arch_width_bits c.arch_width − arch_shift c.arch_width − c.len_size;
           fakelen = ShiftN Lsr header k;
           len = Op Sub [fakelen; Const (&arch_bytes c.arch_width)]
         in
           ShiftN Lsl len 1),l)) ∧
  (∀c secn l dest names v1.
     assign_Length c secn l dest names v1 =
     (Assign (adjust_var dest)
        (let
           addr = real_addr c (adjust_var v1);
           header = Load addr;
           k = arch_width_bits c.arch_width − c.len_size;
           len = ShiftN Lsr header k
         in
           ShiftN Lsl len 1),l)) ∧
  (∀c secn l dest names v1.
     assign_LengthBlock c secn l dest names v1 =
     (If Test (adjust_var v1) (Imm 1) (Assign (adjust_var dest) FALSE_CONST)
        (Assign (adjust_var dest)
           (let
              addr = real_addr c (adjust_var v1);
              header = Load addr;
              k = arch_width_bits c.arch_width − c.len_size;
              len = ShiftN Lsr header k
            in
              ShiftN Lsl len 1)),l)) ∧
  (∀c secn l dest names v1 v2.
     assign_LessEq c secn l dest names v1 v2 =
     (list_Seq
        [Assign 1 (Var (adjust_var v1)); Assign 3 (Var (adjust_var v2)); Assign 5 (Op Or [Var 1; Var 3]);
         If Test 5 (Imm 1) Skip
           (Seq
              (MustTerminate
                 (Call (SOME ([1],adjust_sets (get_names names),Skip,secn,l)) (SOME Compare_location) [1; 3] NONE))
              (Assign 3 (Const 1)));
         If NotLess 3 (Reg 1) (Assign (adjust_var dest) TRUE_CONST) (Assign (adjust_var dest) FALSE_CONST)],l + 1)) ∧
  (∀c secn l dest names v1 v2.
     assign_Less c secn l dest names v1 v2 =
     (list_Seq
        [Assign 1 (Var (adjust_var v1)); Assign 3 (Var (adjust_var v2)); Assign 5 (Op Or [Var 1; Var 3]);
         If Test 5 (Imm 1) Skip
           (Seq
              (MustTerminate
                 (Call (SOME ([1],adjust_sets (get_names names),Skip,secn,l)) (SOME Compare_location) [1; 3] NONE))
              (Assign 3 (Const 1)));
         If Less 1 (Reg 3) (Assign (adjust_var dest) TRUE_CONST) (Assign (adjust_var dest) FALSE_CONST)],l + 1)) ∧
  (∀c secn l dest names v1 v2.
     assign_PolyCompare c secn l dest names v1 v2 =
     (list_Seq
        [MustTerminate
           (Call (SOME ([1],adjust_sets (get_names names),Skip,secn,l)) (SOME Equal_location)
              [adjust_var v1; adjust_var v2] NONE); Assign (adjust_var dest) (ShiftN Lsl (Op Sub [Var 1; Const 1]) 1)],
      l + 1)) ∧
  (∀c secn l dest names v1 v2.
     assign_Equal c secn l dest names v1 v2 =
     (list_Seq
        [Assign 1 (Var (adjust_var v1)); Assign 3 (Var (adjust_var v2)); Assign 5 (Op And [Var 1; Var 3]);
         If Test 5 (Imm 1) Skip
           (If Equal 1 (Reg 3) Skip
              (Seq
                 (MustTerminate
                    (Call (SOME ([1],adjust_sets (get_names names),Skip,secn,l)) (SOME Equal_location) [1; 3] NONE))
                 (Assign 3 (Const 1))));
         If Equal 1 (Reg 3) (Assign (adjust_var dest) TRUE_CONST) (Assign (adjust_var dest) FALSE_CONST)],l + 1)) ∧
  (∀c secn l dest names v1 v2.
     assign_BoundsCheckBlock c secn l dest names v1 v2 =
     (list_Seq
        [If Test (adjust_var v1) (Imm 1) (Assign 1 FALSE_CONST)
           (Assign 1
              (let
                 addr = real_addr c (adjust_var v1);
                 header = Load addr;
                 k = arch_width_bits c.arch_width − c.len_size
               in
                 ShiftN Lsr header k)); Assign 3 (ShiftVar (arch_width_bits c.arch_width) Ror (adjust_var v2) 1);
         If Lower 3 (Reg 1) (Assign (adjust_var dest) TRUE_CONST) (Assign (adjust_var dest) FALSE_CONST)],l)) ∧
  (∀c secn l dest names v1 v2.
     assign_BoundsCheckArray c secn l dest names v1 v2 =
     (list_Seq
        [Assign 1
           (let
              addr = real_addr c (adjust_var v1);
              header = Load addr;
              k = arch_width_bits c.arch_width − c.len_size
            in
              ShiftN Lsr header k); Assign 3 (ShiftVar (arch_width_bits c.arch_width) Ror (adjust_var v2) 1);
         If Lower 3 (Reg 1) (Assign (adjust_var dest) TRUE_CONST) (Assign (adjust_var dest) FALSE_CONST)],l)) ∧
  (∀c secn l dest names v1 v2.
     assign_BoundsCheckBit c secn l dest names v1 v2 =
     (list_Seq
        [Assign 1
           (let
              addr = real_addr c (adjust_var v1);
              header = Load addr;
              extra = arch_shift c.arch_width;
              k = arch_width_bits c.arch_width − c.len_size − extra
            in
              ShiftN Lsl (Op Sub [ShiftN Lsr header k; Const (&arch_bytes c.arch_width)]) 3);
         Assign 3 (ShiftVar (arch_width_bits c.arch_width) Ror (adjust_var v2) 1);
         If Lower 3 (Reg 1) (Assign (adjust_var dest) TRUE_CONST) (Assign (adjust_var dest) FALSE_CONST)],l)) ∧
  (∀c secn l dest names leq v1 v2.
     assign_BoundsCheckByte c secn l dest names leq v1 v2 =
     (list_Seq
        [Assign 1
           (let
              addr = real_addr c (adjust_var v1);
              header = Load addr;
              extra = arch_shift c.arch_width;
              k = arch_width_bits c.arch_width − c.len_size − extra
            in
              Op Sub [ShiftN Lsr header k; Const (&arch_bytes c.arch_width)]);
         Assign 3 (ShiftVar (arch_width_bits c.arch_width) Ror (adjust_var v2) 1);
         (if leq then If NotLower 1 (Reg 3) else If Lower 3 (Reg 1)) (Assign (adjust_var dest) TRUE_CONST)
           (Assign (adjust_var dest) FALSE_CONST)],l)) ∧
  (∀l dest test v1 v2.
     assign_WordTest l dest test v1 v2 =
     ((case test of
         Equal =>
           If Equal (adjust_var v1) (Reg (adjust_var v2)) (Assign (adjust_var dest) TRUE_CONST)
             (Assign (adjust_var dest) FALSE_CONST)
       | Compare Lt =>
         If Lower (adjust_var v1) (Reg (adjust_var v2)) (Assign (adjust_var dest) TRUE_CONST)
           (Assign (adjust_var dest) FALSE_CONST)
       | Compare Gt => Skip
       | Compare Leq =>
         If NotLower (adjust_var v2) (Reg (adjust_var v1)) (Assign (adjust_var dest) TRUE_CONST)
           (Assign (adjust_var dest) FALSE_CONST)
       | Compare Geq => Skip
       | AltCompare v5 => Skip),l)) ∧
  (∀l dest v1. assign_BoolNot l dest v1 = (Assign (adjust_var dest) (Op Xor [Var (adjust_var v1); TRUE_CONST]),l)) ∧
  (∀aw allow_neg l dest v.
     assign_IsSmallnum aw allow_neg l dest v =
     (if allow_neg then
        If Test (adjust_var v) (Imm 1) (Assign (adjust_var dest) TRUE_CONST) (Assign (adjust_var dest) FALSE_CONST)
      else
        Seq (Assign 1 (ShiftN Ror (Var (adjust_var v)) (arch_width_bits aw − 1)))
          (If Test 1 (Imm 3) (Assign (adjust_var dest) TRUE_CONST) (Assign (adjust_var dest) FALSE_CONST)),l)) ∧
  (∀l dest v1 v2. assign_PtrEq l dest v1 v2 = (PtrEq (adjust_var dest) (adjust_var v1) (adjust_var v2) 2 0,l)) ∧
  (∀l dest test v1 v2.
     assign_BoolTest l dest test v1 v2 =
     (If Equal (adjust_var v1) (Reg (adjust_var v2)) (Assign (adjust_var dest) TRUE_CONST)
        (Assign (adjust_var dest) FALSE_CONST),l)) ∧
  (∀c secn l dest names tag v1 v2.
     assign_FromList c secn l dest names tag v1 v2 =
     if encode_header c (4 * tag) 0 = NONE then (GiveUp,l)
     else
       (MustTerminate
          (list_Seq
             [Assign 1 (Const (&(16 * tag)));
              Call (SOME ([adjust_var dest],adjust_sets (get_names names),Skip,secn,l)) (SOME FromList_location)
                [adjust_var v1; adjust_var v2; 1] NONE]),l + 1)) ∧
  (∀c secn l dest names v1 v2.
     assign_RefArray c secn l dest names v1 v2 =
     (let
        limit = MIN (2 ** c.len_size) (2 ** arch_width_bits c.arch_width DIV 16)
      in
        (list_Seq
           [BignumHalt (adjust_var v1); Move0 [(1,adjust_var v1)];
            AllocVar c limit (list_insert [v1; v2] (get_names names));
            MustTerminate
              (Call (SOME ([adjust_var dest],adjust_sets (get_names names),Skip,secn,l)) (SOME RefArray_location)
                 [adjust_var v1; adjust_var v2] NONE)],l + 1))) ∧
  (∀c secn l dest names args.
     assign_CopyWord c secn l dest names args =
     case args of
       [] => (Skip,l)
     | [src] => (Skip,l)
     | [src; off] => (Skip,l)
     | [src; off; len] =>
       (case encode_header c 0 0 of
          NONE => (GiveUp,l)
        | SOME header =>
          (let
             limit = MIN (2 ** c.len_size) (2 ** arch_width_bits c.arch_width DIV 16)
           in
             (If Equal (adjust_var len) (Imm 0) (Assign (adjust_var dest) FALSE_CONST)
                (list_Seq
                   [BignumHalt (adjust_var len); Assign 1 (Var (adjust_var len));
                    AllocVar c limit (list_insert args (get_names names)); Assign 1 (Lookup NextFree);
                    Assign 5
                      (Op Or
                         [Const (&header);
                          ShiftN Lsl (Var (adjust_var len)) (arch_width_bits c.arch_width − c.len_size − 1)]);
                    Store (Var 1) 5; Assign 7 (ShiftN Lsr (Var (adjust_var len)) 1); Assign 9 FALSE_CONST;
                    Make_ptr_bits_code c 9 7 3; Assign 13 (Op Add [Var 1; Const (&arch_bytes c.arch_width)]);
                    Set NextFree (Op Add [Var 13; ShiftN Lsl (Var 7) (arch_shift c.arch_width)]);
                    Assign 11 (Op Add [real_addr c (adjust_var src); real_offset c (adjust_var off)]);
                    MustTerminate
                      (Call (SOME ([adjust_var dest],adjust_sets (get_names names),Skip,secn,l))
                         (SOME WordCopy_location) [adjust_var len; 11; 13; 3] NONE)]),l + 1)))
     | [src; off; len; dst] => (Skip,l)
     | [src; off; len; dst; dstoff] =>
       (list_Seq
          [Assign 1 (Op Add [real_addr c (adjust_var src); real_offset c (adjust_var off)]);
           Assign 3 (Op Add [real_addr c (adjust_var dst); real_offset c (adjust_var dstoff)]); Assign 5 Unit;
           MustTerminate
             (Call (SOME ([adjust_var dest],adjust_sets (get_names names),Skip,secn,l)) (SOME WordCopy_location)
                [adjust_var len; 1; 3; 5] NONE)],l + 1)
     | src::off::len::dst::dstoff::v22::v23 => (Skip,l)) ∧
  (∀c secn l dest names args.
     assign_CopyByte c secn l dest names args =
     case args of
       [] => (Skip,l)
     | [v1] => (Skip,l)
     | [v1; v2] => (Skip,l)
     | [v1; v2; v3] =>
       (MustTerminate
          (Call (SOME ([adjust_var dest],adjust_sets (get_names names),Skip,secn,l)) (SOME ByteCopyNew_location)
             [adjust_var v1; adjust_var v2; adjust_var v3] NONE),l + 1)
     | [v1; v2; v3; v4] => (Skip,l)
     | [v1; v2; v3; v4; v5] =>
       (MustTerminate
          (Call (SOME ([adjust_var dest],adjust_sets (get_names names),Skip,secn,l)) (SOME ByteCopy_location)
             [adjust_var v1; adjust_var v2; adjust_var v3; adjust_var v4; adjust_var v5] NONE),l + 1)
     | v1::v2::v3::v4::v5::v27::v28 => (Skip,l)) ∧
  (∀c secn l dest names b cmp v1 v2.
     assign_StringCmp c secn l dest names b cmp v1 v2 =
     (let
        k = arch_width_bits c.arch_width − c.len_size − arch_shift c.arch_width
      in
        (list_Seq
           [Assign 1 (real_addr c (adjust_var v1)); Assign 3 (real_addr c (adjust_var v2));
            Assign 5 (ShiftN Lsr (Load (Var 1)) k); Assign 7 (ShiftN Lsr (Load (Var 3)) k);
            if b then
              If Equal 5 (Reg 7)
                (list_Seq
                   [Assign 11 (Op Add [Var 1; Const (&arch_bytes c.arch_width)]);
                    Assign 13 (Op Add [Var 3; Const (&arch_bytes c.arch_width)]);
                    MustTerminate
                      (Call (SOME ([5; 7],adjust_sets (get_names names),Skip,secn,l)) (SOME StringCmpLoop_location)
                         [11; 13; 7; 7; 7] NONE)]) Skip
            else
              list_Seq
                [Assign 11 (Op Add [Var 1; Const (&arch_bytes c.arch_width)]);
                 Assign 13 (Op Add [Var 3; Const (&arch_bytes c.arch_width)]); Assign 9 (Var 5);
                 If Lower 7 (Reg 5) (Assign 9 (Var 7)) Skip;
                 MustTerminate
                   (Call (SOME ([5; 7],adjust_sets (get_names names),Skip,secn,l)) (SOME StringCmpLoop_location)
                      [11; 13; 9; 5; 7] NONE)]; AssignCmp (adjust_var dest) cmp 5 7],l + 1))) ∧
  (∀c secn l dest names v1 v2.
     assign_XorByte c secn l dest names v1 v2 =
     (list_Seq
        [Assign 1 (real_addr c (adjust_var v1)); Assign 3 (real_addr c (adjust_var v2));
         Assign 5 (SmallLsr (Load (Var 3)) (arch_width_bits c.arch_width − c.len_size));
         Assign 1 (Op Add [Var 1; Const (&arch_bytes c.arch_width)]);
         Assign 3 (Op Add [Var 3; Const (&arch_bytes c.arch_width)]);
         MustTerminate
           (Call (SOME ([adjust_var dest],adjust_sets (get_names names),Skip,secn,l)) (SOME XorLoop_location) [1; 3; 5]
              NONE)],l + 1)) ∧
  (∀c secn l dest names neq start end needle array.
     assign_ScanByte c secn l dest names neq start end needle array =
     (If Lower (adjust_var start) (Reg (adjust_var end))
        (list_Seq
           [Assign 1 (ShiftN Lsr (Var (adjust_var needle)) 1); Assign 3 (real_addr c (adjust_var array));
            Assign 3 (Op Add [Var 3; Const (&arch_bytes c.arch_width); ShiftN Lsr (Var (adjust_var start)) 1]);
            Assign 5 (ShiftN Lsr (Op Sub [Var (adjust_var end); Var (adjust_var start)]) 1);
            Assign 7 (Var (adjust_var start));
            MustTerminate
              (Call (SOME ([adjust_var dest],adjust_sets (get_names names),Skip,secn,l))
                 (SOME (if neq then ScanNeq_location else ScanEq_location)) [1; 3; 5; 7] NONE)])
        (Assign (adjust_var dest) (Var (adjust_var end))),l + 1)) ∧
  (∀c secn l dest names immutable v1 v2.
     assign_RefByte c secn l dest names immutable v1 v2 =
     (Seq (Assign 1 (Const (if immutable then 0 else 16)))
        (MustTerminate
           (Call (SOME ([adjust_var dest],adjust_sets (get_names names),Skip,secn,l)) (SOME RefByte_location)
              [adjust_var v1; adjust_var v2; 1] NONE)),l + 1)) ∧
  (∀ev c secn l dest names arg.
     assign_AllocThunk ev c secn l dest names arg =
     (let
        tag = case ev of Evaluated => 8 + 6 | NotEvaluated => 0 + 6
      in
        case encode_header c tag 1 of
          NONE => (GiveUp,l)
        | SOME header =>
          (list_Seq
             [Set TriggerGC (Op Sub [Lookup TriggerGC; Const (2 * &arch_bytes c.arch_width)]);
              Assign 1 (Op Sub [Lookup EndOfHeap; Const (2 * &arch_bytes c.arch_width)]); Set EndOfHeap (Var 1);
              Assign 3 (Const (&header)); StoreEach c 1 [3; adjust_var arg] 0;
              Assign (adjust_var dest)
                (Op Or
                   [ShiftN Lsl (Op Sub [Var 1; Lookup CurrHeap]) (shift_length c − arch_shift c.arch_width); Const 1])],
           l))) ∧
  (∀c secn l dest names args.
     assign_Ref c secn l dest names args =
     case encode_header c 2 (LENGTH args) of
       NONE => (GiveUp,l)
     | SOME header =>
       (list_Seq
          [Set TriggerGC (Op Sub [Lookup TriggerGC; Const (&arch_bytes c.arch_width * &(LENGTH args + 1))]);
           Assign 1 (Op Sub [Lookup EndOfHeap; Const (&arch_bytes c.arch_width * &(LENGTH args + 1))]);
           Set EndOfHeap (Var 1); Assign 3 (Const (&header)); StoreEach c 1 (3::MAP adjust_var args) 0;
           Assign (adjust_var dest)
             (Op Or [ShiftN Lsl (Op Sub [Var 1; Lookup CurrHeap]) (shift_length c − arch_shift c.arch_width); Const 1])],
        l)) ∧
  (∀c secn l dest names tag args.
     assign_ConsExtend c secn l dest names tag args =
     case args of
       [] => (Skip,l)
     | [old] => (Skip,l)
     | [old; start] => (Skip,l)
     | [old; start; len] => (Skip,l)
     | old::start::len::tot::rest =>
       case encode_header c (4 * tag) 0 of
         NONE => (GiveUp,l)
       | SOME header =>
         (let
            limit = MIN (2 ** c.len_size) (2 ** arch_width_bits c.arch_width DIV 16);
            h = ShiftN Lsl (Var (adjust_var tot)) (arch_width_bits c.arch_width − c.len_size − 1)
          in
            (list_Seq
               [BignumHalt (adjust_var tot); Assign 1 (Var (adjust_var tot));
                AllocVar c limit (list_insert args (get_names names)); Assign 1 (Lookup NextFree);
                Assign 5 (Op Or [h; Const (&header)]); Assign 7 (ShiftN Lsr (Var (adjust_var tot)) 1);
                Assign 9 (Const (&tag)); StoreEach c 1 (5::MAP adjust_var rest) 0; Make_ptr_bits_code c 9 7 3;
                Set NextFree
                  (Op Add [Var 1; Const (&arch_bytes c.arch_width); ShiftN Lsl (Var 7) (arch_shift c.arch_width)]);
                Assign 15 (Var (adjust_var len));
                Assign 13 (Op Add [Var 1; Const (&arch_bytes c.arch_width * &(LENGTH rest + 1))]);
                Assign 11
                  (Op Add
                     [real_addr c (adjust_var old); Const (&arch_bytes c.arch_width);
                      ShiftVar (arch_width_bits c.arch_width) Lsl (adjust_var start) (arch_shift c.arch_width − 1)]);
                If Test 15 (Reg 15) (Assign (adjust_var dest) (Var 3))
                  (list_Seq
                     [MustTerminate
                        (Call (SOME ([adjust_var dest],adjust_sets (get_names names),Skip,secn,l))
                           (SOME MemCopy_location) [15; 11; 13; 3] NONE)])],l + 1))) ∧
  (∀c secn l dest names ps.
     assign_Build c secn l dest names ps =
     case const_parts_to_words c ps of
       NONE => (GiveUp,l)
     | SOME (w,ws) =>
       (list_Seq
          [Assign 1 (Lookup NextFree);
           Assign 3 (ShiftN Lsl (Op Sub [Var 1; Lookup CurrHeap]) (shift_length c − arch_shift c.arch_width));
           StoreAnyConsts (adjust_var dest) 1 3 ws w],l)) ∧
  (∀c secn l dest names v1 v2.
     assign_ConfigGC c secn l dest names v1 v2 =
     (list_Seq
        [SilentFFI c 3 (adjust_sets (get_names names)); Assign 1 FALSE_CONST; Alloc 1 (adjust_sets (get_names names));
         SilentFFI c 3 (adjust_sets (get_names names)); Assign (adjust_var dest) FALSE_CONST],l)) ∧
  (∀c l dest tag args.
     assign_MutCons c l dest tag args =
     case c.gc_kind of
       None => assign_Cons c l dest tag args
     | Simple => assign_Cons c l dest tag args
     | Generational v1 => (GiveUp,l)) ∧
  (∀c l dest tag args.
     assign_Cons c l dest tag args =
     if LENGTH args = 0 ∧ ¬is_exn_tag tag then
       if tag < 2 ** arch_width_bits c.arch_width DIV 4 then (Assign (adjust_var dest) (Const (&(2 * tag))),l)
       else (GiveUp,l)
     else
       case encode_header c (4 * tag) (LENGTH args) of
         NONE => (GiveUp,l)
       | SOME header =>
         (list_Seq
            [Assign 1 (Lookup NextFree); Assign 3 (Const (&header)); StoreEach c 1 (3::MAP adjust_var args) 0;
             Assign (adjust_var dest)
               (Op Or
                  [ShiftN Lsl (Op Sub [Var 1; Lookup CurrHeap]) (shift_length c − arch_shift c.arch_width);
                   Const (get_lowerbits c (ptr_bits c tag (LENGTH args)))]);
             Set NextFree (Op Add [Var 1; Const (&arch_bytes c.arch_width * &(LENGTH args + 1))])],l)) ∧
  (∀c secn l dest names v1 v2.
     assign_ListAppend c secn l dest names v1 v2 =
     case encode_header c 0 2 of
       NONE => (GiveUp,l)
     | SOME header =>
       (MustTerminate
          (Call (SOME ([adjust_var dest],adjust_sets (get_names names),Skip,secn,l)) (SOME Append_location)
             [adjust_var v2; adjust_var v1] NONE),l + 1)) ∧
  (∀c l dest v1 v2 v3.
     assign_UpdateBit c l dest v1 v2 v3 =
     (list_Seq
        [Assign 1 (Op Add [real_addr c (adjust_var v1); real_bit_offset c (adjust_var v2)]);
         Inst (Mem Load8 3 (Addr 1 (&arch_bytes c.arch_width)));
         Assign 5 (Op And [Const 7; ShiftN Lsr (Var (adjust_var v2)) 1]);
         Assign 7
           (Op Or
              [Op And [Var 3; Op Xor [Shift Lsl (Const 1) (Var 5); Const (-1)]];
               Shift Lsl (ShiftN Lsr (Var (adjust_var v3)) 1) (Var 5)]);
         Inst (Mem Store8 7 (Addr 1 (&arch_bytes c.arch_width))); Assign (adjust_var dest) Unit],l)) ∧
  (∀c l dest v1 v2 v3.
     assign_UpdateByte c l dest v1 v2 v3 =
     (list_Seq
        [Assign 1 (Op Add [real_addr c (adjust_var v1); real_byte_offset c (adjust_var v2)]);
         Assign 3 (ShiftN Lsr (Var (adjust_var v3)) 1); Inst (Mem Store8 3 (Addr 1 (&arch_bytes c.arch_width)));
         Assign (adjust_var dest) Unit],l)) ∧
  (∀ev c l dest v1 v2.
     assign_UpdateThunk ev c l dest v1 v2 =
     case ev of
       Evaluated =>
         (case encode_header c (8 + 6) 1 of
            NONE => (GiveUp,l)
          | SOME header =>
            (list_Seq
               [Assign 1 (real_addr c (adjust_var v1)); Assign 3 (Const (&header)); Store (Var 1) 3;
                Store (Op Add [Var 1; Const (&arch_bytes c.arch_width)]) (adjust_var v2); Assign (adjust_var dest) Unit],
             l))
     | NotEvaluated =>
       (Seq (Store (Op Add [real_addr c (adjust_var v1); Const (&arch_bytes c.arch_width)]) (adjust_var v2))
          (Assign (adjust_var dest) Unit),l)) ∧
  (∀c l dest v1 v2 v3.
     assign_Update c l dest v1 v2 v3 =
     (Seq (Store (Op Add [real_addr c (adjust_var v1); real_offset c (adjust_var v2)]) (adjust_var v3))
        (Assign (adjust_var dest) Unit),l)) ∧
  (∀c l dest v1 v2.
     assign_DerefBit c l dest v1 v2 =
     (list_Seq
        [Assign 1 (Op Add [real_addr c (adjust_var v1); real_bit_offset c (adjust_var v2)]);
         Inst (Mem Load8 3 (Addr 1 (&arch_bytes c.arch_width)));
         Assign (adjust_var dest)
           (ShiftN Lsl (Op And [Const 1; Shift Lsr (Var 3) (Op And [Const 7; ShiftN Lsr (Var (adjust_var v2)) 1])]) 1)],
      l)) ∧
  (∀c l dest v1 v2.
     assign_DerefByte c l dest v1 v2 =
     (list_Seq
        [Assign 1 (Op Add [real_addr c (adjust_var v1); real_byte_offset c (adjust_var v2)]);
         Inst (Mem Load8 3 (Addr 1 (&arch_bytes c.arch_width))); Assign (adjust_var dest) (ShiftN Lsl (Var 3) 1)],l)) ∧
  (∀c n l dest v1.
     assign_ElemAt c n l dest v1 =
     (Assign (adjust_var dest)
        (Load (Op Add [real_addr c (adjust_var v1); Const (&arch_bytes c.arch_width * &(n + 1))])),l)) ∧
  (∀c l dest v1 v2.
     assign_El c l dest v1 v2 =
     (Assign (adjust_var dest) (Load (Op Add [real_addr c (adjust_var v1); real_offset c (adjust_var v2)])),l)) ∧
  (∀c n l dest v1.
     assign_SetGlobal c n l dest v1 =
     (Seq (Store (Op Add [Lookup GlobReal; Const (&arch_bytes c.arch_width * &(n + 1))]) (adjust_var v1))
        (Assign (adjust_var dest) Unit),l)) ∧
  (∀c n l dest.
     assign_Global c n l dest =
     (Assign (adjust_var dest) (Load (Op Add [Lookup GlobReal; Const (&arch_bytes c.arch_width * &(n + 1))])),l)) ∧
  (∀c l dest v1.
     assign_SetGlobalsPtr c l dest v1 =
     (Seq (Set Globals (Var (adjust_var v1)))
        (Seq (Set GlobReal (real_addr c (adjust_var v1))) (Assign (adjust_var dest) Unit)),l)) ∧
  ∀i l dest. assign_Const i l dest = (Assign (adjust_var dest) (Const (2 * i)),l)
-/
theorem all_assign_defs {α β : Type} :
  (∀ (c : config) (secn : Nat) (op : backend_common.smallnum_op) (l dest : Nat)
    (names : Option HOL.num_set) (v1 v2 : Nat),
    assign_Smallnum c secn op l dest names v1 v2 =
      (match op with
       | .SmallAdd => .Assign (adjust_var dest) (.Op .Add [.Var (adjust_var v1), .Var (adjust_var v2)])
       | .SmallSub => .Assign (adjust_var dest) (.Op .Sub [.Var (adjust_var v1), .Var (adjust_var v2)])
       | .SmallMult => SmallnumMul c dest v1 v2
       | .SmallDiv => SmallnumDiv c False secn l dest names v1 v2
       | .SmallMod => SmallnumDiv c True secn l dest names v1 v2
       | .SmallLess => SmallnumCompare .Less dest v1 v2
       | .SmallLessEq => SmallnumCompare .NotLess dest v2 v1
       | .SmallGreater => SmallnumCompare .Less dest v2 v1
       | .SmallGreaterEq => SmallnumCompare .NotLess dest v1 v2
       | .SmallEqual => SmallnumCompare .Equal dest v1 v2,
       l + if ¬ c.has_idiv ∧ (op = .SmallDiv ∨ op = .SmallMod) then 1 else 0)) ∧
  (∀ (l dest v1 : Nat),
    assign_FinaliseCons l dest v1 =
      (.Assign (adjust_var dest) (.Var (adjust_var v1)), l)) ∧
  (∀ (fpu : fpSem.fp_uop) (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 : Nat),
    assign_FP_uop fpu c secn l dest names v1 =
      if ¬ c.has_fp_ops then (GiveUp,l)
      else if arch_width_bits c.arch_width = 64 then
        match encode_header c word64_tag 1 with
        | none => (GiveUp,l)
        | some h =>
          (list_Seq [.Assign 3 (.Load (.Op .Add [real_addr c (adjust_var v1), .Const (Int.ofNat (arch_bytes c.arch_width))])),
            .Inst (.FP (.FPMovFromReg 0 3 3)), .Inst (.FP (fp_uop_inst fpu)), .Inst (.FP (.FPMovToReg 3 5 1)),
            WriteWord64 c h dest 3], l)
      else
        match encode_header c word64_tag 2 with
        | none => (GiveUp,l)
        | some h =>
          (list_Seq [.Assign 15 (real_addr c (adjust_var v1)),
            .Assign 11 (.Load (.Op .Add [.Var 15, .Const (Int.ofNat (arch_bytes c.arch_width))])),
            .Assign 13 (.Load (.Op .Add [.Var 15, .Const (Int.ofNat (2*arch_bytes c.arch_width))])),
            .Inst (.FP (.FPMovFromReg 0 13 11)), .Inst (.FP (fp_uop_inst fpu)), .Inst (.FP (.FPMovToReg 5 3 1)),
            WriteWord64_on_32 c h dest 5 3], l)) ∧
  (∀ (fpb : fpSem.fp_bop) (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat),
    assign_FP_bop fpb c secn l dest names v1 v2 =
      if ¬ c.has_fp_ops then (GiveUp,l)
      else if arch_width_bits c.arch_width = 64 then
        match encode_header c word64_tag 1 with
        | none => (GiveUp,l)
        | some h =>
          (list_Seq [.Assign 3 (.Load (.Op .Add [real_addr c (adjust_var v1), .Const (Int.ofNat (arch_bytes c.arch_width))])),
            .Assign 5 (.Load (.Op .Add [real_addr c (adjust_var v2), .Const (Int.ofNat (arch_bytes c.arch_width))])),
            .Inst (.FP (.FPMovFromReg 0 3 3)), .Inst (.FP (.FPMovFromReg 1 5 5)), .Inst (.FP (fp_bop_inst fpb)),
            .Inst (.FP (.FPMovToReg 3 5 0)), WriteWord64 c h dest 3], l)
      else
        match encode_header c word64_tag 2 with
        | none => (GiveUp,l)
        | some h =>
          (list_Seq [.Assign 15 (real_addr c (adjust_var v1)), .Assign 17 (real_addr c (adjust_var v2)),
            .Assign 11 (.Load (.Op .Add [.Var 15, .Const (Int.ofNat (arch_bytes c.arch_width))])),
            .Assign 13 (.Load (.Op .Add [.Var 15, .Const (Int.ofNat (2*arch_bytes c.arch_width))])),
            .Assign 21 (.Load (.Op .Add [.Var 17, .Const (Int.ofNat (arch_bytes c.arch_width))])),
            .Assign 23 (.Load (.Op .Add [.Var 17, .Const (Int.ofNat (2*arch_bytes c.arch_width))])),
            .Inst (.FP (.FPMovFromReg 0 13 11)), .Inst (.FP (.FPMovFromReg 1 23 21)), .Inst (.FP (fp_bop_inst fpb)),
            .Inst (.FP (.FPMovToReg 5 3 0)), WriteWord64_on_32 c h dest 5 3], l)) ∧
  (∀ (fpt : fpSem.fp_top) (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 v3 : Nat),
    assign_FP_top fpt c secn l dest names v1 v2 v3 =
      if ¬ c.has_fp_ops ∨ ¬ c.has_fp_tern then (GiveUp,l)
      else if arch_width_bits c.arch_width = 64 then
        match encode_header c word64_tag 1 with
        | none => (GiveUp,l)
        | some h =>
          (list_Seq [.Assign 3 (.Load (.Op .Add [real_addr c (adjust_var v1), .Const (Int.ofNat (arch_bytes c.arch_width))])),
            .Assign 5 (.Load (.Op .Add [real_addr c (adjust_var v2), .Const (Int.ofNat (arch_bytes c.arch_width))])),
            .Assign 7 (.Load (.Op .Add [real_addr c (adjust_var v3), .Const (Int.ofNat (arch_bytes c.arch_width))])),
            .Inst (.FP (.FPMovFromReg 0 3 3)), .Inst (.FP (.FPMovFromReg 1 5 5)), .Inst (.FP (.FPMovFromReg 2 7 7)),
            .Inst (.FP (fp_top_inst fpt)), .Inst (.FP (.FPMovToReg 3 5 0)), WriteWord64 c h dest 3], l)
      else
        match encode_header c word64_tag 2 with
        | none => (GiveUp,l)
        | some h =>
          (list_Seq [.Assign 15 (real_addr c (adjust_var v1)), .Assign 17 (real_addr c (adjust_var v2)), .Assign 19 (real_addr c (adjust_var v3)),
            .Assign 11 (.Load (.Op .Add [.Var 15, .Const (Int.ofNat (arch_bytes c.arch_width))])),
            .Assign 13 (.Load (.Op .Add [.Var 15, .Const (Int.ofNat (2*arch_bytes c.arch_width))])),
            .Assign 21 (.Load (.Op .Add [.Var 17, .Const (Int.ofNat (arch_bytes c.arch_width))])),
            .Assign 23 (.Load (.Op .Add [.Var 17, .Const (Int.ofNat (2*arch_bytes c.arch_width))])),
            .Assign 31 (.Load (.Op .Add [.Var 19, .Const (Int.ofNat (arch_bytes c.arch_width))])),
            .Assign 33 (.Load (.Op .Add [.Var 19, .Const (Int.ofNat (2*arch_bytes c.arch_width))])),
            .Inst (.FP (.FPMovFromReg 0 13 11)), .Inst (.FP (.FPMovFromReg 1 23 21)), .Inst (.FP (.FPMovFromReg 2 33 31)),
            .Inst (.FP (fp_top_inst fpt)), .Inst (.FP (.FPMovToReg 5 3 0)), WriteWord64_on_32 c h dest 5 3], l)) ∧
  (∀ (fpc : fpSem.fp_cmp_t) (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat),
    assign_FP_cmp fpc c secn l dest names v1 v2 =
      if ¬ c.has_fp_ops then (GiveUp,l)
      else if arch_width_bits c.arch_width = 64 then
        (list_Seq [.Assign 3 (.Load (.Op .Add [real_addr c (adjust_var v1), .Const (Int.ofNat (arch_bytes c.arch_width))])),
          .Assign 5 (.Load (.Op .Add [real_addr c (adjust_var v2), .Const (Int.ofNat (arch_bytes c.arch_width))])),
          .Inst (.FP (.FPMovFromReg 0 3 3)), .Inst (.FP (.FPMovFromReg 1 5 5)), .Inst (.FP (fp_cmp_inst fpc)),
          .Assign (adjust_var dest) (ShiftVar (arch_width_bits c.arch_width) .Lsl 3 1)], l)
      else
        (list_Seq [.Assign 15 (real_addr c (adjust_var v1)), .Assign 17 (real_addr c (adjust_var v2)),
          .Assign 11 (.Load (.Op .Add [.Var 15, .Const (Int.ofNat (arch_bytes c.arch_width))])),
          .Assign 13 (.Load (.Op .Add [.Var 15, .Const (Int.ofNat (2*arch_bytes c.arch_width))])),
          .Assign 21 (.Load (.Op .Add [.Var 17, .Const (Int.ofNat (arch_bytes c.arch_width))])),
          .Assign 23 (.Load (.Op .Add [.Var 17, .Const (Int.ofNat (2*arch_bytes c.arch_width))])),
          .Inst (.FP (.FPMovFromReg 0 13 11)), .Inst (.FP (.FPMovFromReg 1 23 21)), .Inst (.FP (fp_cmp_inst fpc)),
          .Assign (adjust_var dest) (ShiftVar (arch_width_bits c.arch_width) .Lsl 3 1)], l)) ∧
  (∀ (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 v3 : Nat),
    assign_Install c secn l dest names v1 v2 v3 =
      (list_Seq [BignumHalt (adjust_var v3),
        .Assign 1 (.Lookup .BitmapBuffer),
        .Assign 3 (.Op .Sub [.Lookup .BitmapBufferEnd, .Var 1]),
        .Assign 5 (ShiftVar (arch_width_bits c.arch_width) .Lsr (adjust_var v3) 1),
        .Assign 3 (ShiftVar (arch_width_bits c.arch_width) .Lsr 3 (arch_shift c.arch_width)),
        .If .Lower 3 (.Reg 5) GiveUp .Skip,
        .Assign 1 (.Lookup .CodeBuffer),
        .Assign 3 (.Op .Sub [.Lookup .CodeBufferEnd, .Var 1]),
        .Assign 5 (real_addr c (adjust_var v1)),
        .Assign 5 (ShiftN .Lsr (.Load (.Var 5)) (arch_width_bits c.arch_width - arch_shift c.arch_width - c.len_size)),
        .Assign 5 (.Op .Sub [.Var 5, .Const (Int.ofNat (arch_bytes c.arch_width))]),
        .If .Lower 3 (.Reg 5) GiveUp .Skip,
        .Assign 1 (.Lookup .BitmapBuffer),
        .MustTerminate (.Call (some ([adjust_var dest], adjust_sets (get_names names), .Skip, secn, l))
          (some InstallData_location) [1, adjust_var v2, adjust_var v1] none)], l+1)) ∧
  (∀ (p : closLang.const_part) (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v : Nat),
    assign_EqualConst p c secn l dest names v =
      match part_to_words c HOL.LN p 0 with
      | some ((relative,w),words) =>
          if ¬ relative then
            (.If .Equal (adjust_var v) (.Imm w)
              (.Assign (adjust_var dest) (.Const 2))
              (.Assign (adjust_var dest) (.Const 0)), l)
          else
            match p with
            | .Int _ =>
                (.If .Test (adjust_var v) (.Imm 1)
                  (.Assign (adjust_var dest) (.Const 0))
                  (list_Seq [.Assign 1 (.Const 0), .Assign 3 (real_addr c (adjust_var v)),
                    MemEqList c 0 (words.map Prod.snd), .Assign (adjust_var dest) (.Var 1)]), l)
            | .W64 _ =>
                (list_Seq [.Assign 1 (.Const 0),
                  .Assign 3 (.Op .Add [real_addr c (adjust_var v), .Const (Int.ofNat (arch_bytes c.arch_width))]),
                  MemEqList c 0 ((words.drop 1).map Prod.snd), .Assign (adjust_var dest) (.Var 1)], l)
            | .Str _ =>
                (list_Seq [.Assign 1 (.Const 0), .Assign 3 (real_addr c (adjust_var v)),
                  MemEqList c 0 (words.map Prod.snd), .Assign (adjust_var dest) (.Var 1)], l)
            | _ => (.Skip,l)
      | none => (.Assign (adjust_var dest) (.Const 0),l)) ∧
  (∀ (ffi_index : mlstring) (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat),
    assign_FFI ffi_index c secn l dest names v1 v2 =
      if ¬ c.call_empty_ffi ∧ ffi_index = mlit "" then (.Assign (adjust_var dest) Unit,l) else
        let k := arch_width_bits c.arch_width-c.len_size-arch_shift c.arch_width
        (list_Seq [.Assign 1 (.Op .Add [real_addr c (adjust_var v1),.Const (Int.ofNat (arch_bytes c.arch_width))]),
          .Assign 3 (.Op .Sub [ShiftN .Lsr (.Load (real_addr c (adjust_var v1))) k,.Const (Int.ofNat (arch_bytes c.arch_width))]),
          .Assign 5 (if ffi_index = mlit "" then .Const 0 else .Op .Add [real_addr c (adjust_var v2),.Const (Int.ofNat (arch_bytes c.arch_width))]),
          .Assign 7 (if ffi_index = mlit "" then .Const 0 else .Op .Sub [ShiftN .Lsr (.Load (real_addr c (adjust_var v2))) k,.Const (Int.ofNat (arch_bytes c.arch_width))]),
          .FFI ffi_index 1 3 5 7 (adjust_sets (get_names names)),.Assign (adjust_var dest) Unit],l)) ∧
  (∀ (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v : Nat),
    assign_WordToInt c secn l dest names v =
      let len := if arch_width_bits c.arch_width < 64 then 2 else 1
      match encode_header c 3 len with
      | none => (GiveUp,l)
      | some h => if len = 1 then (list_Seq [LoadWord64 c 3 (adjust_var v),.Assign 1 (ShiftN .Lsr (.Var 3) 62),.If .Equal 1 (.Imm 0) (.Assign (adjust_var dest) (ShiftN .Lsl (.Var 3) 1)) (WriteWord64 c h dest 3)],l)
        else
          match encode_header c 3 1 with
          | none => (GiveUp,l)
          | some h1 =>
              (list_Seq [.Assign 15 (real_addr c (adjust_var v)),
                .Assign 13 (.Load (.Op .Add [.Var 15,.Const (Int.ofNat (arch_bytes c.arch_width))])),
                .Assign 11 (.Load (.Op .Add [.Var 15,.Const (Int.ofNat (2*arch_bytes c.arch_width))])),
                .If .NotEqual 13 (.Imm 0) (WriteWord64_on_32 c h dest 13 11)
                  (list_Seq [.Assign 1 (ShiftN .Lsr (.Var 11) 30),
                    .If .Equal 1 (.Imm 0) (.Assign (adjust_var dest) (ShiftN .Lsl (.Var 11) 1))
                      (WriteWord32_on_32 c h1 dest 11)])],l)) ∧
  (∀ (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 : Nat),
    assign_WordFromInt c secn l dest names v1 =
      let len := if arch_width_bits c.arch_width < 64 then 2 else 1
      match encode_header c word64_tag len with
      | none => (GiveUp,l)
      | some h =>
          if len = 1 then
            let small := .Assign 3 (ShiftN .Asr (.Var (adjust_var v1)) 1)
            let big := list_Seq [LoadBignum c 1 3 (adjust_var v1),
              .If .Test 1 (.Imm 16) .Skip (.Assign 3 (.Op .Sub [.Const 0,.Var 3]))]
            (.Seq (.If .Test (adjust_var v1) (.Imm 1) small big) (WriteWord64 c h dest 3), l)
          else
            let small := list_Seq [.Assign 3 (ShiftN .Asr (.Var (adjust_var v1)) 1),
              .Assign 5 (ShiftN .Asr (.Var (adjust_var v1)) 31), WriteWord64_on_32 c h dest 3 5]
            let one_pos := .Seq (.Assign 9 (.Const 0)) (WriteWord64_on_32 c h dest 5 9)
            let one_neg := .Seq (.Assign 9 (.Const (-1)))
              (.Seq (.Assign 5 (.Op .Sub [.Const 0,.Var 5])) (WriteWord64_on_32 c h dest 5 9))
            let long_pos := .Seq (.Assign 9 (.Load (.Op .Add [.Var 1,.Const (Int.ofNat (2*arch_bytes c.arch_width))])))
              (WriteWord64_on_32 c h dest 5 9)
            let long_neg := list_Seq [.Assign 11 (.Const 0), .Assign 13 (.Const 1),
              .Assign 9 (.Load (.Op .Add [.Var 1,.Const (Int.ofNat (2*arch_bytes c.arch_width))])),
              .Assign 5 (.Op .Xor [.Const (-1),.Var 5]), .Assign 9 (.Op .Xor [.Const (-1),.Var 9]),
              .Inst (.Arith (.AddCarry 15 11 5 13)), .Inst (.Arith (.AddCarry 19 11 9 13)),
              WriteWord64_on_32 c h dest 15 19]
            let big := list_Seq [.Assign 1 (real_addr c (adjust_var v1)),
              .Assign 3 (.Load (.Var 1)),
              .Assign 5 (.Load (.Op .Add [.Var 1,.Const (Int.ofNat (arch_bytes c.arch_width))])),
              .Assign 7 (ShiftVar (arch_width_bits c.arch_width) .Lsr 3 (arch_width_bits c.arch_width-c.len_size)),
              .If .Equal 7 (.Imm 1) (.If .Test 3 (.Imm 16) one_pos one_neg)
                (.If .Test 3 (.Imm 16) long_pos long_neg)]
            (.If .Test (adjust_var v1) (.Imm 1) small big, l)) ∧
  (∀ (b : Prop) (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 : Nat),
    assign_WordFromWord b c secn l dest names v1 =
      if b then (list_Seq [.Assign 1 (real_addr c (adjust_var v1)),.Assign 1 (.Load (.Op .Add [.Var 1,.Const (Int.ofNat (if c.arch_width = .Arch32 then 2*arch_bytes c.arch_width else arch_bytes c.arch_width))])),
        .Assign 1 (.Op .And [.Var 1,.Const 255]),.Assign (adjust_var dest) (ShiftVar (arch_width_bits c.arch_width) .Lsl 1 1)],l)
      else let len := if arch_width_bits c.arch_width < 64 then 2 else 1
           match encode_header c word64_tag len with
           | none => (GiveUp,l)
           | some h => (if len = 1 then (list_Seq [.Assign 3 (ShiftN .Lsr (.Var (adjust_var v1)) 1),WriteWord64 c h dest 3],l)
             else (list_Seq [.Assign 5 (ShiftN .Lsr (.Var (adjust_var v1)) 1),.Assign 3 (.Const 0),WriteWord64_on_32 c h dest 5 3],l))) ∧
  (∀ (sh : ast.shift) (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat),
    assign_WordShiftVarW64 sh c secn l dest names v1 v2 =
      let len := if arch_width_bits c.arch_width < 64 then 2 else 1
      match encode_header c word64_tag len with
      | none => (GiveUp,l)
      | some h => (if len = 2 then list_Seq [.Assign 15 (real_addr c (adjust_var v1)),.Assign 11 (.Load (.Op .Add [.Var 15,.Const (Int.ofNat (arch_bytes c.arch_width))])),
          .Assign 13 (.Load (.Op .Add [.Var 15,.Const (Int.ofNat (2*arch_bytes c.arch_width))])),.Assign 17 (real_addr c (adjust_var v2)),
          .Assign 21 (.Load (.Op .Add [.Var 17,.Const (Int.ofNat (arch_bytes c.arch_width))])),.Assign 23 (.Load (.Op .Add [.Var 17,.Const (Int.ofNat (2*arch_bytes c.arch_width))])),
          WordShiftVar64_on_32 sh,WriteWord64_on_32 c h dest 33 31]
        else list_Seq [LoadWord64 c 3 (adjust_var v1),LoadWord64 c 5 (adjust_var v2),WordShiftVar64 sh,WriteWord64 c h dest 3], l)) ∧
  (∀ (sh : ast.shift) (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat),
    assign_WordShiftVarW8 sh c secn l dest names v1 v2 =
      (list_Seq [.Assign 1 (ShiftN .Lsr (.Var (adjust_var v2)) 1),
        (if sh = .Ror then .Assign 1 (.Op .And [.Var 1,.Const 7]) else .If .Lower 1 (.Imm 8) .Skip (.Assign 1 (.Const 8))),
        .Assign (adjust_var dest) (ShiftW8 (arch_width_bits c.arch_width) sh (.Var (adjust_var v1)) (.Var 1))], l)) ∧
  (∀ (sh : ast.shift) (n : Nat) (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 : Nat),
    assign_WordShiftW64 sh n c secn l dest names v1 =
      let len := if arch_width_bits c.arch_width < 64 then 2 else 1
      match encode_header c word64_tag len with
      | none => (GiveUp,l)
      | some h => (if len = 1 then list_Seq [LoadWord64 c 3 (adjust_var v1),.Assign 3 (ShiftVar (arch_width_bits c.arch_width) sh 3 n),WriteWord64 c h dest 3]
          else list_Seq [.Assign 15 (real_addr c (adjust_var v1)),.Assign 11 (.Load (.Op .Add [.Var 15,.Const (Int.ofNat (arch_bytes c.arch_width))])),
            .Assign 13 (.Load (.Op .Add [.Var 15,.Const (Int.ofNat (2*arch_bytes c.arch_width))])),WordShift64_on_32 sh n,WriteWord64_on_32 c h dest 33 31], l)) ∧
  (∀ (sh : ast.shift) (n : Nat) (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 : Nat),
    assign_WordShiftW8 sh n c secn l dest names v1 =
      let bits := arch_width_bits c.arch_width
      (.Assign (adjust_var dest) (match sh with
        | .Lsl => ShiftN .Lsr
            (ShiftN .Lsl (.Var (adjust_var v1)) (bits - 9 + min n 8)) (bits - 9)
        | .Lsr => ShiftN .Lsl
            (ShiftN .Lsr (.Var (adjust_var v1)) (min n 8 + 1)) 1
        | .Asr => ShiftN .Lsl
            (ShiftN .Lsr
              (ShiftN .Asr (ShiftN .Lsl (.Var (adjust_var v1)) (bits - 9)) (min n 8))
              (bits - 8)) 1
        | .Ror =>
            let k := n % 8
            .Op .Or [
              ShiftN .Lsl (ShiftVar bits .Lsr (adjust_var v1) (k + 1)) 1,
              ShiftN .Lsr (ShiftVar bits .Lsl (adjust_var v1) (bits - 1 - k)) (bits - 9)]), l)) ∧
  (∀ (opw : backend_common.opw) (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat),
    assign_WordOpW64 opw c secn l dest names v1 v2 =
      if arch_width_bits c.arch_width = 64 then
        match encode_header c word64_tag 1 with
        | none => (GiveUp,l)
        | some h => (.Seq (.Assign 3 (.Op (match opw with | .Andw => .And | .Orw => .Or | .Xor => .Xor | .Add => .Add | .Sub => .Sub)
            [.Load (.Op .Add [real_addr c (adjust_var v1),.Const (Int.ofNat (arch_bytes c.arch_width))]),
             .Load (.Op .Add [real_addr c (adjust_var v2),.Const (Int.ofNat (arch_bytes c.arch_width))])]))
            (WriteWord64 c h dest 3), l)
      else match encode_header c word64_tag 2 with
        | none => (GiveUp,l)
        | some h => (list_Seq [.Assign 15 (real_addr c (adjust_var v1)),.Assign 17 (real_addr c (adjust_var v2)),
          .Assign 11 (.Load (.Op .Add [.Var 15,.Const (Int.ofNat (arch_bytes c.arch_width))])),
          .Assign 13 (.Load (.Op .Add [.Var 15,.Const (Int.ofNat (2*arch_bytes c.arch_width))])),
          .Assign 21 (.Load (.Op .Add [.Var 17,.Const (Int.ofNat (arch_bytes c.arch_width))])),
          .Assign 23 (.Load (.Op .Add [.Var 17,.Const (Int.ofNat (2*arch_bytes c.arch_width))])),
          WordOp64_on_32 opw, WriteWord64_on_32 c h dest 33 31], l)) ∧
  (∀ (opw : backend_common.opw) (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat),
    assign_WordOpW8 opw c secn l dest names v1 v2 =
      (.Assign (adjust_var dest) (match lookup_word_op opw with
        | .Bitwise op => .Op op [.Var (adjust_var v1),.Var (adjust_var v2)]
        | .Carried op => let k := arch_width_bits c.arch_width - 9
          ShiftN .Lsr (ShiftN .Lsl (.Op op [.Var (adjust_var v1),.Var (adjust_var v2)]) k) k), l)) ∧
  (∀ (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat),
    assign_Mod c secn l dest names v1 v2 =
      if c.has_idiv then
        (list_Seq [.Assign 1 (.Op .Or [.Var (adjust_var v1), .Var (adjust_var v2)]),
          .If .Test 1 (.Imm 1)
            (list_Seq [if c.has_longdiv then
                .If .Less 1 (.Imm 0) (SmallDivMod True v1 v2)
                  (list_Seq [.Assign 1 (.Const 0), .Inst (.Arith (.LongDiv 1 3 1 (adjust_var v1) (adjust_var v2)))])
              else SmallDivMod True v1 v2,
              .Move 2 [(adjust_var dest,3)]])
            (list_Seq [.MustTerminate (.Call (some ([1], adjust_sets (get_names names), .Skip, secn, l))
                (some Mod_location) [adjust_var v1, adjust_var v2] none), .Move 2 [(adjust_var dest,1)]])], l+2)
      else
        (list_Seq [.Assign 1 (.Op .Or [.Var (adjust_var v1), .Var (adjust_var v2)]),
          .Assign 1 (.Op .Or [.Var 1, ShiftVar (arch_width_bits c.arch_width) .Lsr 1 (arch_width_bits c.arch_width - 1)]),
          .If .Test 1 (.Imm 1)
            (SmallnumDivCall True secn (l+1) dest names v1 v2)
            (list_Seq [.MustTerminate (.Call (some ([1], adjust_sets (get_names names), .Skip, secn, l))
                (some Mod_location) [adjust_var v1, adjust_var v2] none), .Move 2 [(adjust_var dest,1)]])], l+2)) ∧
  (∀ (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat),
    assign_Div c secn l dest names v1 v2 =
      let signed := list_Seq [SmallDivMod False v1 v2,
        .Assign 5 (ShiftVar (arch_width_bits c.arch_width) .Lsr 1 (arch_width_bits c.arch_width - 2)),
        .If .Equal 5 (.Imm 1)
          (.MustTerminate (.Call (some ([1], adjust_sets (get_names names), .Skip, secn, l+1))
            (some Div_location) [adjust_var v1, adjust_var v2] none))
          (.Assign 1 (ShiftVar (arch_width_bits c.arch_width) .Lsl 1 1))]
      if c.has_idiv then
        (list_Seq [.Assign 1 (.Op .Or [.Var (adjust_var v1), .Var (adjust_var v2)]),
          .If .Test 1 (.Imm 1)
            (if c.has_div ∨ c.has_longdiv then
              .If .Less 1 (.Imm 0) signed
                (list_Seq [if c.has_div then .Inst (.Arith (.Div 1 (adjust_var v1) (adjust_var v2)))
                  else list_Seq [.Assign 1 (.Const 0), .Inst (.Arith (.LongDiv 1 3 1 (adjust_var v1) (adjust_var v2)))],
                  .Assign 1 (ShiftVar (arch_width_bits c.arch_width) .Lsl 1 1)])
              else signed)
            (.MustTerminate (.Call (some ([1], adjust_sets (get_names names), .Skip, secn, l))
              (some Div_location) [adjust_var v1, adjust_var v2] none)),
          .Move 2 [(adjust_var dest,1)]], l+2)
      else
        (list_Seq [.Assign 1 (.Op .Or [.Var (adjust_var v1), .Var (adjust_var v2)]),
          .Assign 1 (.Op .Or [.Var 1, ShiftVar (arch_width_bits c.arch_width) .Lsr 1 (arch_width_bits c.arch_width - 1)]),
          .If .Test 1 (.Imm 1)
            (SmallnumDivCall False secn (l+1) dest names v1 v2)
            (list_Seq [.MustTerminate (.Call (some ([1], adjust_sets (get_names names), .Skip, secn, l))
                (some Div_location) [adjust_var v1, adjust_var v2] none), .Move 2 [(adjust_var dest,1)]])], l+2)) ∧
  (∀ (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat),
    assign_Mult c secn l dest names v1 v2 =
      ((if c.has_imul then list_Seq [.Assign 1 (ShiftVar (arch_width_bits c.arch_width) .Asr (adjust_var v1) 1),
          .Inst (.Arith (.IMul 1 1 (adjust_var v2) 3)), .Assign 3 (.Op .Or [.Var 3,.Var (adjust_var v1),.Var (adjust_var v2)]),
          .If .Test 3 (.Imm 1) .Skip (.MustTerminate (.Call (some ([1],adjust_sets (get_names names),.Skip,secn,l)) (some Mul_location) [adjust_var v1,adjust_var v2] none)),
          .Move 2 [(adjust_var dest,1)]]
        else list_Seq [.Assign 1 (.Var (adjust_var v1)), .Inst (.Arith (.LongMul 3 1 1 (adjust_var v2))),
          .Assign 3 (.Op .Or [.Var 3,.Op .And [.Const 1,.Op .Or [.Var (adjust_var v1),.Var (adjust_var v2)]]]),
          .Assign 1 (ShiftVar (arch_width_bits c.arch_width) .Lsr 1 1), .If .Equal 3 (.Imm 0) .Skip
            (.MustTerminate (.Call (some ([1],adjust_sets (get_names names),.Skip,secn,l)) (some Mul_location) [adjust_var v1,adjust_var v2] none)),
          .Move 2 [(adjust_var dest,1)]]), l+1)) ∧
  (∀ (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat),
    assign_Sub c secn l dest names v1 v2 =
      (list_Seq [.Inst (.Arith (.SubOverflow 1 (adjust_var v1) (adjust_var v2) 3)),
        .Assign 3 (.Op .Or [.Var 3,.Var (adjust_var v1),.Var (adjust_var v2)]),
        .If .Test 3 (.Imm 1) .Skip (.MustTerminate (.Call (some ([1],adjust_sets (get_names names),.Skip,secn,l)) (some Sub_location) [adjust_var v1,adjust_var v2] none)),
        .Move 2 [(adjust_var dest,1)]], l+1)) ∧
  (∀ (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat),
    assign_Add c secn l dest names v1 v2 =
      (list_Seq [.Inst (.Arith (.AddOverflow 1 (adjust_var v1) (adjust_var v2) 3)),
        .Assign 3 (.Op .Or [.Var 3,.Var (adjust_var v1),.Var (adjust_var v2)]),
        .If .Test 3 (.Imm 1) .Skip (.MustTerminate (.Call (some ([1],adjust_sets (get_names names),.Skip,secn,l)) (some Add_location) [adjust_var v1,adjust_var v2] none)),
        .Move 2 [(adjust_var dest,1)]], l+1)) ∧
  (∀ (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (tag v1 : Nat),
    assign_TagEq c secn l dest names tag v1 =
      if tag < 2^arch_width_bits c.arch_width / 4 then
        (list_Seq [.Assign 1 (.Var (adjust_var v1)), .If .Test (adjust_var v1) (.Imm 1) .Skip
          (.Assign 1 (ShiftN .Lsr (.Op .And [.Load (real_addr c (adjust_var v1)), .Const (tag_mask c)]) 3)),
          .If .Equal 1 (.Imm (Int.ofNat (2*tag))) (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0))], l)
      else (.Assign (adjust_var dest) (.Const 0), l)) ∧
  (∀ (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (len v1 : Nat),
    assign_LenEq c secn l dest names len v1 =
      if len = 0 then
        (list_Seq [.Assign 1 (.Const 0), .If .Test (adjust_var v1) (.Imm 1) .Skip
          (.Assign 1 (ShiftN .Lsr (.Load (real_addr c (adjust_var v1))) (arch_width_bits c.arch_width - c.len_size))),
          .If .Equal 1 (.Imm 0) (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0))], l)
      else if len < 2^c.len_bits - 1 then
        (.Seq (.Assign 1 (.Op .And [.Var (adjust_var v1), .Const (all_ones (c.len_bits+1) 0)]))
          (.If .Equal 1 (.Imm (int_or (ptr_bits c 0 len) 1)) (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0))), l)
      else if len < 2^arch_width_bits c.arch_width then
        (list_Seq [.Assign 1 (.Const 0), .If .Test (adjust_var v1) (.Imm 1) .Skip
          (.Assign 1 (ShiftN .Lsr (.Load (real_addr c (adjust_var v1))) (arch_width_bits c.arch_width-c.len_size))),
          .If .Equal 1 (.Imm (Int.ofNat len)) (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0))], l)
      else (.Assign (adjust_var dest) (.Const 0), l)) ∧
  (∀ (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (tag len v1 : Nat),
    assign_TagLenEq c secn l dest names tag len v1 =
      if len = 0 ∧ ¬ backend_common.is_exn_tag tag then
        if tag < 2^arch_width_bits c.arch_width / 4 then
          (.If .Equal (adjust_var v1) (.Imm (Int.ofNat (2*tag))) (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0)), l)
        else (.Assign (adjust_var dest) (.Const 0), l)
      else if tag < 2^c.tag_bits - 1 ∧ len < 2^c.len_bits - 1 then
        (.Seq (.Assign 1 (.Op .And [.Var (adjust_var v1), .Const (all_ones (small_shift_length c) 0)]))
          (.If .Equal 1 (.Imm (int_or (ptr_bits c tag len) 1)) (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0))), l)
      else match encode_header c (4*tag) len with
        | none => (.Assign (adjust_var dest) (.Const 0), l)
        | some h => (list_Seq [.Assign 1 (.Const 0), .If .Test (adjust_var v1) (.Imm 1) .Skip
            (.Assign 1 (.Load (real_addr c (adjust_var v1)))),
          .If .Equal 1 (.Imm (Int.ofNat h)) (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0))], l)) ∧
  (∀ (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 : Nat),
    assign_LengthByte c secn l dest names v1 =
      let fakelen := ShiftN .Lsr (.Load (real_addr c (adjust_var v1)))
        (arch_width_bits c.arch_width - arch_shift c.arch_width - c.len_size)
      (.Assign (adjust_var dest) (ShiftN .Lsl (.Op .Sub [fakelen, .Const (Int.ofNat (arch_bytes c.arch_width))]) 1), l)) ∧
  (∀ (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 : Nat),
    assign_Length c secn l dest names v1 =
      (.Assign (adjust_var dest) (ShiftN .Lsl (ShiftN .Lsr (.Load (real_addr c (adjust_var v1)))
          (arch_width_bits c.arch_width - c.len_size)) 1), l)) ∧
  (∀ (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 : Nat),
    assign_LengthBlock c secn l dest names v1 =
      (.If .Test (adjust_var v1) (.Imm 1) (.Assign (adjust_var dest) (.Const 0))
        (.Assign (adjust_var dest) (ShiftN .Lsl (ShiftN .Lsr (.Load (real_addr c (adjust_var v1)))
          (arch_width_bits c.arch_width - c.len_size)) 1)), l)) ∧
  (∀ (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat),
    assign_LessEq c secn l dest names v1 v2 =
      (list_Seq [.Assign 1 (.Var (adjust_var v1)), .Assign 3 (.Var (adjust_var v2)),
        .Assign 5 (.Op .Or [.Var 1,.Var 3]), .If .Test 5 (.Imm 1) .Skip
          (.Seq (.MustTerminate (.Call (some ([1], adjust_sets (get_names names), .Skip, secn, l))
            (some Compare_location) [1,3] none)) (.Assign 3 (.Const 1))),
        .If .NotLess 3 (.Reg 1) (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0))], l+1)) ∧
  (∀ (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat),
    assign_Less c secn l dest names v1 v2 =
      (list_Seq [.Assign 1 (.Var (adjust_var v1)), .Assign 3 (.Var (adjust_var v2)),
        .Assign 5 (.Op .Or [.Var 1,.Var 3]), .If .Test 5 (.Imm 1) .Skip
          (.Seq (.MustTerminate (.Call (some ([1], adjust_sets (get_names names), .Skip, secn, l))
            (some Compare_location) [1,3] none)) (.Assign 3 (.Const 1))),
        .If .Less 1 (.Reg 3) (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0))], l+1)) ∧
  (∀ (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat),
    assign_PolyCompare c secn l dest names v1 v2 =
      (list_Seq [.MustTerminate (.Call (some ([1], adjust_sets (get_names names), .Skip, secn, l))
          (some Equal_location) [adjust_var v1,adjust_var v2] none),
        .Assign (adjust_var dest) (ShiftN .Lsl (.Op .Sub [.Var 1,.Const 1]) 1)], l+1)) ∧
  (∀ (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat),
    assign_Equal c secn l dest names v1 v2 =
      (list_Seq [.Assign 1 (.Var (adjust_var v1)), .Assign 3 (.Var (adjust_var v2)),
        .Assign 5 (.Op .And [.Var 1,.Var 3]),
        .If .Test 5 (.Imm 1) .Skip
          (.If .Equal 1 (.Reg 3) .Skip
            (.Seq (.MustTerminate (.Call (some ([1], adjust_sets (get_names names), .Skip, secn, l))
              (some Equal_location) [1,3] none)) (.Assign 3 (.Const 1)))),
        .If .Equal 1 (.Reg 3) (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0))], l+1)) ∧
  (∀ (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat),
    assign_BoundsCheckBlock c secn l dest names v1 v2 =
      (list_Seq [.If .Test (adjust_var v1) (.Imm 1) (.Assign 1 (.Const 0))
          (.Assign 1 (ShiftN .Lsr (.Load (real_addr c (adjust_var v1))) (arch_width_bits c.arch_width - c.len_size))),
        .Assign 3 (ShiftVar (arch_width_bits c.arch_width) .Ror (adjust_var v2) 1),
        .If .Lower 3 (.Reg 1) (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0))], l)) ∧
  (∀ (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat),
    assign_BoundsCheckArray c secn l dest names v1 v2 =
      (list_Seq [.Assign 1 (ShiftN .Lsr (.Load (real_addr c (adjust_var v1))) (arch_width_bits c.arch_width - c.len_size)),
        .Assign 3 (ShiftVar (arch_width_bits c.arch_width) .Ror (adjust_var v2) 1),
        .If .Lower 3 (.Reg 1) (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0))], l)) ∧
  (∀ (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat),
    assign_BoundsCheckBit c secn l dest names v1 v2 =
      (list_Seq [.Assign 1 (ShiftN .Lsl (.Op .Sub [ShiftN .Lsr (.Load (real_addr c (adjust_var v1)))
          (arch_width_bits c.arch_width - c.len_size - arch_shift c.arch_width), .Const (Int.ofNat (arch_bytes c.arch_width))]) 3),
        .Assign 3 (ShiftVar (arch_width_bits c.arch_width) .Ror (adjust_var v2) 1),
        .If .Lower 3 (.Reg 1) (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0))], l)) ∧
  (∀ (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (leq : Prop) (v1 v2 : Nat),
    assign_BoundsCheckByte c secn l dest names leq v1 v2 =
      let h := .Load (real_addr c (adjust_var v1))
      (list_Seq [.Assign 1 (.Op .Sub [ShiftN .Lsr h (arch_width_bits c.arch_width - c.len_size - arch_shift c.arch_width), .Const (Int.ofNat (arch_bytes c.arch_width))]),
        .Assign 3 (ShiftVar (arch_width_bits c.arch_width) .Ror (adjust_var v2) 1),
        (if leq then wordLang.If .NotLower 1 (.Reg 3) else wordLang.If .Lower 3 (.Reg 1))
          (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0))], l)) ∧
  (∀ (l dest : Nat) (test : ast.test) (v1 v2 : Nat),
    assign_WordTest l dest test v1 v2 =
      (match test with
       | .Equal => .If .Equal (adjust_var v1) (.Reg (adjust_var v2))
           (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0))
       | .Compare .Lt => .If .Lower (adjust_var v1) (.Reg (adjust_var v2))
           (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0))
       | .Compare .Leq => .If .NotLower (adjust_var v2) (.Reg (adjust_var v1))
           (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0))
       | _ => .Skip, l)) ∧
  (∀ (l dest v1 : Nat),
    assign_BoolNot l dest v1 =
      (.Assign (adjust_var dest) (.Op .Xor [.Var (adjust_var v1), .Const 2]), l)) ∧
  (∀ (aw : asm.arch_width) (allow_neg : Prop) (l dest v : Nat),
    assign_IsSmallnum aw allow_neg l dest v =
      ((if allow_neg then wordLang.If .Test (adjust_var v) (.Imm 1)
          (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0))
        else wordLang.Seq (.Assign 1 (ShiftN .Ror (.Var (adjust_var v)) (arch_width_bits aw - 1)))
          (wordLang.If .Test 1 (.Imm 3) (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0)))), l)) ∧
  (∀ (l dest v1 v2 : Nat),
    assign_PtrEq l dest v1 v2 =
      (.PtrEq (adjust_var dest) (adjust_var v1) (adjust_var v2) 2 0, l)) ∧
  (∀ (l dest : Nat) (test : ast.test) (v1 v2 : Nat),
    assign_BoolTest l dest test v1 v2 =
      (.If .Equal (adjust_var v1) (.Reg (adjust_var v2))
        (.Assign (adjust_var dest) (.Const 2)) (.Assign (adjust_var dest) (.Const 0)), l)) ∧
  (∀ (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (tag v1 v2 : Nat),
    assign_FromList c secn l dest names tag v1 v2 =
      if encode_header c (4*tag) 0 |>.isNone then (GiveUp,l)
      else (.MustTerminate (list_Seq [.Assign 1 (.Const (Int.ofNat (16*tag))),
        .Call (some ([adjust_var dest], adjust_sets (get_names names), .Skip, secn, l))
          (some FromList_location) [adjust_var v1,adjust_var v2,1] none]), l+1)) ∧
  (∀ (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat),
    assign_RefArray c secn l dest names v1 v2 =
      (list_Seq [BignumHalt (adjust_var v1), .Move 0 [(1,adjust_var v1)],
        AllocVar c (min (2^c.len_size) (2^arch_width_bits c.arch_width / 16)) (sptree.list_insert [v1,v2] (get_names names)),
        .MustTerminate (.Call (some ([adjust_var dest], adjust_sets (get_names names), .Skip, secn, l))
          (some RefArray_location) [adjust_var v1, adjust_var v2] none)], l+1)) ∧
  (∀ (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (args : List Nat),
    assign_CopyWord c secn l dest names args =
      match args with
      | [src,off,len,dst,dstoff] =>
          (list_Seq [.Assign 1 (.Op .Add [real_addr c (adjust_var src), real_offset c (adjust_var off)]),
            .Assign 3 (.Op .Add [real_addr c (adjust_var dst), real_offset c (adjust_var dstoff)]),
            .Assign 5 Unit, .MustTerminate (.Call (some ([adjust_var dest], adjust_sets (get_names names), .Skip, secn, l))
              (some WordCopy_location) [adjust_var len,1,3,5] none)], l+1)
      | [src,off,len] =>
          match encode_header c 0 0 with
          | none => (GiveUp,l)
          | some header =>
              let limit := min (2^c.len_size) (2^arch_width_bits c.arch_width / 16)
              (list_Seq [.If .Equal (adjust_var len) (.Imm 0) (.Assign (adjust_var dest) (.Const 0))
                  (list_Seq [BignumHalt (adjust_var len), .Assign 1 (.Var (adjust_var len)),
                    AllocVar c limit (sptree.list_insert args (get_names names)), .Assign 1 (.Lookup .NextFree),
                    .Assign 5 (.Op .Or [.Const (Int.ofNat header),
                      ShiftN .Lsl (.Var (adjust_var len)) (arch_width_bits c.arch_width - c.len_size - 1)]),
                    .Store (.Var 1) 5, .Assign 7 (ShiftN .Lsr (.Var (adjust_var len)) 1),
                    .Assign 9 (.Const 0), Make_ptr_bits_code c 9 7 3,
                    .Assign 13 (.Op .Add [.Var 1, .Const (Int.ofNat (arch_bytes c.arch_width))]),
                    .Set .NextFree (.Op .Add [.Var 13, ShiftN .Lsl (.Var 7) (arch_shift c.arch_width)]),
                    .Assign 11 (.Op .Add [real_addr c (adjust_var src), real_offset c (adjust_var off)]),
                    .MustTerminate (.Call (some ([adjust_var dest], adjust_sets (get_names names), .Skip, secn, l))
                      (some WordCopy_location) [adjust_var len,11,13,3] none)])], l+1)
      | _ => (Skip,l)) ∧
  (∀ (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (args : List Nat),
    assign_CopyByte c secn l dest names args =
      match args with
      | [v1,v2,v3,v4,v5] => (.MustTerminate (.Call (some ([adjust_var dest], adjust_sets (get_names names), .Skip, secn, l)) (some ByteCopy_location) (args.map adjust_var) none), l+1)
      | [v1,v2,v3] => (.MustTerminate (.Call (some ([adjust_var dest], adjust_sets (get_names names), .Skip, secn, l)) (some ByteCopyNew_location) (args.map adjust_var) none), l+1)
      | _ => (Skip,l)) ∧
  (∀ (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (b : Prop) (cmp : ast.opb) (v1 v2 : Nat),
    assign_StringCmp c secn l dest names b cmp v1 v2 =
      let k := arch_width_bits c.arch_width - c.len_size - arch_shift c.arch_width
      (list_Seq [.Assign 1 (real_addr c (adjust_var v1)), .Assign 3 (real_addr c (adjust_var v2)),
        .Assign 5 (ShiftN .Lsr (.Load (.Var 1)) k), .Assign 7 (ShiftN .Lsr (.Load (.Var 3)) k),
        (if b then .If .Equal 5 (.Reg 7)
          (list_Seq [.Assign 11 (.Op .Add [.Var 1, .Const (Int.ofNat (arch_bytes c.arch_width))]),
            .Assign 13 (.Op .Add [.Var 3, .Const (Int.ofNat (arch_bytes c.arch_width))]),
            .MustTerminate (.Call (some ([5,7], adjust_sets (get_names names), .Skip, secn, l))
              (some StringCmpLoop_location) [11,13,7,7,7] none)]) .Skip
        else list_Seq [.Assign 11 (.Op .Add [.Var 1, .Const (Int.ofNat (arch_bytes c.arch_width))]),
          .Assign 13 (.Op .Add [.Var 3, .Const (Int.ofNat (arch_bytes c.arch_width))]), .Assign 9 (.Var 5),
          .If .Lower 7 (.Reg 5) (.Assign 9 (.Var 7)) .Skip,
          .MustTerminate (.Call (some ([5,7], adjust_sets (get_names names), .Skip, secn, l))
            (some StringCmpLoop_location) [11,13,9,5,7] none)]),
        AssignCmp (adjust_var dest) cmp 5 7], l + 1)) ∧
  (∀ (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat),
    assign_XorByte c secn l dest names v1 v2 =
      (list_Seq [.Assign 1 (real_addr c (adjust_var v1)), .Assign 3 (real_addr c (adjust_var v2)),
        .Assign 5 (if arch_width_bits c.arch_width - c.len_size = 0 then .Load (.Var 3)
          else ShiftN .Lsr (.Load (.Var 3)) (arch_width_bits c.arch_width - c.len_size)),
        .Assign 1 (.Op .Add [.Var 1, .Const (Int.ofNat (arch_bytes c.arch_width))]),
        .Assign 3 (.Op .Add [.Var 3, .Const (Int.ofNat (arch_bytes c.arch_width))]),
        .MustTerminate (.Call (some ([adjust_var dest], adjust_sets (get_names names), .Skip, secn, l))
          (some XorLoop_location) [1,3,5] none)], l + 1)) ∧
  (∀ (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (neq : Prop)
    (start finish needle array : Nat),
    assign_ScanByte c secn l dest names neq start finish needle array =
      (.If .Lower (adjust_var start) (.Reg (adjust_var finish))
        (list_Seq [.Assign 1 (ShiftN .Lsr (.Var (adjust_var needle)) 1),
          .Assign 3 (real_addr c (adjust_var array)),
          .Assign 3 (.Op .Add [.Var 3, .Const (Int.ofNat (arch_bytes c.arch_width)), ShiftN .Lsr (.Var (adjust_var start)) 1]),
          .Assign 5 (ShiftN .Lsr (.Op .Sub [.Var (adjust_var finish), .Var (adjust_var start)]) 1),
          .Assign 7 (.Var (adjust_var start)),
          .MustTerminate (.Call (some ([adjust_var dest], adjust_sets (get_names names), .Skip, secn, l))
            (some (if neq then ScanNeq_location else ScanEq_location)) [1,3,5,7] none)])
        (.Assign (adjust_var dest) (.Var (adjust_var finish))), l + 1)) ∧
  (∀ (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (immutable : Prop) (v1 v2 : Nat),
    assign_RefByte c secn l dest names immutable v1 v2 =
      (.Seq (.Assign 1 (.Const (if immutable then 0 else 16)))
        (.MustTerminate (.Call (some ([adjust_var dest], adjust_sets (get_names names), .Skip, secn, l))
          (some RefByte_location) [adjust_var v1, adjust_var v2, 1] none)), l + 1)) ∧
  (∀ (ev : ast.thunk_mode) (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (arg : Nat),
    assign_AllocThunk ev c secn l dest names arg =
      let tag := match ev with | .Evaluated => 8 + 6 | .NotEvaluated => 0 + 6
      match encode_header c tag 1 with
      | none => (GiveUp, l)
      | some header =>
          (list_Seq [.Set .TriggerGC (.Op .Sub [.Lookup .TriggerGC, .Const (Int.ofNat (2 * arch_bytes c.arch_width))]),
            .Assign 1 (.Op .Sub [.Lookup .EndOfHeap, .Const (Int.ofNat (2 * arch_bytes c.arch_width))]),
            .Set .EndOfHeap (.Var 1), .Assign 3 (.Const (Int.ofNat header)),
            StoreEach c 1 [3, adjust_var arg] 0,
            .Assign (adjust_var dest) (.Op .Or [ShiftN .Lsl (.Op .Sub [.Var 1, .Lookup .CurrHeap])
              (shift_length c - arch_shift c.arch_width), .Const 1])], l)) ∧
  (∀ (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (args : List Nat),
    assign_Ref c secn l dest names args =
      match encode_header c 2 args.length with
      | none => (GiveUp, l)
      | some header =>
          (list_Seq [.Set .TriggerGC (.Op .Sub [.Lookup .TriggerGC,
              .Const (Int.ofNat (arch_bytes c.arch_width * (args.length + 1)))]),
            .Assign 1 (.Op .Sub [.Lookup .EndOfHeap,
              .Const (Int.ofNat (arch_bytes c.arch_width * (args.length + 1)))]),
            .Set .EndOfHeap (.Var 1), .Assign 3 (.Const (Int.ofNat header)),
            StoreEach c 1 (3 :: args.map adjust_var) 0,
            .Assign (adjust_var dest) (.Op .Or [ShiftN .Lsl (.Op .Sub [.Var 1, .Lookup .CurrHeap])
              (shift_length c - arch_shift c.arch_width), .Const 1])], l)) ∧
  (∀ (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (tag : Nat) (args : List Nat),
    assign_ConsExtend c secn l dest names tag args =
      match args with
      | old :: start :: len :: tot :: rest =>
          match encode_header c (4 * tag) 0 with
          | none => (GiveUp, l)
          | some header =>
              let limit := min (2^c.len_size) (2^arch_width_bits c.arch_width / 16)
              let h := ShiftN .Lsl (.Var (adjust_var tot))
                (arch_width_bits c.arch_width - c.len_size - 1)
              (list_Seq [BignumHalt (adjust_var tot), .Assign 1 (.Var (adjust_var tot)),
                AllocVar c limit (sptree.list_insert args (get_names names)), .Assign 1 (.Lookup .NextFree),
                .Assign 5 (.Op .Or [h, .Const (Int.ofNat header)]),
                .Assign 7 (ShiftN .Lsr (.Var (adjust_var tot)) 1),
                .Assign 9 (.Const (Int.ofNat tag)),
                StoreEach c 1 (5 :: rest.map adjust_var) 0,
                Make_ptr_bits_code c 9 7 3,
                .Set .NextFree (.Op .Add [.Var 1, .Const (Int.ofNat (arch_bytes c.arch_width)),
                  ShiftN .Lsl (.Var 7) (arch_shift c.arch_width)]),
                .Assign 15 (.Var (adjust_var len)),
                .Assign 13 (.Op .Add [.Var 1, .Const (Int.ofNat (arch_bytes c.arch_width * (rest.length + 1)))]),
                .Assign 11 (.Op .Add [real_addr c (adjust_var old), .Const (Int.ofNat (arch_bytes c.arch_width)),
                  ShiftVar (arch_width_bits c.arch_width) .Lsl (adjust_var start) (arch_shift c.arch_width - 1)]),
                .If .Test 15 (.Reg 15) (.Assign (adjust_var dest) (.Var 3))
                  (list_Seq [.MustTerminate (.Call (some ([adjust_var dest], adjust_sets (get_names names), .Skip, secn, l))
                    (some MemCopy_location) [15,11,13,3] none)])], l + 1)
      | _ => (Skip, l)) ∧
  (∀ (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (ps : List closLang.const_part),
    assign_Build c secn l dest names ps =
      match const_parts_to_words c ps with
      | none => (GiveUp,l)
      | some (w,ws) => (list_Seq [.Assign 1 (.Lookup .NextFree),
          .Assign 3 (ShiftN .Lsl (.Op .Sub [.Var 1,.Lookup .CurrHeap]) (shift_length c-arch_shift c.arch_width)),
          StoreAnyConsts (adjust_var dest) 1 3 ws w], l)) ∧
  (∀ (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 : α) (v2 : β),
    assign_ConfigGC c secn l dest names v1 v2 =
      (list_Seq [SilentFFI c 3 (adjust_sets (get_names names)), .Assign 1 (.Const 0),
        .Alloc 1 (adjust_sets (get_names names)), SilentFFI c 3 (adjust_sets (get_names names)),
        .Assign (adjust_var dest) (.Const 0)], l)) ∧
  (∀ (c : config) (l dest tag : Nat) (args : List Nat),
    assign_MutCons c l dest tag args =
      match c.gc_kind with | .Generational _ => (GiveUp, l) | _ => assign_Cons c l dest tag args) ∧
  (∀ (c : config) (l dest tag : Nat) (args : List Nat),
    assign_Cons c l dest tag args =
      if args = [] ∧ ¬ backend_common.is_exn_tag tag then
        if tag < 2 ^ arch_width_bits c.arch_width / 4 then
          (.Assign (adjust_var dest) (.Const (Int.ofNat (2 * tag))), l)
        else (GiveUp, l)
      else match encode_header c (4 * tag) args.length with
        | none => (GiveUp, l)
        | some header =>
          (list_Seq [.Assign 1 (.Lookup .NextFree), .Assign 3 (.Const (Int.ofNat header)),
            StoreEach c 1 (3 :: args.map adjust_var) 0,
            .Assign (adjust_var dest) (.Op .Or [ShiftN .Lsl (.Op .Sub [.Var 1, .Lookup .CurrHeap])
              (shift_length c - arch_shift c.arch_width), .Const (get_lowerbits c (ptr_bits c tag args.length))]),
            .Set .NextFree (.Op .Add [.Var 1, .Const (Int.ofNat (arch_bytes c.arch_width * (args.length + 1)))])], l)) ∧
  (∀ (c : config) (secn l dest : Nat) (names : Option HOL.num_set) (v1 v2 : Nat),
    assign_ListAppend c secn l dest names v1 v2 =
      match encode_header c 0 2 with
      | none => (GiveUp, l)
      | some _ => (.MustTerminate (.Call (some ([adjust_var dest], adjust_sets (get_names names), .Skip, secn, l))
          (some Append_location) [adjust_var v2, adjust_var v1] none), l + 1)) ∧
  (∀ (c : config) (l dest v1 v2 v3 : Nat),
    assign_UpdateBit c l dest v1 v2 v3 =
      (list_Seq [.Assign 1 (.Op .Add [real_addr c (adjust_var v1), real_bit_offset c (adjust_var v2)]),
        .Inst (.Mem .Load8 3 (.Addr 1 (Int.ofNat (arch_bytes c.arch_width)))),
        .Assign 5 (.Op .And [.Const 7, ShiftN .Lsr (.Var (adjust_var v2)) 1]),
        .Assign 7 (.Op .Or [.Op .And [.Var 3, .Op .Xor [.Shift .Lsl (.Const 1) (.Var 5), .Const (-1)]],
          .Shift .Lsl (ShiftN .Lsr (.Var (adjust_var v3)) 1) (.Var 5)]),
        .Inst (.Mem .Store8 7 (.Addr 1 (Int.ofNat (arch_bytes c.arch_width)))),
        .Assign (adjust_var dest) Unit], l)) ∧
  (∀ (c : config) (l dest v1 v2 v3 : Nat),
    assign_UpdateByte c l dest v1 v2 v3 =
      (list_Seq [.Assign 1 (.Op .Add [real_addr c (adjust_var v1), real_byte_offset c (adjust_var v2)]),
        .Assign 3 (ShiftN .Lsr (.Var (adjust_var v3)) 1),
        .Inst (.Mem .Store8 3 (.Addr 1 (Int.ofNat (arch_bytes c.arch_width)))),
        .Assign (adjust_var dest) Unit], l)) ∧
  (∀ (ev : ast.thunk_mode) (c : config) (l dest v1 v2 : Nat),
    assign_UpdateThunk ev c l dest v1 v2 =
      match ev with
      | .NotEvaluated => (.Seq (.Store (.Op .Add [real_addr c (adjust_var v1),
          .Const (Int.ofNat (arch_bytes c.arch_width))]) (adjust_var v2)) (.Assign (adjust_var dest) Unit), l)
      | .Evaluated => match encode_header c (8 + 6) 1 with
          | none => (GiveUp, l)
          | some header => (list_Seq [.Assign 1 (real_addr c (adjust_var v1)),
              .Assign 3 (.Const (Int.ofNat header)), .Store (.Var 1) 3,
              .Store (.Op .Add [.Var 1, .Const (Int.ofNat (arch_bytes c.arch_width))]) (adjust_var v2),
              .Assign (adjust_var dest) Unit], l)) ∧
  (∀ (c : config) (l dest v1 v2 v3 : Nat),
    assign_Update c l dest v1 v2 v3 =
      (.Seq (.Store (.Op .Add [real_addr c (adjust_var v1), real_offset c (adjust_var v2)]) (adjust_var v3))
        (.Assign (adjust_var dest) Unit), l)) ∧
  (∀ (c : config) (l dest v1 v2 : Nat),
    assign_DerefBit c l dest v1 v2 =
      (list_Seq [.Assign 1 (.Op .Add [real_addr c (adjust_var v1), real_bit_offset c (adjust_var v2)]),
        .Inst (.Mem .Load8 3 (.Addr 1 (Int.ofNat (arch_bytes c.arch_width)))),
        .Assign (adjust_var dest) (ShiftN .Lsl (.Op .And [.Const 1,
          .Shift .Lsr (.Var 3) (.Op .And [.Const 7, ShiftN .Lsr (.Var (adjust_var v2)) 1])]) 1)], l)) ∧
  (∀ (c : config) (l dest v1 v2 : Nat),
    assign_DerefByte c l dest v1 v2 =
      (list_Seq [.Assign 1 (.Op .Add [real_addr c (adjust_var v1), real_byte_offset c (adjust_var v2)]),
        .Inst (.Mem .Load8 3 (.Addr 1 (Int.ofNat (arch_bytes c.arch_width)))),
        .Assign (adjust_var dest) (ShiftN .Lsl (.Var 3) 1)], l)) ∧
  (∀ (c : config) (n l dest v1 : Nat),
    assign_ElemAt c n l dest v1 =
      (.Assign (adjust_var dest) (.Load (.Op .Add [real_addr c (adjust_var v1),
          .Const (Int.ofNat (arch_bytes c.arch_width * (n + 1)))])), l)) ∧
  (∀ (c : config) (l dest v1 v2 : Nat),
    assign_El c l dest v1 v2 =
      (.Assign (adjust_var dest) (.Load (.Op .Add [real_addr c (adjust_var v1), real_offset c (adjust_var v2)])), l)) ∧
  (∀ (c : config) (n l dest v1 : Nat),
    assign_SetGlobal c n l dest v1 =
      (.Seq (.Store (.Op .Add [.Lookup .GlobReal,
          .Const (Int.ofNat (arch_bytes c.arch_width * (n + 1)))]) (adjust_var v1))
        (.Assign (adjust_var dest) Unit), l)) ∧
  (∀ (c : config) (n l dest : Nat),
    assign_Global c n l dest =
      (.Assign (adjust_var dest) (.Load (.Op .Add [.Lookup .GlobReal,
        .Const (Int.ofNat (arch_bytes c.arch_width * (n + 1)))])), l)) ∧
  (∀ (c : config) (l dest v1 : Nat),
    assign_SetGlobalsPtr c l dest v1 =
      (.Seq (.Set .Globals (.Var (adjust_var v1)))
        (.Seq (.Set .GlobReal (real_addr c (adjust_var v1))) (.Assign (adjust_var dest) Unit)), l)) ∧
  (∀ (i : Int) (l dest : Nat),
    assign_Const i l dest =
      (.Assign (adjust_var dest) (.Const (2*i)), l)) := by
  simp [assign_Smallnum, assign_FinaliseCons, assign_Install, assign_EqualConst, assign_FFI,
    assign_WordToInt, assign_WordFromInt, assign_WordFromWord, assign_WordShiftVarW64,
    assign_WordShiftVarW8, assign_WordShiftW64, assign_WordShiftW8, assign_WordOpW64,
    assign_WordOpW8, assign_Mod, assign_Div, assign_Mult, assign_Sub, assign_Add,
    assign_TagEq, assign_LenEq, assign_TagLenEq, assign_LengthByte, assign_Length,
    assign_LengthBlock, assign_LessEq, assign_Less, assign_PolyCompare, assign_Equal,
    assign_BoundsCheckBlock, assign_BoundsCheckArray, assign_BoundsCheckBit,
    assign_BoundsCheckByte, assign_WordTest, assign_BoolNot, assign_IsSmallnum, assign_PtrEq,
    assign_BoolTest, assign_FromList, assign_RefArray, assign_CopyWord, assign_CopyByte,
    assign_StringCmp, assign_XorByte, assign_ScanByte, assign_RefByte, assign_AllocThunk,
    assign_Ref, assign_ConsExtend, assign_Build, assign_ConfigGC, assign_MutCons, assign_Cons,
    assign_ListAppend, assign_UpdateBit, assign_UpdateByte, assign_UpdateThunk, assign_Update,
    assign_DerefBit, assign_DerefByte, assign_ElemAt, assign_El, assign_SetGlobal, assign_Global,
    assign_SetGlobalsPtr, assign_Const, assign_FP_uop, assign_FP_bop, assign_FP_top, assign_FP_cmp]
/- HOL4: word_num_stubs + LENGTH (stubs c) = data_num_stubs -/
theorem check_stubs_length (c : config) : word_num_stubs + (stubs c).length = data_num_stubs := by
  unfold stubs
  rw [List.length_append, _root_.Aux.M12PartG.bignum_length, Bignum_location_eq,
    _root_.Aux.M12PartG.bigSk_length]
  rfl
/- HOL4: LongDiv_location = word_bignum$div_location -/
theorem check_LongDiv_location : LongDiv_location = word_bignum.div_location := by rfl

theorem _root_.Aux.M12PartG.skel_Replicate (c : config) :
    _root_.Aux.M12PartG.skel (Replicate_code c) = .tail 11 := by
  simp only [Replicate_code, list_Seq, _root_.Aux.M12PartG.skel, _root_.Aux.M12PartG.sbr,
    Replicate_location_eq]

theorem _root_.Aux.M12PartG.skel_LongDiv (c : config) :
    _root_.Aux.M12PartG.skel (LongDiv_code c) =
      _root_.Aux.M12PartG.longDivSk (@decide c.has_longdiv (propDecidable _)) := by
  by_cases h : c.has_longdiv <;>
    simp [LongDiv_code, h, list_Seq, _root_.Aux.M12PartG.skel, _root_.Aux.M12PartG.sbr,
      _root_.Aux.M12PartG.longDivSk, LongDiv1_location_eq]

theorem _root_.Aux.M12PartG.skel_LongDiv1 (c : config) :
    _root_.Aux.M12PartG.skel (LongDiv1_code c) =
      _root_.Aux.M12PartG.longDiv1Sk (@decide c.has_longdiv (propDecidable _)) := by
  by_cases h : c.has_longdiv <;>
    simp [LongDiv1_code, h, list_Seq, _root_.Aux.M12PartG.skel, _root_.Aux.M12PartG.sbr,
      _root_.Aux.M12PartG.longDiv1Sk, LongDiv1_location_eq]

theorem _root_.Aux.M12PartG.skel_SilentFFI (c : config) (n : Nat)
    (names : HOL.num_set × HOL.num_set) :
    _root_.Aux.M12PartG.skel (SilentFFI c n names) = .leaf := by
  by_cases h : c.call_empty_ffi <;>
    simp [SilentFFI, h, list_Seq, _root_.Aux.M12PartG.skel, _root_.Aux.M12PartG.sbr]

theorem _root_.Aux.M12PartG.skel_AllocVar (c : config) (n : Nat) (names : HOL.num_set) :
    _root_.Aux.M12PartG.skel (AllocVar c n names) = .alloc := by
  simp only [AllocVar, list_Seq, _root_.Aux.M12PartG.skel, _root_.Aux.M12PartG.sbr,
    _root_.Aux.M12PartG.skel_SilentFFI]

theorem _root_.Aux.M12PartG.skel_AnyArith (c : config) :
    _root_.Aux.M12PartG.skel (AnyArith_code c) = _root_.Aux.M12PartG.anySk := by
  simp only [AnyArith_code, AddNumSize, AnyHeader, list_Seq, _root_.Aux.M12PartG.skel,
    _root_.Aux.M12PartG.sbr, _root_.Aux.M12PartG.skel_AllocVar, Replicate_location_eq,
    Bignum_location_eq, _root_.Aux.M12PartG.anySk]

/-- The skeleton table describes the runtime stubs. -/
theorem _root_.Aux.M12PartG.stubs_AR (c : config) :
    _root_.Aux.M12PartG.AR (stubs c)
      (_root_.Aux.M12PartG.lowSk (@decide c.has_longdiv (propDecidable _)) ++
        _root_.Aux.M12PartG.bigSk 45) := by
  intro k s hs
  rw [_root_.Aux.M12PartG.lk_append] at hs
  unfold stubs
  rw [_root_.Aux.M12PartG.ALOOKUP_append]
  simp only [FromList_location_eq, FromList1_location_eq,
    RefByte_location_eq, RefArray_location_eq, Replicate_location_eq, AnyArith_location_eq,
    Add_location_eq, Sub_location_eq, Mul_location_eq, Div_location_eq, Mod_location_eq,
    Compare1_location_eq, Compare_location_eq, Equal1_location_eq, Equal_location_eq,
    LongDiv1_location_eq, LongDiv_location_eq, MemCopy_location_eq, ByteCopy_location_eq,
    ByteCopyAdd_location_eq, ByteCopySub_location_eq, ByteCopyNew_location_eq,
    Install_location_eq, ByteCopyAlign_location_eq, InstallData_location_eq,
    ByteCopyLoop_location_eq, Append_location_eq, AppendMainLoop_location_eq,
    AppendLenLoop_location_eq, XorLoop_location_eq, SmallnumDivMod_location_eq,
    StringCmpLoop_location_eq, ScanEq_location_eq, ScanNeq_location_eq, WordCopy_location_eq,
    WordCopyLoop_location_eq, WordCopyAdd_location_eq, WordCopySub_location_eq,
    Bignum_location_eq]
  by_cases h1 : k = 11
  · subst h1
    exact ⟨5, Replicate_code c, by simp [ALOOKUP],
      (_root_.Aux.M12PartG.skel_Replicate c).trans (Option.some.inj hs)⟩
  by_cases h2 : k = 12
  · subst h2
    exact ⟨4, AnyArith_code c, by simp [ALOOKUP],
      (_root_.Aux.M12PartG.skel_AnyArith c).trans (Option.some.inj hs)⟩
  by_cases h3 : k = 22
  · subst h3
    exact ⟨7, LongDiv1_code c, by simp [ALOOKUP],
      (_root_.Aux.M12PartG.skel_LongDiv1 c).trans (Option.some.inj hs)⟩
  by_cases h4 : k = 23
  · subst h4
    exact ⟨4, LongDiv_code c, by simp [ALOOKUP],
      (_root_.Aux.M12PartG.skel_LongDiv c).trans (Option.some.inj hs)⟩
  simp only [_root_.Aux.M12PartG.lowSk, _root_.Aux.M12PartG.lk, Ne.symm h1, Ne.symm h2,
    Ne.symm h3, Ne.symm h4, if_false] at hs
  have hk : 45 ≤ k :=
    _root_.Aux.M12PartG.bigSk_ge _ (_root_.Aux.M12PartG.lk_mem k s _ hs)
  rw [_root_.Aux.M12PartG.ALOOKUP_none]
  · exact _root_.Aux.M12PartG.bignum_AR _ 45 k s hs
  · intro hm
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
    omega

theorem _root_.Aux.M12PartG.stubs_Rel (c : config) :
    _root_.Aux.M12PartG.Rel (sptree.fromAList (stubs_md c))
      (_root_.Aux.M12PartG.lowSk (@decide c.has_longdiv (propDecidable _)) ++
        _root_.Aux.M12PartG.bigSk 45) := by
  intro k s hs
  obtain ⟨a, p, h1, h2⟩ := _root_.Aux.M12PartG.stubs_AR c k s hs
  have h3 : ∃ md, ALOOKUP (stubs_md c) k = some (a, p, md) := by
    unfold stubs_md
    apply _root_.Aux.M12PartG.ALOOKUP_md (h := h1)
    intro n a p
    exact ⟨_, rfl⟩
  obtain ⟨md, h3⟩ := h3
  exact ⟨a, p, md, by rw [_root_.Aux.lookup_fromAList]; exact h3, h2⟩

theorem _root_.Aux.M12PartG.sle_sound : ∀ t u : word_depth.call_tree,
    _root_.Aux.M12PartG.sle t u = true → structure_le t u := by
  intro t
  induction t with
  | Leaf => intro u _; simp [structure_le]
  | Unknown => intro u h; cases u <;> simp_all [_root_.Aux.M12PartG.sle, structure_le]
  | Const _ _ ih | Call _ _ ih =>
      intro u h; cases u <;> simp_all [_root_.Aux.M12PartG.sle, structure_le]
  | Branch _ _ ih1 ih2 =>
      intro u h; cases u <;> simp_all [_root_.Aux.M12PartG.sle, structure_le]

set_option maxRecDepth 100000 in
/-- Evaluates the call graph of the arithmetic stub and compares it with the expected tree. -/
theorem _root_.Aux.M12PartG.tree_le (b : Bool) :
    (match _root_.Aux.M12PartG.cg 60 (_root_.Aux.M12PartG.lowSk b ++ _root_.Aux.M12PartG.bigSk 45)
        12 [12] _root_.Aux.M12PartG.anySk with
      | some t => _root_.Aux.M12PartG.sle (.Branch (.Call 12 .Leaf) t) AnyArith_call_tree
      | none => false) = true := by
  cases b <;> decide

/- HOL4: structure_le (full_call_graph AnyArith_location (fromAList (stubs_md data_conf))) AnyArith_call_tree -/
theorem AnyArith_call_tree_thm (data_conf : config) :
    structure_le (word_depth.full_call_graph AnyArith_location (sptree.fromAList (stubs_md data_conf))) AnyArith_call_tree := by
  have h := _root_.Aux.M12PartG.tree_le (@decide data_conf.has_longdiv (propDecidable _))
  split at h
  · rename_i t ht
    rw [AnyArith_location_eq, _root_.Aux.M12PartG.full_call_graph_eq _ _
      (_root_.Aux.M12PartG.stubs_Rel data_conf) t ht]
    exact _root_.Aux.M12PartG.sle_sound _ _ h
  · cases h
end data_to_word
