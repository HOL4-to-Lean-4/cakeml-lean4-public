import CakeML.Semantics.Ast
import CakeML.Basis.Pure.Mlint
import CakeML.Basis.Pure.Mloption
import CakeML.Compiler.Backend.FlatLang
import CakeML.Compiler.Backend.ClosLang
import CakeML.Compiler.Backend.DisplayLang
import CakeML.Compiler.Backend.DataLang
import CakeML.Compiler.Backend.WordLang
import CakeML.Compiler.Backend.LabLang
import CakeML.Compiler.Backend.StackLang
import CakeML.Compiler.Backend.Bvl
import CakeML.Compiler.Backend.Bvi
import CakeML.Compiler.Backend.ClosToBvl
import CakeML.Prelude.WordHexString

noncomputable section
open Classical

namespace presLang
open HOL mlstring
open displayLang (sExp Item Tuple display_to_str_tree)
open misc (app_list)
open backend_common (metadata)
open mlsexp (str_tree_to_strs)

/- HOL4:
  empty_item name = String name -/
def empty_item (name : mlstring) : sExp := .String name

/- HOL4:
  num_to_display (n : num) = String (toString n) -/
def num_to_display (n : Nat) : sExp := .String (mlint.num_to_str n)

/- HOL4:
  int_to_display (i : int) = String (toString i) -/
def int_to_display (i : Int) : sExp := .String (mlint.toString i)

/- HOL4:
  string_imp s = String s -/
def string_imp (s : mlstring) : sExp := .String s

/- HOL4:
  item_with_num name n = Item NONE name [num_to_display n] -/
def item_with_num (name : mlstring) (n : Nat) : sExp :=
  Item none name [num_to_display n]

/- HOL4:
  item_with_nums name ns = Item NONE name (MAP num_to_display ns) -/
def item_with_nums (name : mlstring) (ns : List Nat) : sExp :=
  Item none name (ns.map num_to_display)

/- HOL4:
  bool_to_display b = empty_item (if b then «True» else «False») -/
def bool_to_display (b : Prop) : sExp :=
  empty_item (if b then mlit "True" else mlit "False")

/- HOL4:
  num_to_hex n =
    (if n < 16 then [] else num_to_hex (n DIV 16)) ++
    num_to_hex_digit (n MOD 16) -/
def num_to_hex (n : Nat) : string :=
  (if n < 16 then [] else num_to_hex (n / 16)) ++ jsonLang.num_to_hex_digit (n % 16)
termination_by n
decreasing_by apply Nat.div_lt_self <;> omega

/- HOL4:
  separate_lines name xs = List (String name :: xs) -/
def separate_lines (name : mlstring) (xs : List sExp) : sExp := .List (.String name :: xs)

/- HOL4:
  num_to_hex_mlstring n = implode ("0x" ++ num_to_hex n) -/
def num_to_hex_mlstring (n : Nat) : mlstring := implode (lit "0x" ++ num_to_hex n)

/- HOL4:
  word_to_display (n:num) = empty_item (num_to_hex_mlstring n) -/
def word_to_display (n : Nat) : sExp := empty_item (num_to_hex_mlstring n)

/- HOL4:
  item_with_word name (n:num) = Item NONE name [word_to_display n] -/
def item_with_word (name : mlstring) (n : Nat) : sExp := Item none name [word_to_display n]

/- HOL4:
  (lit_to_display (IntLit i) =
    Item NONE «IntLit» [empty_item (toString i)])
  /\
  (lit_to_display (Char c) =
    Item NONE «Char» [empty_item (implode ("#\"" ++ [c] ++ "\""))])
  /\
  (lit_to_display (StrLit s) =
    Item NONE «StrLit» [string_imp s])
  /\
  (lit_to_display (Word8 w) =
    Item NONE «Word8» [word_to_display (w2n w)])
  /\
  (lit_to_display (Word64 w) =
    Item NONE «Word64» [word_to_display (w2n w)])
  /\
  (lit_to_display (Float64 w) =
    Item NONE «Float64» [word_to_display (w2n w)]) -/
def lit_to_display : ast.lit → sExp
  | .IntLit i => Item none (mlit "IntLit") [empty_item (mlint.toString i)]
  | .Char c => Item none (mlit "Char") [empty_item (implode (lit "#\"" ++ [c] ++ lit "\""))]
  | .StrLit s => Item none (mlit "StrLit") [string_imp s]
  | .Word8 w => Item none (mlit "Word8") [word_to_display (w2n w)]
  | .Word64 w => Item none (mlit "Word64") [word_to_display (w2n w)]
  | .Float64 w => Item none (mlit "Float64") [word_to_display (w2n w)]

/- HOL4: Overload list_to_display = ``λf xs. displayLang$Tuple (MAP f xs)`` -/
def list_to_display {α : Type} (f : α → sExp) (xs : List α) : sExp := Tuple (xs.map f)

/- HOL4: Overload option_to_display =
  ``λf opt. case opt of
          | NONE => empty_item «none»
          | SOME opt' => Item NONE «some» [f opt']`` -/
def option_to_display {α : Type} (f : α → sExp) : Option α → sExp
  | none => empty_item (mlit "none")
  | some x => Item none (mlit "some") [f x]

/- HOL4:
  fp_cmp_to_display cmp = case cmp of
    | FP_Less => empty_item «FP_Less»
    | FP_LessEqual => empty_item «FP_LessEqual»
    | FP_Greater => empty_item «FP_Greater»
    | FP_GreaterEqual => empty_item «FP_GreaterEqual»
    | FP_Equal => empty_item «FP_Equal» -/
def fp_cmp_to_display : fpSem.fp_cmp_t → sExp
  | .FP_Less => empty_item (mlit "FP_Less")
  | .FP_LessEqual => empty_item (mlit "FP_LessEqual")
  | .FP_Greater => empty_item (mlit "FP_Greater")
  | .FP_GreaterEqual => empty_item (mlit "FP_GreaterEqual")
  | .FP_Equal => empty_item (mlit "FP_Equal")

/- HOL4:
  fp_uop_to_display op = case op of
    | FP_Abs => empty_item «FP_Abs»
    | FP_Neg => empty_item «FP_Neg»
    | FP_Sqrt => empty_item «FP_Sqrt» -/
def fp_uop_to_display : fpSem.fp_uop → sExp
  | .FP_Abs => empty_item (mlit "FP_Abs")
  | .FP_Neg => empty_item (mlit "FP_Neg")
  | .FP_Sqrt => empty_item (mlit "FP_Sqrt")

/- HOL4:
  fp_bop_to_display op = case op of
    | FP_Add => empty_item «FP_Add»
    | FP_Sub => empty_item «FP_Sub»
    | FP_Mul => empty_item «FP_Mul»
    | FP_Div => empty_item «FP_Div» -/
def fp_bop_to_display : fpSem.fp_bop → sExp
  | .FP_Add => empty_item (mlit "FP_Add")
  | .FP_Sub => empty_item (mlit "FP_Sub")
  | .FP_Mul => empty_item (mlit "FP_Mul")
  | .FP_Div => empty_item (mlit "FP_Div")

/- HOL4:
  fp_top_to_display op =
    case op of
      |FP_Fma => empty_item «FP_Fma» -/
def fp_top_to_display : fpSem.fp_top → sExp
  | .FP_Fma => empty_item (mlit "FP_Fma")

/- HOL4:
  (word_size_to_display W8 = empty_item «W8»)
  /\
  (word_size_to_display W64 = empty_item «W64») -/
def word_size_to_display : ast.word_size → sExp
  | .W8 => empty_item (mlit "W8")
  | .W64 => empty_item (mlit "W64")

/- HOL4:
  (opb_to_display Lt = empty_item «Lt»)
  /\
  (opb_to_display Gt = empty_item «Gt»)
  /\
  (opb_to_display Leq = empty_item «Leq»)
  /\
  (opb_to_display Geq = empty_item «Geq») -/
def opb_to_display : ast.opb → sExp
  | .Lt => empty_item (mlit "Lt")
  | .Gt => empty_item (mlit "Gt")
  | .Leq => empty_item (mlit "Leq")
  | .Geq => empty_item (mlit "Geq")

/- HOL4:
  (opw_to_display Andw = empty_item «Andw»)
  /\
  (opw_to_display Orw = empty_item «Orw»)
  /\
  (opw_to_display Xor = empty_item «Xor»)
  /\
  (opw_to_display Add = empty_item «Add»)
  /\
  (opw_to_display Sub = empty_item «Sub») -/
def opw_to_display : backend_common.opw → sExp
  | .Andw => empty_item (mlit "Andw")
  | .Orw => empty_item (mlit "Orw")
  | .Xor => empty_item (mlit "Xor")
  | .Add => empty_item (mlit "Add")
  | .Sub => empty_item (mlit "Sub")

/- HOL4:
  (shift_to_display Lsl = empty_item «Lsl»)
  /\
  (shift_to_display Lsr = empty_item «Lsr»)
  /\
  (shift_to_display Asr = empty_item «Asr»)
  /\
  (shift_to_display Ror = empty_item «Ror») -/
def shift_to_display : ast.shift → sExp
  | .Lsl => empty_item (mlit "Lsl")
  | .Lsr => empty_item (mlit "Lsr")
  | .Asr => empty_item (mlit "Asr")
  | .Ror => empty_item (mlit "Ror")

/- HOL4:
  (thunk_mode_to_display Evaluated = empty_item «Evaluated»)
  /\
  (thunk_mode_to_display NotEvaluated = empty_item «NotEvaluated») -/
def thunk_mode_to_display : ast.thunk_mode → sExp
  | .Evaluated => empty_item (mlit "Evaluated")
  | .NotEvaluated => empty_item (mlit "NotEvaluated")

/- HOL4:
  (thunk_op_to_display (AllocThunk m) =
    Item NONE «AllocThunk» [thunk_mode_to_display m]) ∧
  (thunk_op_to_display (UpdateThunk m) =
    Item NONE «UpdateThunk» [thunk_mode_to_display m]) ∧
  (thunk_op_to_display ForceThunk = empty_item «ForceThunk») -/
def thunk_op_to_display : ast.thunk_op → sExp
  | .AllocThunk m => Item none (mlit "AllocThunk") [thunk_mode_to_display m]
  | .UpdateThunk m => Item none (mlit "UpdateThunk") [thunk_mode_to_display m]
  | .ForceThunk => empty_item (mlit "ForceThunk")

/- HOL4:
  test_to_display Equal = empty_item «Equal» ∧
  test_to_display (Compare cmp) = Item NONE «Compare» [opb_to_display cmp] ∧
  test_to_display (AltCompare cmp) = Item NONE «AltCompare» [opb_to_display cmp] -/
def test_to_display : ast.test → sExp
  | .Equal => empty_item (mlit "Equal")
  | .Compare c => Item none (mlit "Compare") [opb_to_display c]
  | .AltCompare c => Item none (mlit "AltCompare") [opb_to_display c]

/- HOL4:
  div_round_to_display TowardsZero = empty_item «TowardsZero» ∧
  div_round_to_display RoundDown = empty_item «RoundDown» -/
def div_round_to_display : ast.div_round → sExp
  | .TowardsZero => empty_item (mlit "TowardsZero")
  | .RoundDown => empty_item (mlit "RoundDown")

/- HOL4:
  arith_to_display Add = empty_item «Add» ∧
  arith_to_display Sub = empty_item «Sub» ∧
  arith_to_display Mul = empty_item «Mul» ∧
  arith_to_display (Div r) = Item NONE «Div» [div_round_to_display r] ∧
  arith_to_display (Mod r) = Item NONE «Mod» [div_round_to_display r] ∧
  arith_to_display And = empty_item «And» ∧
  arith_to_display Xor = empty_item «Xor» ∧
  arith_to_display Or  = empty_item «Or» ∧
  arith_to_display Neg = empty_item «Neg» ∧
  arith_to_display Not = empty_item «Not» ∧
  arith_to_display Absolute = empty_item «Absolute» ∧
  arith_to_display Sqrt = empty_item «Sqrt» ∧
  arith_to_display FMA = empty_item «FMA» ∧
  arith_to_display (Shift sh) = Item NONE «Shift» [shift_to_display sh] -/
def arith_to_display : ast.arith → sExp
  | .Add => empty_item (mlit "Add")
  | .Sub => empty_item (mlit "Sub")
  | .Mul => empty_item (mlit "Mul")
  | .Div r => Item none (mlit "Div") [div_round_to_display r]
  | .Mod r => Item none (mlit "Mod") [div_round_to_display r]
  | .And => empty_item (mlit "And")
  | .Xor => empty_item (mlit "Xor")
  | .Or => empty_item (mlit "Or")
  | .Neg => empty_item (mlit "Neg")
  | .Not => empty_item (mlit "Not")
  | .Absolute => empty_item (mlit "Absolute")
  | .Sqrt => empty_item (mlit "Sqrt")
  | .FMA => empty_item (mlit "FMA")
  | .Shift sh => Item none (mlit "Shift") [shift_to_display sh]

/- HOL4:
  prim_type_to_display BoolT = empty_item «BoolT» ∧
  prim_type_to_display IntT = empty_item «IntT» ∧
  prim_type_to_display CharT = empty_item «CharT» ∧
  prim_type_to_display StrT = empty_item «StrT» ∧
  prim_type_to_display Float64T = empty_item «Float64T» ∧
  prim_type_to_display (WordT W8) = empty_item «WordT_W8» ∧
  prim_type_to_display (WordT W64) = empty_item «WordT_W64» -/
def prim_type_to_display : ast.prim_type → sExp
  | .BoolT => empty_item (mlit "BoolT")
  | .IntT => empty_item (mlit "IntT")
  | .CharT => empty_item (mlit "CharT")
  | .StrT => empty_item (mlit "StrT")
  | .Float64T => empty_item (mlit "Float64T")
  | .WordT .W8 => empty_item (mlit "WordT_W8")
  | .WordT .W64 => empty_item (mlit "WordT_W64")

/- HOL4:
  lop_to_display Andalso = empty_item «Andalso» ∧
  lop_to_display Orelse = empty_item «Orelse» -/
def lop_to_display : ast.lop → sExp
  | .Andalso => empty_item (mlit "Andalso")
  | .Orelse => empty_item (mlit "Orelse")

/- HOL4:
  op_to_display (p:ast$op) =
  case p of
  | Arith a ty => Item NONE «Arith»
                         [arith_to_display a;
                          prim_type_to_display ty]
  | UnsafeIndexArith a => Item NONE «UnsafeIndexArith» [arith_to_display a]
  | UnsafeIndexTest test => Item NONE «UnsafeIndexTest» [test_to_display test]
  | FromTo ty1 ty2 => Item NONE «FromTo»
                         [prim_type_to_display ty1;
                          prim_type_to_display ty2]
  | Test test ty => Item NONE «Test»
                         [test_to_display test;
                          prim_type_to_display ty]
  | Equality => empty_item «Equality»
  | PolyCompare => empty_item «PolyCompare»
  | PtrEq => empty_item «PtrEq»
  | Opapp => empty_item «Opapp»
  | Opassign => empty_item «Opassign»
  | Opref => empty_item «Opref»
  | Opderef => empty_item «Opderef»
  | Aw8alloc => empty_item «Aw8alloc»
  | Aw8ScanEq => empty_item «Aw8ScanEq»
  | Aw8ScanNeq => empty_item «Aw8ScanNeq»
  | Aw8sub => empty_item «Aw8sub»
  | Aw8length => empty_item «Aw8length»
  | Aw8update => empty_item «Aw8update»
  | CopyVecVec => empty_item «CopyVecVec»
  | CopyVecArr => empty_item «CopyVecArr»
  | CopyArrVec => empty_item «CopyArrVec»
  | CopyArrArr => empty_item «CopyArrArr»
  | CopyStrStr => empty_item «CopyStrStr»
  | CopyStrAw8 => empty_item «CopyStrAw8»
  | CopyAw8Str => empty_item «CopyAw8Str»
  | CopyAw8Aw8 => empty_item «CopyAw8Aw8»
  | Implode => empty_item «Implode»
  | Explode => empty_item «Explode»
  | StrScanEq => empty_item «StrScanEq»
  | StrScanNeq => empty_item «StrScanNeq»
  | Strsub => empty_item «Strsub»
  | Strlen => empty_item «Strlen»
  | Strcat => empty_item «Strcat»
  | VfromList => empty_item «VfromList»
  | Vsub => empty_item «Vsub»
  | Vsub_unsafe => empty_item «Vsub_unsafe»
  | Strsub_unsafe => empty_item «Strsub_unsafe»
  | Vlength => empty_item «Vlength»
  | Aalloc => empty_item «Aalloc»
  | AallocEmpty => empty_item «AallocEmpty»
  | AallocFixed => empty_item «AallocFixed»
  | Asub => empty_item «Asub»
  | Alength => empty_item «Alength»
  | Aupdate => empty_item «Aupdate»
  | Asub_unsafe => empty_item «Asub_unsafe»
  | Aupdate_unsafe => empty_item «Aupdate_unsafe»
  | Aw8sub_unsafe => empty_item «Aw8sub_unsafe»
  | Aw8update_unsafe => empty_item «Aw8update_unsafe»
  | XorAw8Str_unsafe => empty_item «XorAw8Str_unsafe»
  | Aw8subBit => empty_item «Aw8subBit»
  | Aw8updateBit => empty_item «Aw8updateBit»
  | Aw8subBit_unsafe => empty_item «Aw8subBit_unsafe»
  | Aw8updateBit_unsafe => empty_item «Aw8updateBit_unsafe»
  | ListAppend => empty_item «ListAppend»
  | ConfigGC => empty_item «ConfigGC»
  | FFI v35 => empty_item «FFI v35»
  | Eval => empty_item «Eval»
  | Env_id => empty_item «Env_id»
  | ThunkOp t => thunk_op_to_display t -/
def op_to_display : ast.op → sExp
  | .Arith a ty => Item none (mlit "Arith") [arith_to_display a, prim_type_to_display ty]
  | .UnsafeIndexArith a => Item none (mlit "UnsafeIndexArith") [arith_to_display a]
  | .UnsafeIndexTest test => Item none (mlit "UnsafeIndexTest") [test_to_display test]
  | .FromTo ty1 ty2 => Item none (mlit "FromTo") [prim_type_to_display ty1, prim_type_to_display ty2]
  | .Test test ty => Item none (mlit "Test") [test_to_display test, prim_type_to_display ty]
  | .Equality => empty_item (mlit "Equality")
  | .PolyCompare => empty_item (mlit "PolyCompare")
  | .PtrEq => empty_item (mlit "PtrEq")
  | .Opapp => empty_item (mlit "Opapp")
  | .Opassign => empty_item (mlit "Opassign")
  | .Opref => empty_item (mlit "Opref")
  | .Opderef => empty_item (mlit "Opderef")
  | .Aw8alloc => empty_item (mlit "Aw8alloc")
  | .Aw8ScanEq => empty_item (mlit "Aw8ScanEq")
  | .Aw8ScanNeq => empty_item (mlit "Aw8ScanNeq")
  | .Aw8sub => empty_item (mlit "Aw8sub")
  | .Aw8length => empty_item (mlit "Aw8length")
  | .Aw8update => empty_item (mlit "Aw8update")
  | .CopyVecVec => empty_item (mlit "CopyVecVec")
  | .CopyVecArr => empty_item (mlit "CopyVecArr")
  | .CopyArrVec => empty_item (mlit "CopyArrVec")
  | .CopyArrArr => empty_item (mlit "CopyArrArr")
  | .CopyStrStr => empty_item (mlit "CopyStrStr")
  | .CopyStrAw8 => empty_item (mlit "CopyStrAw8")
  | .CopyAw8Str => empty_item (mlit "CopyAw8Str")
  | .CopyAw8Aw8 => empty_item (mlit "CopyAw8Aw8")
  | .Implode => empty_item (mlit "Implode")
  | .Explode => empty_item (mlit "Explode")
  | .StrScanEq => empty_item (mlit "StrScanEq")
  | .StrScanNeq => empty_item (mlit "StrScanNeq")
  | .Strsub => empty_item (mlit "Strsub")
  | .Strlen => empty_item (mlit "Strlen")
  | .Strcat => empty_item (mlit "Strcat")
  | .VfromList => empty_item (mlit "VfromList")
  | .Vsub => empty_item (mlit "Vsub")
  | .Vsub_unsafe => empty_item (mlit "Vsub_unsafe")
  | .Strsub_unsafe => empty_item (mlit "Strsub_unsafe")
  | .Vlength => empty_item (mlit "Vlength")
  | .Aalloc => empty_item (mlit "Aalloc")
  | .AallocEmpty => empty_item (mlit "AallocEmpty")
  | .AallocFixed => empty_item (mlit "AallocFixed")
  | .Asub => empty_item (mlit "Asub")
  | .Alength => empty_item (mlit "Alength")
  | .Aupdate => empty_item (mlit "Aupdate")
  | .Asub_unsafe => empty_item (mlit "Asub_unsafe")
  | .Aupdate_unsafe => empty_item (mlit "Aupdate_unsafe")
  | .Aw8sub_unsafe => empty_item (mlit "Aw8sub_unsafe")
  | .Aw8update_unsafe => empty_item (mlit "Aw8update_unsafe")
  | .XorAw8Str_unsafe => empty_item (mlit "XorAw8Str_unsafe")
  | .Aw8subBit => empty_item (mlit "Aw8subBit")
  | .Aw8updateBit => empty_item (mlit "Aw8updateBit")
  | .Aw8subBit_unsafe => empty_item (mlit "Aw8subBit_unsafe")
  | .Aw8updateBit_unsafe => empty_item (mlit "Aw8updateBit_unsafe")
  | .ListAppend => empty_item (mlit "ListAppend")
  | .ConfigGC => empty_item (mlit "ConfigGC")
  | .FFI _ => empty_item (mlit "FFI v35")
  | .Eval => empty_item (mlit "Eval")
  | .Env_id => empty_item (mlit "Env_id")
  | .ThunkOp t => thunk_op_to_display t

/- HOL4:
  id_to_display (Short n) =
    Item NONE «Short» [String n] ∧
  id_to_display (Long n i) =
    Item NONE «Long» [String n; id_to_display i] -/
def id_to_display : «namespace».id mlstring mlstring → sExp
  | .Short n => Item none (mlit "Short") [.String n]
  | .Long n i => Item none (mlit "Long") [.String n, id_to_display i]

mutual
/- HOL4:
  (ast_t_to_display c =
  case c of
  | Atvar n => Item NONE «Atvar» [String n]
  | Atfun t1 t2 => Item NONE «Atfun» [ast_t_to_display t1; ast_t_to_display t2]
  | Attup ts => Item NONE «Attup» [Tuple (ast_t_to_display_list ts)]
  | Atapp ts id => Item NONE «Attup» [Tuple (ast_t_to_display_list ts);
                                      id_to_display id]) -/
def ast_t_to_display : ast.ast_t → sExp
  | .Atvar n => Item none (mlit "Atvar") [.String n]
  | .Atfun t u => Item none (mlit "Atfun") [ast_t_to_display t, ast_t_to_display u]
  | .Attup ts => Item none (mlit "Attup") [Tuple (ast_t_to_display_list ts)]
  | .Atapp ts i => Item none (mlit "Attup") [Tuple (ast_t_to_display_list ts), id_to_display i]

/- HOL4:
  (ast_t_to_display_list [] = []) ∧
  (ast_t_to_display_list (x::xs) =
    ast_t_to_display x :: ast_t_to_display_list xs) -/
def ast_t_to_display_list : List ast.ast_t → List sExp
  | [] => []
  | x :: xs => ast_t_to_display x :: ast_t_to_display_list xs
end

mutual
/- HOL4:
  (pat_to_display (c:ast$pat) =
  case c of
  | Pany => Item NONE «Pany» []
  | Pvar v => Item NONE «Pvar» [String v]
  | Plit l => Item NONE «Plit» [lit_to_display l]
  | Pcon opt_id pats =>
      Item NONE «Pcon» [option_to_display id_to_display opt_id;
                        Tuple (pat_to_display_list pats)]
  | Pas t v => Item NONE «Pas» [pat_to_display t; String v]
  | Pref t => Item NONE «Pref» [pat_to_display t]
  | Ptannot x y => Item NONE «Ptannot» [pat_to_display x; ast_t_to_display y]) -/
def pat_to_display : ast.pat → sExp
  | .Pany => Item none (mlit "Pany") []
  | .Pvar v => Item none (mlit "Pvar") [.String v]
  | .Plit x => Item none (mlit "Plit") [lit_to_display x]
  | .Pcon i ps => Item none (mlit "Pcon") [option_to_display id_to_display i, Tuple (pat_to_display_list ps)]
  | .Pas p v => Item none (mlit "Pas") [pat_to_display p, .String v]
  | .Pref p => Item none (mlit "Pref") [pat_to_display p]
  | .Ptannot p t => Item none (mlit "Ptannot") [pat_to_display p, ast_t_to_display t]

/- HOL4:
  (pat_to_display_list [] = []) ∧
  (pat_to_display_list (x::xs) =
    pat_to_display x :: pat_to_display_list xs) -/
def pat_to_display_list : List ast.pat → List sExp
  | [] => []
  | x :: xs => pat_to_display x :: pat_to_display_list xs
end

mutual
/- HOL4:
  (exp_to_display (c:ast$exp) =
  case c of
  | Lit l => Item NONE «Lit» [lit_to_display l]
  | Raise e => Item NONE «Raise» [exp_to_display e]
  | Con opt_id es => Item NONE «Con» [option_to_display id_to_display opt_id;
                                      Tuple (exp_to_display_list es)]
  | Var id => Item NONE «Ident» [id_to_display id]
  | Fun n e => Item NONE «Fun» [String n; exp_to_display e]
  | App op es => Item NONE «App» (op_to_display op ::
                                  exp_to_display_list es)
  | Log lop e1 e2 => Item NONE «Log» [lop_to_display lop;
                                      exp_to_display e1;
                                      exp_to_display e2]
  | If e1 e2 e3 => Item NONE «If» [exp_to_display e1;
                                   exp_to_display e2;
                                   exp_to_display e3]
  | Let n_opt e1 e2 => Item NONE «Let»
      [option_to_display String n_opt;
       exp_to_display e1;
       exp_to_display e2]
  | Mat e pats =>
      Item NONE «Mat»
      [exp_to_display e;
       Tuple (pat_exp_to_display_list pats)]
  | Handle e pats =>
      Item NONE «Handle»
      [exp_to_display e;
       Tuple (pat_exp_to_display_list pats)]
  | Letrec fns e =>
      Item NONE «Letrec»
      [Tuple (fun_to_display_list fns);
       exp_to_display e]
  | Tannot e _ => Item NONE «Tannot» [exp_to_display e]
  | Open path e =>
      Item NONE «Open» [Tuple (MAP String path); exp_to_display e]
  | Lannot e _ => Item NONE «Lannot» [exp_to_display e]
  | Assert e _ => Item NONE «Assert» [exp_to_display e]) -/
def exp_to_display : ast.exp → sExp
  | .Lit l => Item none (mlit "Lit") [lit_to_display l]
  | .Raise e => Item none (mlit "Raise") [exp_to_display e]
  | .Con i es => Item none (mlit "Con") [option_to_display id_to_display i, Tuple (exp_to_display_list es)]
  | .Ident i => Item none (mlit "Ident") [id_to_display i]
  | .Fun n e => Item none (mlit "Fun") [.String n, exp_to_display e]
  | .App op es => Item none (mlit "App") (op_to_display op :: exp_to_display_list es)
  | .Log op x y => Item none (mlit "Log") [lop_to_display op, exp_to_display x, exp_to_display y]
  | .If x y z => Item none (mlit "If") [exp_to_display x, exp_to_display y, exp_to_display z]
  | .Let n x y => Item none (mlit "Let")
      [option_to_display displayLang.String n, exp_to_display x, exp_to_display y]
  | .Mat e ps => Item none (mlit "Mat") [exp_to_display e, Tuple (pat_exp_to_display_list ps)]
  | .Handle e ps => Item none (mlit "Handle") [exp_to_display e, Tuple (pat_exp_to_display_list ps)]
  | .Letrec fs e => Item none (mlit "Letrec") [Tuple (fun_to_display_list fs), exp_to_display e]
  | .Tannot e _ => Item none (mlit "Tannot") [exp_to_display e]
  | .Open path e => Item none (mlit "Open") [Tuple (path.map displayLang.String), exp_to_display e]
  | .Lannot e _ => Item none (mlit "Lannot") [exp_to_display e]
  | .Assert e _ => Item none (mlit "Assert") [exp_to_display e]

/- HOL4:
  (exp_to_display_list [] = []) ∧
  (exp_to_display_list (x::xs) =
    exp_to_display x :: exp_to_display_list xs) -/
def exp_to_display_list : List ast.exp → List sExp
  | [] => []
  | x :: xs => exp_to_display x :: exp_to_display_list xs

/- HOL4:
  (pat_exp_to_display_list [] = []) ∧
  (pat_exp_to_display_list ((p,e)::xs) =
    Tuple [pat_to_display p; exp_to_display e]::
    pat_exp_to_display_list xs) -/
def pat_exp_to_display_list : List (ast.pat × ast.exp) → List sExp
  | [] => []
  | (p, e) :: xs => Tuple [pat_to_display p, exp_to_display e] :: pat_exp_to_display_list xs

/- HOL4:
  (fun_to_display_list [] = []) ∧
  (fun_to_display_list ((m,n,e)::xs) =
    Tuple [String m;
           String n;
           exp_to_display e] ::
    fun_to_display_list xs) -/
def fun_to_display_list : List (mlstring × mlstring × ast.exp) → List sExp
  | [] => []
  | (m, n, e) :: xs => Tuple [.String m, .String n, exp_to_display e] :: fun_to_display_list xs
end

mutual
/- HOL4:
  (source_to_display_dec (d:ast$dec) =
  case d of
  | Dlet _ pat e => Item NONE «Dlet» [pat_to_display pat; exp_to_display e]
  | Dletrec _ fns => Item NONE «Dletrec»
                          (MAP (λ(m,n,e). Tuple [String m;
                                                 String n;
                                                 exp_to_display e]) fns)
  | Dtype _ ts => Item NONE «Dtype» (MAP (λ(ns,n,z).
                    Tuple [Tuple (MAP String ns);
                           String n;
                           Tuple (MAP (λ(n,tys). Tuple [String n;
                              Tuple (MAP ast_t_to_display tys)]) z)]) ts)
  | Dtabbrev _ ns n ty =>
      Item NONE «Dtabbrev» [Tuple (MAP String ns);
                            String n;
                            ast_t_to_display ty]
  | Dexn _ n tys => Item NONE «Dexn» [String n;
                                      Tuple (MAP ast_t_to_display tys)]
  | Dmod n ds => Item NONE «Dmod» [String n;
                                   Tuple (source_to_display_dec_list ds)]
  | Dlocal xs ys => Item NONE «Dlocal» [Tuple (source_to_display_dec_list xs);
                                        Tuple (source_to_display_dec_list ys)]
  | Dopen _ path => Item NONE «Dopen» [Tuple (MAP String path)]
  | Denv n => Item NONE «Denv» [String n]) -/
def source_to_display_dec : ast.dec → sExp
  | .Dlet _ p e => Item none (mlit "Dlet") [pat_to_display p, exp_to_display e]
  | .Dletrec _ fs => Item none (mlit "Dletrec")
      (fs.map (fun (m, n, e) => Tuple [.String m, .String n, exp_to_display e]))
  | .Dtype _ ts => Item none (mlit "Dtype")
      (ts.map (fun (ns, n, z) =>
        Tuple [Tuple (ns.map displayLang.String), .String n,
          Tuple (z.map (fun (c, tys) => Tuple [.String c, Tuple (tys.map ast_t_to_display)]))]))
  | .Dtabbrev _ ns n ty => Item none (mlit "Dtabbrev")
      [Tuple (ns.map displayLang.String), .String n, ast_t_to_display ty]
  | .Dexn _ n tys => Item none (mlit "Dexn") [.String n, Tuple (tys.map ast_t_to_display)]
  | .Dmod n ds => Item none (mlit "Dmod") [.String n, Tuple (source_to_display_dec_list ds)]
  | .Dlocal xs ys => Item none (mlit "Dlocal")
      [Tuple (source_to_display_dec_list xs), Tuple (source_to_display_dec_list ys)]
  | .Dopen _ path => Item none (mlit "Dopen") [Tuple (path.map displayLang.String)]
  | .Denv n => Item none (mlit "Denv") [.String n]

/- HOL4:
  (source_to_display_dec_list [] = []) ∧
  (source_to_display_dec_list (x::xs) =
    source_to_display_dec x :: source_to_display_dec_list xs) -/
def source_to_display_dec_list : List ast.dec → List sExp
  | [] => []
  | x :: xs => source_to_display_dec x :: source_to_display_dec_list xs
end

/- HOL4:
  opt_con_to_display ocon = case ocon of
    | NONE => empty_item «ConIdNone»
    | SOME (c, NONE) => item_with_num «ConIdUntyped» c
    | SOME (c, SOME t) => item_with_nums «ConIdTyped» [c; t] -/
def opt_con_to_display : Option (Nat × Option Nat) → sExp
  | none => empty_item (mlit "ConIdNone")
  | some (c, none) => item_with_num (mlit "ConIdUntyped") c
  | some (c, some t) => item_with_nums (mlit "ConIdTyped") [c, t]

mutual
/- HOL4:
  (flat_pat_to_display p =
    case p of
       | flatLang$Pvar varN => Item NONE «Pvar» [string_imp varN]
       | Pany => empty_item «Pany»
       | Plit lit => Item NONE «Plit» [lit_to_display lit]
       | flatLang$Pcon id pats => Item NONE «Pcon»
            (flat_pat_to_display_list pats)
       | Pas pat varN => Item NONE «Pas» [flat_pat_to_display pat;
                                                   string_imp varN]
       | Pref pat => Item NONE «Pref» [flat_pat_to_display pat]) -/
def flat_pat_to_display : flatLang.pat → sExp
  | .Pvar v => Item none (mlit "Pvar") [string_imp v]
  | .Pany => empty_item (mlit "Pany")
  | .Plit l => Item none (mlit "Plit") [lit_to_display l]
  | .Pcon _ ps => Item none (mlit "Pcon") (flat_pat_to_display_list ps)
  | .Pas p v => Item none (mlit "Pas") [flat_pat_to_display p, string_imp v]
  | .Pref p => Item none (mlit "Pref") [flat_pat_to_display p]

/- HOL4:
  (flat_pat_to_display_list [] = []) ∧
  (flat_pat_to_display_list (x::xs) =
    flat_pat_to_display x :: flat_pat_to_display_list xs) -/
def flat_pat_to_display_list : List flatLang.pat → List sExp
  | [] => []
  | x :: xs => flat_pat_to_display x :: flat_pat_to_display_list xs
end

/- HOL4:
  flat_op_to_display op = case op of
    | Src ast_op => op_to_display ast_op
    | GlobalVarAlloc n => item_with_num «GlobalVarAlloc» n
    | GlobalVarInit n => item_with_num «GlobalVarInit» n
    | GlobalVarLookup n => item_with_num «GlobalVarLookup» n
    | TagLenEq n1 n2 => item_with_nums «TagLenEq» [n1; n2]
    | LenEq n1 => item_with_nums «LenEq» [n1]
    | El n => item_with_num «El» n
    | Id => empty_item «Id» -/
def flat_op_to_display : flatLang.op → sExp
  | .Src ast_op => op_to_display ast_op
  | .GlobalVarAlloc n => item_with_num (mlit "GlobalVarAlloc") n
  | .GlobalVarInit n => item_with_num (mlit "GlobalVarInit") n
  | .GlobalVarLookup n => item_with_num (mlit "GlobalVarLookup") n
  | .TagLenEq n1 n2 => item_with_nums (mlit "TagLenEq") [n1, n2]
  | .LenEq n1 => item_with_nums (mlit "LenEq") [n1]
  | .El n => item_with_num (mlit "El") n
  | .Id => empty_item (mlit "Id")

/- HOL4:
  add_name_hint prefix name_hint =
    concat [prefix; «<»; name_hint; «>»] -/
def add_name_hint (pre name_hint : mlstring) : mlstring :=
  concat [pre, mlit "<", name_hint, mlit ">"]

mutual
/- HOL4:
  (flat_to_display (flatLang$Raise tra exp) =
    Item (SOME tra) «raise» [flat_to_display exp])
  /\
  (flat_to_display (Handle tra exp pes) =
    Item (SOME tra) «handle» (flat_to_display exp
        :: pat_flat_to_display_list pes))
  /\
  (flat_to_display (Lit tra lit) = Item (SOME tra) «lit» [])
  /\
  (flat_to_display (flatLang$Con tra id_opt exps) =
    Item (SOME tra) «con» (opt_con_to_display id_opt
        :: flat_to_display_list exps))
  /\
  (flat_to_display (Var_local tra varN) =
    Item (SOME tra) «var_local» [string_imp varN])
  /\
  (flat_to_display (Fun name_hint varN exp) =
    Item (SOME None) (add_name_hint «fun» name_hint)
      [string_imp varN; flat_to_display exp])
  /\
  (flat_to_display (App tra op exps) =
    Item (SOME tra) «app» (flat_op_to_display op :: flat_to_display_list exps))
  /\
  (flat_to_display (If tra exp1 exp2 exp3) =
    Item (SOME tra) «if» [flat_to_display exp1; flat_to_display exp2;
        flat_to_display exp3])
  /\
  (flat_to_display (Mat tra exp pes) =
    Item (SOME tra) «mat» (flat_to_display exp
        :: pat_flat_to_display_list pes))
  /\
  (flat_to_display (Let tra varN_opt exp1 exp2) =
    Item (SOME tra) «let» [option_to_display string_imp varN_opt;
        flat_to_display exp1; flat_to_display exp2])
  /\
  (flat_to_display (Letrec name_hint funs exp) =
    Item (SOME None) (add_name_hint «letrec» name_hint)
        [Tuple (fun_flat_to_display_list funs); flat_to_display exp]
  )  ∧
  (flat_to_display (flatLang$Tick tra exp) =
    Item (SOME tra) «tick» [flat_to_display exp]) -/
def flat_to_display : flatLang.exp → sExp
  | .Raise t e => Item (some t) (mlit "raise") [flat_to_display e]
  | .Handle t e ps => Item (some t) (mlit "handle") (flat_to_display e :: pat_flat_to_display_list ps)
  | .Lit t _ => Item (some t) (mlit "lit") []
  | .Con t i es => Item (some t) (mlit "con") (opt_con_to_display i :: flat_to_display_list es)
  | .Var_local t v => Item (some t) (mlit "var_local") [string_imp v]
  | .Fun hint v e => Item (some .None) (add_name_hint (mlit "fun") hint) [string_imp v, flat_to_display e]
  | .App t op es => Item (some t) (mlit "app") (flat_op_to_display op :: flat_to_display_list es)
  | .If t x y z => Item (some t) (mlit "if") [flat_to_display x, flat_to_display y, flat_to_display z]
  | .Mat t e ps => Item (some t) (mlit "mat") (flat_to_display e :: pat_flat_to_display_list ps)
  | .Let t v x y => Item (some t) (mlit "let")
      [option_to_display string_imp v, flat_to_display x, flat_to_display y]
  | .Letrec hint fs e => Item (some .None) (add_name_hint (mlit "letrec") hint)
      [Tuple (fun_flat_to_display_list fs), flat_to_display e]
  | .Tick t e => Item (some t) (mlit "tick") [flat_to_display e]

/- HOL4:
  (flat_to_display_list [] = []) ∧
  (flat_to_display_list (x::xs) =
    flat_to_display x :: flat_to_display_list xs) -/
def flat_to_display_list : List flatLang.exp → List sExp
  | [] => []
  | x :: xs => flat_to_display x :: flat_to_display_list xs

/- HOL4:
  (pat_flat_to_display_list [] = []) ∧
  (pat_flat_to_display_list ((pat,exp)::xs) =
    displayLang$Tuple [flat_pat_to_display pat; flat_to_display exp] :: pat_flat_to_display_list xs) -/
def pat_flat_to_display_list : List (flatLang.pat × flatLang.exp) → List sExp
  | [] => []
  | (p, e) :: xs => Tuple [flat_pat_to_display p, flat_to_display e] :: pat_flat_to_display_list xs

/- HOL4:
  (fun_flat_to_display_list [] = []) ∧
  (fun_flat_to_display_list ((v1,v2,e)::xs) =
     Tuple [string_imp v1; string_imp v2; flat_to_display e] ::
        fun_flat_to_display_list xs) -/
def fun_flat_to_display_list : List (mlstring × mlstring × flatLang.exp) → List sExp
  | [] => []
  | (v, w, e) :: xs => Tuple [string_imp v, string_imp w, flat_to_display e] :: fun_flat_to_display_list xs
end

/- HOL4:
  num_to_varn_aux n =
    if n < 26 then [CHR (97 + n)]
    else (num_to_varn_aux ((n DIV 26)-1)) ++ ([CHR (97 + (n MOD 26))]) -/
def num_to_varn_aux (n : Nat) : string :=
  if n < 26 then [CHR (97 + n)]
  else num_to_varn_aux (n / 26 - 1) ++ [CHR (97 + n % 26)]
termination_by n
decreasing_by omega

/- HOL4:
  num_to_varn n = implode (num_to_varn_aux n) -/
def num_to_varn (n : Nat) : mlstring := implode (num_to_varn_aux n)

/- HOL4:
  display_num_as_varn n = string_imp (num_to_varn n) -/
def display_num_as_varn (n : Nat) : sExp := string_imp (num_to_varn n)

/- HOL4:
  num_to_varn_list h n =
    if n = 0 then [] else
      num_to_varn (h + n) :: num_to_varn_list h (n-1) -/
def num_to_varn_list (h n : Nat) : List mlstring :=
  if n = 0 then [] else num_to_varn (h + n) :: num_to_varn_list h (n - 1)
termination_by n
decreasing_by omega

/- HOL4:
  attach_name ns NONE = «none» ∧
  attach_name ns (SOME d) =
    case lookup d ns of
    | NONE => toString d
    | SOME name => concat [name; «@»; toString d] -/
def attach_name (ns : spt mlstring) : Option Nat → mlstring
  | none => mlit "none"
  | some d =>
      match sptree.lookup d ns with
      | none => mlint.num_to_str d
      | some name => concat [name, mlit "@", mlint.num_to_str d]

/- HOL4:
  const_part_to_display (Int i : const_part) =
    Item NONE «Int» [int_to_display i] ∧
  const_part_to_display (Con t vs) =
    Item NONE «Con» [num_to_display t; Tuple (MAP num_to_display vs)] ∧
  const_part_to_display (Str s) =
    Item NONE «Str» [String (concat [strlit "\""; s; strlit "\""])] ∧
  const_part_to_display (W64 w) =
    Item NONE «W64» [word_to_display (w2n w)] -/
def const_part_to_display : closLang.const_part → sExp
  | .Int i => Item none (mlit "Int") [int_to_display i]
  | .Con t vs => Item none (mlit "Con") [num_to_display t, Tuple (vs.map num_to_display)]
  | .Str s => Item none (mlit "Str") [.String (concat [mlit "\"", s, mlit "\""])]
  | .W64 w => Item none (mlit "W64") [word_to_display (w2n w)]

mutual
/- HOL4:
  const_to_display (ConstInt i : const) =
    Item NONE «ConstInt» [int_to_display i] ∧
  const_to_display (ConstCons t vs) =
    Item NONE «ConstCons» [num_to_display t; Tuple (const_to_display_list vs)] ∧
  const_to_display (ConstStr s) =
    Item NONE «ConstStr» [String (concat [strlit "\""; s; strlit "\""])] ∧
  const_to_display (ConstWord64 w) =
    Item NONE «ConstWord64» [word_to_display (w2n w)] -/
def const_to_display : closLang.const → sExp
  | .ConstInt i => Item none (mlit "ConstInt") [int_to_display i]
  | .ConstCons t vs => Item none (mlit "ConstCons") [num_to_display t, Tuple (const_to_display_list vs)]
  | .ConstStr s => Item none (mlit "ConstStr") [.String (concat [mlit "\"", s, mlit "\""])]
  | .ConstWord64 w => Item none (mlit "ConstWord64") [word_to_display (w2n w)]

/- HOL4:
  (const_to_display_list [] = []) ∧
  (const_to_display_list (x::xs) =
    const_to_display x :: const_to_display_list xs) -/
def const_to_display_list : List closLang.const → List sExp
  | [] => []
  | x :: xs => const_to_display x :: const_to_display_list xs
end

/- HOL4:
  clos_op_to_display ns op = case op of
    | GlobOp (Global num) => item_with_num «Global» num
    | GlobOp (SetGlobal num) => item_with_num «SetGlobal» num
    | GlobOp AllocGlobal => String «AllocGlobal»
    | GlobOp GlobalsPtr => String «GlobalsPtr»
    | GlobOp SetGlobalsPtr => String «SetGlobalsPtr»
    | BlockOp (Cons num) => item_with_num «Cons» num
    | BlockOp (ElemAt num) => item_with_num «ElemAt» num
    | BlockOp (TagLenEq n1 n2) => item_with_nums «TagLenEq» [n1; n2]
    | BlockOp (BoolTest test) => Item NONE «BoolTest» [test_to_display test]
    | BlockOp BoolNot => String «BoolNot»
    | BlockOp (LenEq num) => item_with_num «LenEq» num
    | BlockOp (TagEq num) => item_with_num «TagEq» num
    | BlockOp LengthBlock => String «LengthBlock»
    | BlockOp BoundsCheckBlock => String «BoundsCheckBlock»
    | BlockOp (ConsExtend num) => item_with_num «ConsExtend» num
    | BlockOp (FromList num) => item_with_num «FromList» num
    | BlockOp ListAppend => String «ListAppend»
    | BlockOp (Constant c) => Item NONE «Constant» [const_to_display c]
    | BlockOp Equal => String «Equal»
    | BlockOp PolyCompare => String «PolyCompare»
    | BlockOp PtrEqual => String «PtrEqual»
    | BlockOp (EqualConst c) => Item NONE «EqualConst» [const_part_to_display c]
    | BlockOp (Build bs) => Item NONE «Build» (MAP const_part_to_display bs)
    | MemOp Ref => String «Ref»
    | MemOp Update => String «Update»
    | MemOp El => String «El»
    | MemOp Length => String «Length»
    | MemOp LengthByte => String «LengthByte»
    | MemOp (RefByte b) => Item NONE «RefByte» [bool_to_display b]
    | MemOp RefArray => String «RefArray»
    | MemOp (ScanByte neq) => Item NONE «ScanByte» [bool_to_display neq]
    | MemOp DerefByte => String «DerefByte»
    | MemOp UpdateByte => String «UpdateByte»
    | MemOp DerefBit => String «DerefBit»
    | MemOp UpdateBit => String «UpdateBit»
    | MemOp ConcatByteVec => String «ConcatByteVec»
    | MemOp (CopyWord b) => Item NONE «CopyWord» [bool_to_display b]
    | MemOp (CopyByte b) => Item NONE «CopyByte» [bool_to_display b]
    | MemOp FromListByte => String «FromListByte»
    | MemOp ToListByte => String «ToListByte»
    | MemOp LengthByteVec => String «LengthByteVec»
    | MemOp DerefByteVec => String «DerefByteVec»
    | MemOp BoundsCheckArray => String «BoundsCheckArray»
    | MemOp BoundsCheckBit => String «BoundsCheckBit»
    | MemOp (BoundsCheckByte b) => Item NONE «BoundsCheckByte» [bool_to_display b]
    | MemOp closLang$ConfigGC => String «ConfigGC»
    | MemOp (StringCmp b opb) => Item NONE «StringCmp» [bool_to_display b;
                                                                 opb_to_display opb]
    | MemOp XorByte => String «XorByte»
    | MemOp (MutCons tag i) => item_with_nums «MutCons» [tag; i]
    | MemOp UpdateCons => String «UpdateCons»
    | MemOp FinaliseCons => String «FinaliseCons»
    | Label num => Item NONE «Label» [String (attach_name ns (SOME num))]
    | FFI s => Item NONE «FFI» [string_imp s]
    | IntOp (Const i) => Item NONE «Const» [int_to_display i]
    | IntOp Add => String «Add»
    | IntOp Sub => String «Sub»
    | IntOp Mult => String «Mult»
    | IntOp Div => String «Div»
    | IntOp Mod => String «Mod»
    | IntOp Less => String «Less»
    | IntOp LessEq => String «LessEq»
    | IntOp Greater => String «Greater»
    | IntOp GreaterEq => String «GreaterEq»
    | IntOp (IsSmallnum b) => Item NONE «IsSmallnum» [bool_to_display b]
    | IntOp (Smallnum SmallAdd) => String «SmallAdd»
    | IntOp (Smallnum SmallSub) => String «SmallSub»
    | IntOp (Smallnum SmallMult) => String «SmallMult»
    | IntOp (Smallnum SmallDiv) => String «SmallDiv»
    | IntOp (Smallnum SmallMod) => String «SmallMod»
    | IntOp (Smallnum SmallLess) => String «SmallLess»
    | IntOp (Smallnum SmallLessEq) => String «SmallLessEq»
    | IntOp (Smallnum SmallGreater) => String «SmallGreater»
    | IntOp (Smallnum SmallGreaterEq) => String «SmallGreaterEq»
    | IntOp (Smallnum SmallEqual) => String «SmallEqual»
    | WordOp (WordOpw ws op) => Item NONE «WordOp»
                                     [word_size_to_display ws;
                                      opw_to_display op]
    | WordOp (WordShift ws sh num) => Item NONE «WordShift»
                                           [word_size_to_display ws;
                                            shift_to_display sh;
                                            num_to_display num]
    | WordOp (WordShiftVar ws sh) => Item NONE «WordShiftVar»
                                           [word_size_to_display ws;
                                            shift_to_display sh]
    | WordOp (WordTest ws test) => Item NONE «WordTest»
                                        [word_size_to_display ws;
                                         test_to_display test]
    | WordOp WordFromInt => String «WordFromInt»
    | WordOp WordToInt => String «WordToInt»
    | WordOp (WordFromWord b) => Item NONE «WordFromWord» [bool_to_display b]
    | WordOp (FP_cmp cmp) => fp_cmp_to_display cmp
    | WordOp (FP_uop op) => fp_uop_to_display op
    | WordOp (FP_bop op) => fp_bop_to_display op
    | WordOp (FP_top op) => fp_top_to_display op
    | Install => String «Install»
    | ThunkOp t => thunk_op_to_display t -/
def clos_op_to_display (ns : spt mlstring) : closLang.op → sExp
  | .GlobOp (.Global num) => item_with_num (mlit "Global") num
  | .GlobOp (.SetGlobal num) => item_with_num (mlit "SetGlobal") num
  | .GlobOp .AllocGlobal => .String (mlit "AllocGlobal")
  | .GlobOp .GlobalsPtr => .String (mlit "GlobalsPtr")
  | .GlobOp .SetGlobalsPtr => .String (mlit "SetGlobalsPtr")
  | .BlockOp (.Cons num) => item_with_num (mlit "Cons") num
  | .BlockOp (.ElemAt num) => item_with_num (mlit "ElemAt") num
  | .BlockOp (.TagLenEq n1 n2) => item_with_nums (mlit "TagLenEq") [n1, n2]
  | .BlockOp (.BoolTest test) => Item none (mlit "BoolTest") [test_to_display test]
  | .BlockOp .BoolNot => .String (mlit "BoolNot")
  | .BlockOp (.LenEq num) => item_with_num (mlit "LenEq") num
  | .BlockOp (.TagEq num) => item_with_num (mlit "TagEq") num
  | .BlockOp .LengthBlock => .String (mlit "LengthBlock")
  | .BlockOp .BoundsCheckBlock => .String (mlit "BoundsCheckBlock")
  | .BlockOp (.ConsExtend num) => item_with_num (mlit "ConsExtend") num
  | .BlockOp (.FromList num) => item_with_num (mlit "FromList") num
  | .BlockOp .ListAppend => .String (mlit "ListAppend")
  | .BlockOp (.Constant c) => Item none (mlit "Constant") [const_to_display c]
  | .BlockOp .Equal => .String (mlit "Equal")
  | .BlockOp .PolyCompare => .String (mlit "PolyCompare")
  | .BlockOp .PtrEqual => .String (mlit "PtrEqual")
  | .BlockOp (.EqualConst c) => Item none (mlit "EqualConst") [const_part_to_display c]
  | .BlockOp (.Build bs) => Item none (mlit "Build") (MAP const_part_to_display bs)
  | .MemOp .Ref => .String (mlit "Ref")
  | .MemOp .Update => .String (mlit "Update")
  | .MemOp .El => .String (mlit "El")
  | .MemOp .Length => .String (mlit "Length")
  | .MemOp .LengthByte => .String (mlit "LengthByte")
  | .MemOp (.RefByte b) => Item none (mlit "RefByte") [bool_to_display b]
  | .MemOp .RefArray => .String (mlit "RefArray")
  | .MemOp (.ScanByte neq) => Item none (mlit "ScanByte") [bool_to_display neq]
  | .MemOp .DerefByte => .String (mlit "DerefByte")
  | .MemOp .UpdateByte => .String (mlit "UpdateByte")
  | .MemOp .DerefBit => .String (mlit "DerefBit")
  | .MemOp .UpdateBit => .String (mlit "UpdateBit")
  | .MemOp .ConcatByteVec => .String (mlit "ConcatByteVec")
  | .MemOp (.CopyWord b) => Item none (mlit "CopyWord") [bool_to_display b]
  | .MemOp (.CopyByte b) => Item none (mlit "CopyByte") [bool_to_display b]
  | .MemOp .FromListByte => .String (mlit "FromListByte")
  | .MemOp .ToListByte => .String (mlit "ToListByte")
  | .MemOp .LengthByteVec => .String (mlit "LengthByteVec")
  | .MemOp .DerefByteVec => .String (mlit "DerefByteVec")
  | .MemOp .BoundsCheckArray => .String (mlit "BoundsCheckArray")
  | .MemOp .BoundsCheckBit => .String (mlit "BoundsCheckBit")
  | .MemOp (.BoundsCheckByte b) => Item none (mlit "BoundsCheckByte") [bool_to_display b]
  | .MemOp .ConfigGC => .String (mlit "ConfigGC")
  | .MemOp (.StringCmp b opb) => Item none (mlit "StringCmp") [bool_to_display b, opb_to_display opb]
  | .MemOp .XorByte => .String (mlit "XorByte")
  | .MemOp (.MutCons tag i) => item_with_nums (mlit "MutCons") [tag, i]
  | .MemOp .UpdateCons => .String (mlit "UpdateCons")
  | .MemOp .FinaliseCons => .String (mlit "FinaliseCons")
  | .Label num => Item none (mlit "Label") [.String (attach_name ns (some num))]
  | .FFI s => Item none (mlit "FFI") [string_imp s]
  | .IntOp (.Const i) => Item none (mlit "Const") [int_to_display i]
  | .IntOp .Add => .String (mlit "Add")
  | .IntOp .Sub => .String (mlit "Sub")
  | .IntOp .Mult => .String (mlit "Mult")
  | .IntOp .Div => .String (mlit "Div")
  | .IntOp .Mod => .String (mlit "Mod")
  | .IntOp .Less => .String (mlit "Less")
  | .IntOp .LessEq => .String (mlit "LessEq")
  | .IntOp .Greater => .String (mlit "Greater")
  | .IntOp .GreaterEq => .String (mlit "GreaterEq")
  | .IntOp (.IsSmallnum b) => Item none (mlit "IsSmallnum") [bool_to_display b]
  | .IntOp (.Smallnum .SmallAdd) => .String (mlit "SmallAdd")
  | .IntOp (.Smallnum .SmallSub) => .String (mlit "SmallSub")
  | .IntOp (.Smallnum .SmallMult) => .String (mlit "SmallMult")
  | .IntOp (.Smallnum .SmallDiv) => .String (mlit "SmallDiv")
  | .IntOp (.Smallnum .SmallMod) => .String (mlit "SmallMod")
  | .IntOp (.Smallnum .SmallLess) => .String (mlit "SmallLess")
  | .IntOp (.Smallnum .SmallLessEq) => .String (mlit "SmallLessEq")
  | .IntOp (.Smallnum .SmallGreater) => .String (mlit "SmallGreater")
  | .IntOp (.Smallnum .SmallGreaterEq) => .String (mlit "SmallGreaterEq")
  | .IntOp (.Smallnum .SmallEqual) => .String (mlit "SmallEqual")
  | .WordOp (.WordOpw ws op) => Item none (mlit "WordOp") [word_size_to_display ws, opw_to_display op]
  | .WordOp (.WordShift ws sh num) => Item none (mlit "WordShift")
      [word_size_to_display ws, shift_to_display sh, num_to_display num]
  | .WordOp (.WordShiftVar ws sh) => Item none (mlit "WordShiftVar")
      [word_size_to_display ws, shift_to_display sh]
  | .WordOp (.WordTest ws test) => Item none (mlit "WordTest")
      [word_size_to_display ws, test_to_display test]
  | .WordOp .WordFromInt => .String (mlit "WordFromInt")
  | .WordOp .WordToInt => .String (mlit "WordToInt")
  | .WordOp (.WordFromWord b) => Item none (mlit "WordFromWord") [bool_to_display b]
  | .WordOp (.FP_cmp cmp) => fp_cmp_to_display cmp
  | .WordOp (.FP_uop op) => fp_uop_to_display op
  | .WordOp (.FP_bop op) => fp_bop_to_display op
  | .WordOp (.FP_top op) => fp_top_to_display op
  | .Install => .String (mlit "Install")
  | .ThunkOp t => thunk_op_to_display t

/- HOL4:
  commas [] = «» ∧
  commas [x] = x ∧
  commas (x::xs) = x ^ «,» ^ commas xs -/
def commas : List mlstring → mlstring
  | [] => mlit ""
  | [x] => x
  | x :: y :: ys => strcat x (strcat (mlit ",") (commas (y :: ys)))

mutual
/- HOL4:
  (clos_to_display ns h (Var t n) =
    Item (SOME t) «var» [display_num_as_varn (h-n-1)]) /\
  (clos_to_display ns h (If t x1 x2 x3) =
    Item (SOME t) «if» [clos_to_display ns h x1; clos_to_display ns h x2;
        clos_to_display ns h x3]) /\
  (clos_to_display ns h (closLang$Let t xs x) =
    separate_lines «let»
        [Tuple (clos_to_display_lets ns h (LENGTH xs - 1) xs);
            clos_to_display ns (h + LENGTH xs) x]) /\
  (clos_to_display ns h (Raise t x) =
    Item (SOME t) «raise» [clos_to_display ns h x]) /\
  (clos_to_display ns h (Tick t x) =
    Item (SOME t) «tick» [clos_to_display ns h x]) /\
  (clos_to_display ns h (Handle t x y) =
    Item (SOME t) «handle»
        [clos_to_display ns h x; display_num_as_varn h;
            clos_to_display ns (h+1) y]) /\
  (clos_to_display ns h (Call t ticks dest xs) =
    Item (SOME t) «call»
      ([num_to_display ticks; String (attach_name ns (SOME dest))] ++
       (clos_to_display_list ns h xs))) /\
  (clos_to_display ns h (App t opt_n x xs) =
    Item (SOME t) «app»
        ([option_to_display num_to_display opt_n;
          clos_to_display ns h x] ++ (clos_to_display_list ns h xs))) /\
  (clos_to_display ns h (Fn name_hint n1 n2 vn x) =
    Item (SOME None) (add_name_hint «fn» name_hint)
        [option_to_display num_to_display n1;
         option_to_display (list_to_display num_to_display) n2;
         list_to_display string_imp (num_to_varn_list h vn);
         clos_to_display ns h x]) /\
  (clos_to_display ns h (closLang$Letrec name_hint n1 n2 es e) =
    Item (SOME None) (add_name_hint «letrec» (commas name_hint))
        [option_to_display num_to_display n1;
         option_to_display (list_to_display num_to_display) n2;
         Tuple (clos_to_display_letrecs ns h (LENGTH es-1) (LENGTH es) es);
         clos_to_display ns h e]) /\
  (clos_to_display ns h (Op t op xs) =
    Item (SOME t) «op» (clos_op_to_display LN op ::
        (clos_to_display_list ns h xs))) -/
def clos_to_display (ns : spt mlstring) (h : Nat) : closLang.exp → sExp
  | .Var t n => Item (some t) (mlit "var") [display_num_as_varn (h - n - 1)]
  | .If t x y z => Item (some t) (mlit "if")
      [clos_to_display ns h x, clos_to_display ns h y, clos_to_display ns h z]
  | .Let _ xs x => separate_lines (mlit "let")
      [Tuple (clos_to_display_lets ns h (xs.length - 1) xs), clos_to_display ns (h + xs.length) x]
  | .Raise t x => Item (some t) (mlit "raise") [clos_to_display ns h x]
  | .Tick t x => Item (some t) (mlit "tick") [clos_to_display ns h x]
  | .Handle t x y => Item (some t) (mlit "handle")
      [clos_to_display ns h x, display_num_as_varn h, clos_to_display ns (h + 1) y]
  | .Call t ticks dest xs => Item (some t) (mlit "call")
      ([num_to_display ticks, displayLang.String (attach_name ns (some dest))] ++ clos_to_display_list ns h xs)
  | .App t opt_n x xs => Item (some t) (mlit "app")
      ([option_to_display num_to_display opt_n, clos_to_display ns h x] ++ clos_to_display_list ns h xs)
  | .Fn hint n1 n2 vn x => Item (some .None) (add_name_hint (mlit "fn") hint)
      [option_to_display num_to_display n1, option_to_display (list_to_display num_to_display) n2,
       list_to_display string_imp (num_to_varn_list h vn), clos_to_display ns h x]
  | .Letrec hints n1 n2 es e => Item (some .None) (add_name_hint (mlit "letrec") (commas hints))
      [option_to_display num_to_display n1, option_to_display (list_to_display num_to_display) n2,
       Tuple (clos_to_display_letrecs ns h (es.length - 1) es.length es), clos_to_display ns h e]
  | .Op t op xs => Item (some t) (mlit "op") (clos_op_to_display LN op :: clos_to_display_list ns h xs)

/- HOL4:
  (clos_to_display_list ns h [] = []) ∧
  (clos_to_display_list ns h (x::xs) =
    clos_to_display ns h x :: clos_to_display_list ns h xs) -/
def clos_to_display_list (ns : spt mlstring) (h : Nat) : List closLang.exp → List sExp
  | [] => []
  | x :: xs => clos_to_display ns h x :: clos_to_display_list ns h xs

/- HOL4:
  (clos_to_display_lets ns h i [] = []) /\
  (clos_to_display_lets ns h i (x::xs) =
    Tuple [display_num_as_varn (h+i); String «<-»; clos_to_display ns h x]
      :: clos_to_display_lets ns h (i-1) xs) -/
def clos_to_display_lets (ns : spt mlstring) (h i : Nat) : List closLang.exp → List sExp
  | [] => []
  | x :: xs =>
      Tuple [display_num_as_varn (h + i), .String (mlit "<-"), clos_to_display ns h x] ::
        clos_to_display_lets ns h (i - 1) xs

/- HOL4:
  (clos_to_display_letrecs ns h i len [] = []) /\
  (clos_to_display_letrecs ns h i len ((vn,e)::es) =
    Tuple [display_num_as_varn (h+i);
        list_to_display string_imp (num_to_varn_list (h+len-1) vn);
        clos_to_display ns (h+len+vn) e]
    :: clos_to_display_letrecs ns h (i-1) len es) -/
def clos_to_display_letrecs (ns : spt mlstring) (h i len : Nat) : List (Nat × closLang.exp) → List sExp
  | [] => []
  | (vn, e) :: es =>
      Tuple [display_num_as_varn (h + i), list_to_display string_imp (num_to_varn_list (h + len - 1) vn),
        clos_to_display ns (h + len + vn) e] :: clos_to_display_letrecs ns h (i - 1) len es
end

/- HOL4:
  clos_fun_to_display names (n,argc,body,md) =
    Tuple [String «func»;
           String (attach_name names (SOME n));
           Tuple (REVERSE $ GENLIST display_num_as_varn argc);
           clos_to_display names argc body] -/
def clos_fun_to_display {α : Type} (names : spt mlstring) : Nat × Nat × closLang.exp × α → sExp
  | (k, argc, body, _) => Tuple [.String (mlit "func"), .String (attach_name names (some k)),
      Tuple (REVERSE (GENLIST display_num_as_varn argc)), clos_to_display names argc body]

/- HOL4:
  clos_dec_to_display names dec =
    Tuple [String «dec»;
           clos_to_display names 0 dec] -/
def clos_dec_to_display (names : spt mlstring) (dec : closLang.exp) : sExp :=
  Tuple [.String (mlit "dec"), clos_to_display names 0 dec]

mutual
/- HOL4:
  (bvl_to_display ns h (Var n) =
    Item NONE «var» [display_num_as_varn (h-n-1)]) /\
  (bvl_to_display ns h (If x1 x2 x3) =
    Item NONE «if» [bvl_to_display ns h x1; bvl_to_display ns h x2;
        bvl_to_display ns h x3]) /\
  (bvl_to_display ns h (bvl$Let xs x) =
    separate_lines «let»
        (bvl_to_display_lets ns h (LENGTH xs - 1) xs ++
            [bvl_to_display ns (h + LENGTH xs) x])) /\
  (bvl_to_display ns h (Raise x) =
    Item NONE «raise» [bvl_to_display ns h x]) /\
  (bvl_to_display ns h (Tick x) =
    Item NONE «tick» [bvl_to_display ns h x]) /\
  (bvl_to_display ns h (Handle x y) =
    Item NONE «handle»
        [bvl_to_display ns h x; display_num_as_varn h;
            bvl_to_display ns (h+1) y]) /\
  (bvl_to_display ns h (Call ticks dest xs) =
    Item NONE «call»
         (String (attach_name ns dest) ::
          (bvl_to_display_list ns h xs))) /\
  (bvl_to_display ns h (Force loc n) =
    Item NONE «force»
         [display_num_as_varn (h-n-1); String (attach_name ns (SOME loc))]) /\
  (bvl_to_display ns h (Op op xs) =
    Item NONE «op» (clos_op_to_display ns op ::
                             (bvl_to_display_list ns h xs))) -/
def bvl_to_display (ns : spt mlstring) (h : Nat) : bvl.exp → sExp
  | .Var i => Item none (mlit "var") [display_num_as_varn (h - i - 1)]
  | .If x y z => Item none (mlit "if")
      [bvl_to_display ns h x, bvl_to_display ns h y, bvl_to_display ns h z]
  | .Let xs x => separate_lines (mlit "let")
      (bvl_to_display_lets ns h (xs.length - 1) xs ++ [bvl_to_display ns (h + xs.length) x])
  | .Raise x => Item none (mlit "raise") [bvl_to_display ns h x]
  | .Tick x => Item none (mlit "tick") [bvl_to_display ns h x]
  | .Handle x y => Item none (mlit "handle")
      [bvl_to_display ns h x, display_num_as_varn h, bvl_to_display ns (h + 1) y]
  | .Call _ dest xs => Item none (mlit "call")
      (.String (attach_name ns dest) :: bvl_to_display_list ns h xs)
  | .Force loc i => Item none (mlit "force")
      [display_num_as_varn (h - i - 1), .String (attach_name ns (some loc))]
  | .Op op xs => Item none (mlit "op") (clos_op_to_display ns op :: bvl_to_display_list ns h xs)

/- HOL4:
  (bvl_to_display_list ns h [] = []) ∧
  (bvl_to_display_list ns h (x::xs) =
    bvl_to_display ns h x :: bvl_to_display_list ns h xs) -/
def bvl_to_display_list (ns : spt mlstring) (h : Nat) : List bvl.exp → List sExp
  | [] => []
  | x :: xs => bvl_to_display ns h x :: bvl_to_display_list ns h xs

/- HOL4:
  (bvl_to_display_lets ns h i [] = []) /\
  (bvl_to_display_lets ns h i (x::xs) =
    Tuple [display_num_as_varn (h+i); String «<-»; bvl_to_display ns h x]
    :: bvl_to_display_lets ns h (i-1) xs) -/
def bvl_to_display_lets (ns : spt mlstring) (h i : Nat) : List bvl.exp → List sExp
  | [] => []
  | x :: xs =>
      Tuple [display_num_as_varn (h + i), .String (mlit "<-"), bvl_to_display ns h x] ::
        bvl_to_display_lets ns h (i - 1) xs
end

/- HOL4:
  bvl_fun_to_display names (n,argc,body,md) =
    Tuple [String «func»;
           String (attach_name names (SOME n));
           Tuple (REVERSE $ GENLIST display_num_as_varn argc);
           bvl_to_display names argc body] -/
def bvl_fun_to_display {α : Type} (names : spt mlstring) : Nat × Nat × bvl.exp × α → sExp
  | (k, argc, body, _) => Tuple [.String (mlit "func"), .String (attach_name names (some k)),
      Tuple (REVERSE (GENLIST display_num_as_varn argc)), bvl_to_display names argc body]

mutual
/- HOL4:
  (bvi_to_display ns h (Var n) =
    Item NONE «var» [display_num_as_varn (h-n-1)]) /\
  (bvi_to_display ns h (If x1 x2 x3) =
    Item NONE «if» [bvi_to_display ns h x1; bvi_to_display ns h x2;
        bvi_to_display ns h x3]) /\
  (bvi_to_display ns h (bvi$Let xs x) =
    separate_lines «let»
        (bvi_to_display_lets ns h (LENGTH xs - 1) xs ++
            [bvi_to_display ns (h + LENGTH xs) x])) /\
  (bvi_to_display ns h (Raise x) =
    Item NONE «raise» [bvi_to_display ns h x]) /\
  (bvi_to_display ns h (Tick x) =
    Item NONE «tick» [bvi_to_display ns h x]) /\
  (bvi_to_display ns h (Call ticks dest xs handler) =
    Item NONE «call»
         (String (attach_name ns dest) ::
          (bvi_to_display_list ns h xs) ++
          (case handler of
           | NONE => []
           | SOME e => [Item NONE «handler» [display_num_as_varn h;
                                                      empty_item «->»;
                                                      bvi_to_display ns (h+1) e]]))) /\
  (bvi_to_display ns h (Force loc n) =
    Item NONE «force»
         [display_num_as_varn (h-n-1); String (attach_name ns (SOME loc))]) ∧
  (bvi_to_display ns h (Op op xs) =
    Item NONE «op» (clos_op_to_display ns op ::
                             (bvi_to_display_list ns h xs)))  ∧
  (bvi_to_display ns h (Return xs) =
    Item NONE «return» (bvi_to_display_list ns h xs)) ∧
  (bvi_to_display ns h (LetCall rets ticks dest xs y) =
    separate_lines «letcall»
        [Item NONE «call»
           (String (attach_name ns (SOME dest)) :: bvi_to_display_list ns h xs);
         Tuple (REVERSE $ GENLIST (λi. display_num_as_varn (h+i)) rets);
         bvi_to_display ns (h + rets) y]) -/
def bvi_to_display (ns : spt mlstring) (h : Nat) : bvi.exp → sExp
  | .Var i => Item none (mlit "var") [display_num_as_varn (h - i - 1)]
  | .If x y z => Item none (mlit "if")
      [bvi_to_display ns h x, bvi_to_display ns h y, bvi_to_display ns h z]
  | .Let xs x => separate_lines (mlit "let")
      (bvi_to_display_lets ns h (xs.length - 1) xs ++ [bvi_to_display ns (h + xs.length) x])
  | .Raise x => Item none (mlit "raise") [bvi_to_display ns h x]
  | .Tick x => Item none (mlit "tick") [bvi_to_display ns h x]
  | .Call _ dest xs handler =>
      let extra := match handler with
        | none => []
        | some e => [Item none (mlit "handler")
            [display_num_as_varn h, empty_item (mlit "->"), bvi_to_display ns (h + 1) e]]
      Item none (mlit "call") (.String (attach_name ns dest) :: (bvi_to_display_list ns h xs ++ extra))
  | .Force loc i => Item none (mlit "force")
      [display_num_as_varn (h - i - 1), .String (attach_name ns (some loc))]
  | .Op op xs => Item none (mlit "op") (clos_op_to_display ns op :: bvi_to_display_list ns h xs)
  | .Return xs => Item none (mlit "return") (bvi_to_display_list ns h xs)
  | .LetCall rets _ dest xs y => separate_lines (mlit "letcall")
      [Item none (mlit "call") (.String (attach_name ns (some dest)) :: bvi_to_display_list ns h xs),
       Tuple (REVERSE (GENLIST (fun i => display_num_as_varn (h + i)) rets)),
       bvi_to_display ns (h + rets) y]

/- HOL4:
  (bvi_to_display_list ns h [] = []) ∧
  (bvi_to_display_list ns h (x::xs) =
    bvi_to_display ns h x :: bvi_to_display_list ns h xs) -/
def bvi_to_display_list (ns : spt mlstring) (h : Nat) : List bvi.exp → List sExp
  | [] => []
  | x :: xs => bvi_to_display ns h x :: bvi_to_display_list ns h xs

/- HOL4:
  (bvi_to_display_lets ns h i [] = []) /\
  (bvi_to_display_lets ns h i (x::xs) =
    Tuple [display_num_as_varn (h+i); String «<-»; bvi_to_display ns h x]
    :: bvi_to_display_lets ns h (i-1) xs) -/
def bvi_to_display_lets (ns : spt mlstring) (h i : Nat) : List bvi.exp → List sExp
  | [] => []
  | x :: xs =>
      Tuple [display_num_as_varn (h + i), .String (mlit "<-"), bvi_to_display ns h x] ::
        bvi_to_display_lets ns h (i - 1) xs
end

/- HOL4:
  bvi_fun_to_display names (n,argc,body,md) =
    Tuple [String «func»;
           String (attach_name names (SOME n));
           Tuple (REVERSE $ GENLIST display_num_as_varn argc);
           bvi_to_display names argc body] -/
def bvi_fun_to_display {α : Type} (names : spt mlstring) : Nat × Nat × bvi.exp × α → sExp
  | (k, argc, body, _) => Tuple [.String (mlit "func"), .String (attach_name names (some k)),
      Tuple (REVERSE (GENLIST display_num_as_varn argc)), bvi_to_display names argc body]

/- HOL4:
  num_set_to_display ns =
    String $ concat [«{»;
                     commas (MAP toString (MAP FST (sptree$toSortedAList ns)));
                     «}»] -/
def num_set_to_display {α : Type} (ns : spt α) : sExp :=
  .String (concat [mlit "{", commas (((sptree.toSortedAList ns).map Prod.fst).map mlint.num_to_str), mlit "}"])

/- HOL4:
  data_seqs z =
    case z of
    | dataLang$Seq x y => Append (data_seqs x) (data_seqs y)
    | _ => List [z] -/
def data_seqs : dataLang.prog → app_list dataLang.prog
  | .Seq x y => .Append (data_seqs x) (data_seqs y)
  | z => .List [z]

mutual
/- HOL4:
  (data_prog_to_display 0 ns prog = empty_item «...» ) ∧
  (data_prog_to_display (SUC k) ns prog =
      case prog of
    | dataLang$Skip => empty_item «skip»
    | dataLang$Move x y => Tuple
        [num_to_display x; String «:=»; num_to_display y]
    | Call rets target args NONE => Item NONE «call»
        [option_to_display (\(x, y). Tuple
                [list_to_display num_to_display x;
                 num_set_to_display y]) rets;
            String (attach_name ns target);
            list_to_display num_to_display args;
            empty_item «none»]
     | Call rets target args (SOME (v, handler)) => Item NONE «call»
        [option_to_display (\(x, y). Tuple
                [list_to_display num_to_display x;
                 num_set_to_display y]) rets;
            String (attach_name ns target);
            list_to_display num_to_display args;
            Item NONE «some» [Tuple [num_to_display v;
                data_prog_to_display k ns handler]]]
    | Force ret loc src => Item NONE «force»
        [option_to_display (\(x, y). Tuple
                [num_to_display x; num_set_to_display y]) ret;
         num_to_display loc;
         num_to_display src]
    | Assign n op args n_set => Tuple
        [num_to_display n;
         String «:=»;
         clos_op_to_display ns op;
            list_to_display num_to_display args;
            option_to_display num_set_to_display n_set]
    | Seq x y =>
        (let xs = append (Append (data_seqs x) (data_seqs y)) in
           separate_lines «seq» (data_prog_to_display_list k ns xs))
    | If n x y => Item NONE «if»
        [num_to_display n; data_prog_to_display k ns x; data_prog_to_display k ns y]
    | MakeSpace n ns => Item NONE «make_space»
        [num_to_display n; num_set_to_display ns]
    | Raise n => Item NONE «raise» [num_to_display n]
    | Return ns => Item NONE «return» [list_to_display num_to_display ns]
    | Tick => empty_item «tick»
  ) -/
def data_prog_to_display : Nat → spt mlstring → dataLang.prog → sExp
  | 0, _, _ => empty_item (mlit "...")
  | k + 1, ns, prog =>
    match prog with
    | .Skip => empty_item (mlit "skip")
    | .Move x y => Tuple [num_to_display x, .String (mlit ":="), num_to_display y]
    | .Call rets target args handler => Item none (mlit "call")
        [option_to_display (fun (x, y) => Tuple [list_to_display num_to_display x, num_set_to_display y]) rets,
         .String (attach_name ns target), list_to_display num_to_display args,
         option_to_display (fun (v, p) => Tuple [num_to_display v, data_prog_to_display k ns p]) handler]
    | .Force ret loc src => Item none (mlit "force")
        [option_to_display (fun (x, y) => Tuple [num_to_display x, num_set_to_display y]) ret,
         num_to_display loc, num_to_display src]
    | .Assign n op args n_set => Tuple
        [num_to_display n, .String (mlit ":="), clos_op_to_display ns op,
         list_to_display num_to_display args, option_to_display num_set_to_display n_set]
    | .Seq x y =>
        let xs := misc.append (.Append (data_seqs x) (data_seqs y))
        separate_lines (mlit "seq") (data_prog_to_display_list k ns xs)
    | .If n x y => Item none (mlit "if")
        [num_to_display n, data_prog_to_display k ns x, data_prog_to_display k ns y]
    | .MakeSpace n live => Item none (mlit "make_space") [num_to_display n, num_set_to_display live]
    | .Raise n => Item none (mlit "raise") [num_to_display n]
    | .Return vs => Item none (mlit "return") [list_to_display num_to_display vs]
    | .Tick => empty_item (mlit "tick")

/- HOL4:
  (data_prog_to_display_list k ns [] = []) ∧
  (data_prog_to_display_list k ns (x::xs) =
    case k of
      0 => []
    | SUC k =>
    data_prog_to_display k ns x :: data_prog_to_display_list k ns xs) -/
def data_prog_to_display_list : Nat → spt mlstring → List dataLang.prog → List sExp
  | _, _, [] => []
  | 0, _, _ :: _ => []
  | k + 1, ns, x :: xs => data_prog_to_display k ns x :: data_prog_to_display_list k ns xs
end

/- HOL4:
  data_fun_to_display names (n,argc,body,md) =
    Tuple [String «func»;
           String (attach_name names (SOME n));
           Tuple (GENLIST num_to_display argc);
           data_prog_to_display 1000000000 names body] -/
def data_fun_to_display {α : Type} (names : spt mlstring) : Nat × Nat × dataLang.prog × α → sExp
  | (k, argc, body, _) => Tuple [.String (mlit "func"), .String (attach_name names (some k)),
      Tuple (GENLIST num_to_display argc), data_prog_to_display 1000000000 names body]

/- HOL4:
  asm_binop_to_display op = case op of
    | asm$Add => empty_item «Add»
    | Sub => empty_item «Sub»
    | And => empty_item «And»
    | Or => empty_item «Or»
    | Xor => empty_item «Xor» -/
def asm_binop_to_display : asm.binop → sExp
  | .Add => empty_item (mlit "Add")
  | .Sub => empty_item (mlit "Sub")
  | .And => empty_item (mlit "And")
  | .Or => empty_item (mlit "Or")
  | .Xor => empty_item (mlit "Xor")

/- HOL4:
  asm_reg_imm_to_display reg_imm = case reg_imm of
    | asm$Reg reg => item_with_num «Reg» reg
    | Imm imm => Item NONE «Imm» [int_to_display imm] -/
def asm_reg_imm_to_display : asm.reg_imm → sExp
  | .Reg reg => item_with_num (mlit "Reg") reg
  | .Imm imm => Item none (mlit "Imm") [int_to_display imm]

/- HOL4:
  asm_arith_to_display op = case op of
    | asm$Binop bop n1 n2 reg_imm => Item NONE «Binop»
        [asm_binop_to_display bop; num_to_display n1; num_to_display n2;
            asm_reg_imm_to_display reg_imm]
    | asm$Shift sh n1 n2 n3 => Item NONE «Shift»
        [shift_to_display sh;
         num_to_display n1;
         num_to_display n2;
         asm_reg_imm_to_display n3]
    | Div n1 n2 n3 => item_with_nums «Div» [n1; n2; n3]
    | LongMul n1 n2 n3 n4 => item_with_nums «LongMul» [n1; n2; n3; n4]
    | LongDiv n1 n2 n3 n4 n5 => item_with_nums «LongDiv» [n1; n2; n3; n4; n5]
    | AddCarry n1 n2 n3 n4 => item_with_nums «AddCarry» [n1; n2; n3; n4]
    | AddOverflow n1 n2 n3 n4 => item_with_nums «AddOverflow» [n1; n2; n3; n4]
    | SubOverflow n1 n2 n3 n4 => item_with_nums «SubOverflow» [n1; n2; n3; n4]
    | IMul rd ra rb ro => item_with_nums «IMul» [rd; ra; rb; ro]
    | IDiv rq rr ra rb => item_with_nums «IDiv» [rq; rr; ra; rb] -/
def asm_arith_to_display : asm.arith → sExp
  | .Binop bop n1 n2 reg_imm => Item none (mlit "Binop")
      [asm_binop_to_display bop, num_to_display n1, num_to_display n2, asm_reg_imm_to_display reg_imm]
  | .Shift sh n1 n2 n3 => Item none (mlit "Shift")
      [shift_to_display sh, num_to_display n1, num_to_display n2, asm_reg_imm_to_display n3]
  | .Div n1 n2 n3 => item_with_nums (mlit "Div") [n1, n2, n3]
  | .LongMul n1 n2 n3 n4 => item_with_nums (mlit "LongMul") [n1, n2, n3, n4]
  | .LongDiv n1 n2 n3 n4 n5 => item_with_nums (mlit "LongDiv") [n1, n2, n3, n4, n5]
  | .AddCarry n1 n2 n3 n4 => item_with_nums (mlit "AddCarry") [n1, n2, n3, n4]
  | .AddOverflow n1 n2 n3 n4 => item_with_nums (mlit "AddOverflow") [n1, n2, n3, n4]
  | .SubOverflow n1 n2 n3 n4 => item_with_nums (mlit "SubOverflow") [n1, n2, n3, n4]
  | .IMul rd ra rb ro => item_with_nums (mlit "IMul") [rd, ra, rb, ro]
  | .IDiv rq rr ra rb => item_with_nums (mlit "IDiv") [rq, rr, ra, rb]

/- HOL4:
  asm_addr_to_display addr = case addr of
    | Addr reg w => Item NONE «Addr»
                         [num_to_display reg; int_to_display w] -/
def asm_addr_to_display : asm.addr → sExp
  | .Addr reg w => Item none (mlit "Addr") [num_to_display reg, int_to_display w]

/- HOL4:
  asm_memop_to_display op = case op of
    | Load => empty_item «Load»
    | Load8 => empty_item «Load8»
    | Load16 => empty_item «Load16»
    | Load32 => empty_item «Load32»
    | Store => empty_item «Store»
    | Store8 => empty_item «Store8»
    | Store16 => empty_item «Store16»
    | Store32 => empty_item «Store32» -/
def asm_memop_to_display : asm.memop → sExp
  | .Load => empty_item (mlit "Load")
  | .Load8 => empty_item (mlit "Load8")
  | .Load16 => empty_item (mlit "Load16")
  | .Load32 => empty_item (mlit "Load32")
  | .Store => empty_item (mlit "Store")
  | .Store8 => empty_item (mlit "Store8")
  | .Store16 => empty_item (mlit "Store16")
  | .Store32 => empty_item (mlit "Store32")

/- HOL4:
  asm_cmp_to_display op = case op of
    | Equal => empty_item «Equal»
    | Lower => empty_item «Lower»
    | Less => empty_item «Less»
    | Test => empty_item «Test»
    | NotEqual => empty_item «NotEqual»
    | NotLower => empty_item «NotLower»
    | NotLess => empty_item «NotLess»
    | NotTest => empty_item «NotTest» -/
def asm_cmp_to_display : asm.cmp → sExp
  | .Equal => empty_item (mlit "Equal")
  | .Lower => empty_item (mlit "Lower")
  | .Less => empty_item (mlit "Less")
  | .Test => empty_item (mlit "Test")
  | .NotEqual => empty_item (mlit "NotEqual")
  | .NotLower => empty_item (mlit "NotLower")
  | .NotLess => empty_item (mlit "NotLess")
  | .NotTest => empty_item (mlit "NotTest")

/- HOL4:
  asm_fp_to_display op = case op of
    | FPLess n1 n2 n3 => item_with_nums «FPLess» [n1; n2; n3]
    | FPLessEqual n1 n2 n3 => item_with_nums «FPLessEqual» [n1; n2; n3]
    | FPEqual n1 n2 n3 => item_with_nums «FPEqual» [n1; n2; n3]
    | FPAbs n1 n2 => item_with_nums «FPAbs» [n1; n2]
    | FPNeg n1 n2 => item_with_nums «FPNeg» [n1; n2]
    | FPSqrt n1 n2 => item_with_nums «FPSqrt» [n1; n2]
    | FPAdd n1 n2 n3 => item_with_nums «FPAdd» [n1; n2; n3]
    | FPSub n1 n2 n3 => item_with_nums «FPSub» [n1; n2; n3]
    | FPMul n1 n2 n3 => item_with_nums «FPMul» [n1; n2; n3]
    | FPDiv n1 n2 n3 => item_with_nums «FPDiv» [n1; n2; n3]
    | FPFma n1 n2 n3 => item_with_nums «FPFma» [n1; n2; n3]
    | FPMov n1 n2 => item_with_nums «FPMov» [n1; n2]
    | FPMovToReg n1 n2 n3 => item_with_nums «FPMovToReg» [n1; n2; n3]
    | FPMovFromReg n1 n2 n3 => item_with_nums «FPMovFromReg» [n1; n2; n3]
    | FPToInt n1 n2 => item_with_nums «FPToInt» [n1; n2]
    | FPFromInt n1 n2 => item_with_nums «FPFromInt» [n1; n2] -/
def asm_fp_to_display : asm.fp → sExp
  | .FPLess n1 n2 n3 => item_with_nums (mlit "FPLess") [n1, n2, n3]
  | .FPLessEqual n1 n2 n3 => item_with_nums (mlit "FPLessEqual") [n1, n2, n3]
  | .FPEqual n1 n2 n3 => item_with_nums (mlit "FPEqual") [n1, n2, n3]
  | .FPAbs n1 n2 => item_with_nums (mlit "FPAbs") [n1, n2]
  | .FPNeg n1 n2 => item_with_nums (mlit "FPNeg") [n1, n2]
  | .FPSqrt n1 n2 => item_with_nums (mlit "FPSqrt") [n1, n2]
  | .FPAdd n1 n2 n3 => item_with_nums (mlit "FPAdd") [n1, n2, n3]
  | .FPSub n1 n2 n3 => item_with_nums (mlit "FPSub") [n1, n2, n3]
  | .FPMul n1 n2 n3 => item_with_nums (mlit "FPMul") [n1, n2, n3]
  | .FPDiv n1 n2 n3 => item_with_nums (mlit "FPDiv") [n1, n2, n3]
  | .FPFma n1 n2 n3 => item_with_nums (mlit "FPFma") [n1, n2, n3]
  | .FPMov n1 n2 => item_with_nums (mlit "FPMov") [n1, n2]
  | .FPMovToReg n1 n2 n3 => item_with_nums (mlit "FPMovToReg") [n1, n2, n3]
  | .FPMovFromReg n1 n2 n3 => item_with_nums (mlit "FPMovFromReg") [n1, n2, n3]
  | .FPToInt n1 n2 => item_with_nums (mlit "FPToInt") [n1, n2]
  | .FPFromInt n1 n2 => item_with_nums (mlit "FPFromInt") [n1, n2]

/- HOL4:
  asm_inst_to_display inst = case inst of
    | asm$Skip => empty_item «Skip»
    | Const reg w => Item NONE «Const» [num_to_display reg;
                                                 int_to_display w]
    | Arith a => Item NONE «Arith» [asm_arith_to_display a]
    | Mem mop r addr => Item NONE «Mem» [asm_memop_to_display mop;
        num_to_display r; asm_addr_to_display addr]
    | FP fp => Item NONE «FP» [asm_fp_to_display fp] -/
def asm_inst_to_display : asm.inst → sExp
  | .Skip => empty_item (mlit "Skip")
  | .Const reg w => Item none (mlit "Const") [num_to_display reg, int_to_display w]
  | .Arith a => Item none (mlit "Arith") [asm_arith_to_display a]
  | .Mem mop r addr => Item none (mlit "Mem")
      [asm_memop_to_display mop, num_to_display r, asm_addr_to_display addr]
  | .FP fp => Item none (mlit "FP") [asm_fp_to_display fp]

/- HOL4:
  asm_asm_to_display inst = case inst of
    | Inst i => asm_inst_to_display i
    | Jump w => Item NONE «Jump» [int_to_display w]
    | JumpCmp c r to w => Item NONE «JumpCmp»
      [asm_cmp_to_display c; num_to_display r; asm_reg_imm_to_display to;
       int_to_display w]
    | Call w => Item NONE «Call» [int_to_display w]
    | JumpReg r => item_with_num «JumpReg>» r
    | Loc r w => Item NONE «Loc» [num_to_display r; int_to_display w] -/
def asm_asm_to_display : asm.asm → sExp
  | .Inst i => asm_inst_to_display i
  | .Jump w => Item none (mlit "Jump") [int_to_display w]
  | .JumpCmp c r ri w => Item none (mlit "JumpCmp")
      [asm_cmp_to_display c, num_to_display r, asm_reg_imm_to_display ri, int_to_display w]
  | .Call w => Item none (mlit "Call") [int_to_display w]
  | .JumpReg r => item_with_num (mlit "JumpReg>") r
  | .Loc r w => Item none (mlit "Loc") [num_to_display r, int_to_display w]

/- HOL4:
  store_name_to_display st = case st of
    | NextFree => empty_item «NextFree»
    | EndOfHeap => empty_item «EndOfHeap»
    | TriggerGC => empty_item «TriggerGC»
    | HeapLength => empty_item «HeapLength»
    | ProgStart => empty_item «ProgStart»
    | BitmapBase => empty_item «BitmapBase»
    | CurrHeap => empty_item «CurrHeap»
    | OtherHeap => empty_item «OtherHeap»
    | AllocSize => empty_item «AllocSize»
    | Globals => empty_item «Globals»
    | GlobReal => empty_item «GlobReal»
    | Handler => empty_item «Handler»
    | GenStart => empty_item «GenStart»
    | CodeBuffer => empty_item «CodeBuffer»
    | CodeBufferEnd => empty_item «CodeBufferEnd»
    | BitmapBuffer => empty_item «BitmapBuffer»
    | BitmapBufferEnd => empty_item «BitmapBufferEnd»
    | Temp w => item_with_word «Temp» (w2n w) -/
def store_name_to_display : stackLang.store_name → sExp
  | .NextFree => empty_item (mlit "NextFree")
  | .EndOfHeap => empty_item (mlit "EndOfHeap")
  | .TriggerGC => empty_item (mlit "TriggerGC")
  | .HeapLength => empty_item (mlit "HeapLength")
  | .ProgStart => empty_item (mlit "ProgStart")
  | .BitmapBase => empty_item (mlit "BitmapBase")
  | .CurrHeap => empty_item (mlit "CurrHeap")
  | .OtherHeap => empty_item (mlit "OtherHeap")
  | .AllocSize => empty_item (mlit "AllocSize")
  | .Globals => empty_item (mlit "Globals")
  | .GlobReal => empty_item (mlit "GlobReal")
  | .Handler => empty_item (mlit "Handler")
  | .GenStart => empty_item (mlit "GenStart")
  | .CodeBuffer => empty_item (mlit "CodeBuffer")
  | .CodeBufferEnd => empty_item (mlit "CodeBufferEnd")
  | .BitmapBuffer => empty_item (mlit "BitmapBuffer")
  | .BitmapBufferEnd => empty_item (mlit "BitmapBufferEnd")
  | .Temp w => item_with_word (mlit "Temp") (w2n w)

/- HOL4:
  stack_seqs z =
    case z of
    | stackLang$Seq x y => Append (stack_seqs x) (stack_seqs y)
    | _ => List [z] -/
def stack_seqs : stackLang.prog → app_list stackLang.prog
  | .Seq x y => .Append (stack_seqs x) (stack_seqs y)
  | z => .List [z]

mutual
/- HOL4:
  stack_prog_to_display 0 ns prog = empty_item «...» ∧
  stack_prog_to_display (SUC k) ns stackLang$Skip = empty_item «skip» ∧
  stack_prog_to_display (SUC k) ns (Inst i) = asm_inst_to_display i ∧
  stack_prog_to_display (SUC k) ns (Get n sn) = Tuple
    [num_to_display n; String «<-»; store_name_to_display sn] ∧
  stack_prog_to_display (SUC k) ns (Set sn n) = Tuple
    [store_name_to_display sn; String «<-»; num_to_display n] ∧
  stack_prog_to_display (SUC k) ns (OpCurrHeap b n1 n2) = Tuple
    [num_to_display n1; String «:=»; String «CurrHeap»;
     asm_binop_to_display b; num_to_display n2] ∧
  stack_prog_to_display (SUC k) ns (Call rh tgt eh) =
    Item NONE «call»
         [(case rh of
           | NONE => empty_item «tail»
           | SOME (p,lr,l1,l2) =>
               Item NONE «returning»
                    [num_to_display lr;
                     String (attach_name ns (SOME l1));
                     num_to_display l2;
                     stack_prog_to_display k ns p]);
         (case tgt of
          | INL l => Item NONE «direct» [String (attach_name ns (SOME l))]
          | INR r => item_with_num «reg» r);
         (case eh of
          | NONE => empty_item «no_handler»
          | SOME (p,l1,l2) =>
              Item NONE «handler»
                   [String (attach_name ns (SOME l1));
                    num_to_display l2;
                    stack_prog_to_display k ns p])] ∧
   stack_prog_to_display (SUC k) ns (Seq x y) =
        (let xs = append (Append (stack_seqs x) (stack_seqs y)) in
           separate_lines «seq» (stack_prog_to_display_list k ns xs)) ∧
   stack_prog_to_display (SUC k) ns (If c n to x y) = Item NONE «if»
        [Tuple [asm_cmp_to_display c; num_to_display n; asm_reg_imm_to_display to];
         stack_prog_to_display k ns x;
         stack_prog_to_display k ns y] ∧
   stack_prog_to_display (SUC k) ns (Loop x) = Item NONE «loop»
        [stack_prog_to_display k ns x] ∧
   stack_prog_to_display (SUC k) ns (JumpLower n1 n2 n3) =
     item_with_nums «jump_lower» [n1; n2; n3] ∧
   stack_prog_to_display (SUC k) ns (Alloc n) = item_with_num «alloc» n ∧
   stack_prog_to_display (SUC k) ns (StoreConsts n1 n2 _) = item_with_nums «store_consts» [n1; n2] ∧
   stack_prog_to_display (SUC k) ns (Raise n) = item_with_num «raise» n ∧
   stack_prog_to_display (SUC k) ns (Return n) = item_with_num «return» n ∧
   stack_prog_to_display (SUC k) ns (Break n) = item_with_num «break» n ∧
   stack_prog_to_display (SUC k) ns (Continue n) = item_with_num «continue» n ∧
   stack_prog_to_display (SUC k) ns (FFI nm cp cl ap al ra) = Item NONE «ffi»
        (string_imp nm :: MAP num_to_display [cp; cl; ap; al; ra]) ∧
   stack_prog_to_display (SUC k) ns (Tick) = empty_item «tick» ∧
   stack_prog_to_display (SUC k) ns (LocValue n1 n2 n3) =
     Item NONE «loc_value» [num_to_display n1;
                            String (attach_name ns (SOME n2));
                            num_to_display n3] ∧
   stack_prog_to_display (SUC k) ns (Install n1 n2 n3 n4 n5 n6) =
     item_with_nums «install» [n1; n2; n3; n4; n5; n6] ∧
   stack_prog_to_display (SUC k) ns (ShMemOp mop r a) =
     Item NONE «sh_mem» [asm_memop_to_display mop;
                                  num_to_display r; asm_addr_to_display a] ∧
   stack_prog_to_display (SUC k) ns (DataBufferWrite n1 n2) =
     item_with_nums «data_buffer_write» [n1; n2] ∧
   stack_prog_to_display (SUC k) ns (RawCall n) =
     Item NONE «raw_call» [String (attach_name ns (SOME n))] ∧
   stack_prog_to_display (SUC k) ns (StackAlloc n) = item_with_num «stack_alloc» n ∧
   stack_prog_to_display (SUC k) ns (StackFree n) = item_with_num «stack_free» n ∧
   stack_prog_to_display (SUC k) ns (StackStore n m) =
     Tuple [String («stack[» ^ num_to_hex_mlstring n ^ «] := » ^ toString m)] ∧
   stack_prog_to_display (SUC k) ns (StackStoreAny n m) =
     Tuple [String («stack[var » ^ toString n ^ «] := » ^ toString m)] ∧
   stack_prog_to_display (SUC k) ns (StackLoad n m) =
     Tuple [String (concat [toString n;
                            « := stack[»;
                            num_to_hex_mlstring m; «]»])] ∧
   stack_prog_to_display (SUC k) ns (StackLoadAny n m) =
     Tuple [String (concat [toString n;
                            « := stack[var »;
                            toString m; «]»])] ∧
   stack_prog_to_display (SUC k) ns (StackGetSize n) = item_with_num «stack_get_size» n ∧
   stack_prog_to_display (SUC k) ns (StackSetSize n) = item_with_num «stack_set_size» n ∧
   stack_prog_to_display (SUC k) ns (BitmapLoad n m) =
     Tuple [String (concat [toString n;
                            « := bitmap[»;
                            num_to_hex_mlstring m;
                            «]»])] ∧
   stack_prog_to_display (SUC k) ns (Halt n) = item_with_num «halt» n -/
def stack_prog_to_display : Nat → spt mlstring → stackLang.prog → sExp
  | 0, _, _ => empty_item (mlit "...")
  | k + 1, ns, prog =>
    match prog with
    | .Skip => empty_item (mlit "skip")
    | .Inst i => asm_inst_to_display i
    | .Get n sn => Tuple [num_to_display n, .String (mlit "<-"), store_name_to_display sn]
    | .Set sn n => Tuple [store_name_to_display sn, .String (mlit "<-"), num_to_display n]
    | .OpCurrHeap b n1 n2 => Tuple
        [num_to_display n1, .String (mlit ":="), .String (mlit "CurrHeap"),
         asm_binop_to_display b, num_to_display n2]
    | .Call rh tgt eh =>
        let ret := match rh with
          | none => empty_item (mlit "tail")
          | some (p, lr, l1, l2) => Item none (mlit "returning")
              [num_to_display lr, .String (attach_name ns (some l1)),
               num_to_display l2, stack_prog_to_display k ns p]
        let dest := match tgt with
          | .inl l => Item none (mlit "direct") [.String (attach_name ns (some l))]
          | .inr r => item_with_num (mlit "reg") r
        let handler := match eh with
          | none => empty_item (mlit "no_handler")
          | some (p, l1, l2) => Item none (mlit "handler")
              [.String (attach_name ns (some l1)), num_to_display l2, stack_prog_to_display k ns p]
        Item none (mlit "call") [ret, dest, handler]
    | .Seq x y =>
        let xs := misc.append (.Append (stack_seqs x) (stack_seqs y))
        separate_lines (mlit "seq") (stack_prog_to_display_list k ns xs)
    | .If c n ri x y => Item none (mlit "if")
        [Tuple [asm_cmp_to_display c, num_to_display n, asm_reg_imm_to_display ri],
         stack_prog_to_display k ns x, stack_prog_to_display k ns y]
    | .Loop x => Item none (mlit "loop") [stack_prog_to_display k ns x]
    | .JumpLower n1 n2 n3 => item_with_nums (mlit "jump_lower") [n1, n2, n3]
    | .Alloc n => item_with_num (mlit "alloc") n
    | .StoreConsts n1 n2 _ => item_with_nums (mlit "store_consts") [n1, n2]
    | .Raise n => item_with_num (mlit "raise") n
    | .Return n => item_with_num (mlit "return") n
    | .Break n => item_with_num (mlit "break") n
    | .Continue n => item_with_num (mlit "continue") n
    | .FFI nm cp cl ap al ra => Item none (mlit "ffi")
        (string_imp nm :: MAP num_to_display [cp, cl, ap, al, ra])
    | .Tick => empty_item (mlit "tick")
    | .LocValue n1 n2 n3 => Item none (mlit "loc_value")
        [num_to_display n1, .String (attach_name ns (some n2)), num_to_display n3]
    | .Install n1 n2 n3 n4 n5 n6 => item_with_nums (mlit "install") [n1, n2, n3, n4, n5, n6]
    | .ShMemOp mop r a => Item none (mlit "sh_mem")
        [asm_memop_to_display mop, num_to_display r, asm_addr_to_display a]
    | .DataBufferWrite n1 n2 => item_with_nums (mlit "data_buffer_write") [n1, n2]
    | .RawCall n => Item none (mlit "raw_call") [.String (attach_name ns (some n))]
    | .StackAlloc n => item_with_num (mlit "stack_alloc") n
    | .StackFree n => item_with_num (mlit "stack_free") n
    | .StackStore n m => Tuple [.String (concat
        [mlit "stack[", num_to_hex_mlstring n, mlit "] := ", mlint.num_to_str m])]
    | .StackStoreAny n m => Tuple [.String (concat
        [mlit "stack[var ", mlint.num_to_str n, mlit "] := ", mlint.num_to_str m])]
    | .StackLoad n m => Tuple [.String (concat
        [mlint.num_to_str n, mlit " := stack[", num_to_hex_mlstring m, mlit "]"])]
    | .StackLoadAny n m => Tuple [.String (concat
        [mlint.num_to_str n, mlit " := stack[var ", mlint.num_to_str m, mlit "]"])]
    | .StackGetSize n => item_with_num (mlit "stack_get_size") n
    | .StackSetSize n => item_with_num (mlit "stack_set_size") n
    | .BitmapLoad n m => Tuple [.String (concat
        [mlint.num_to_str n, mlit " := bitmap[", num_to_hex_mlstring m, mlit "]"])]
    | .Halt n => item_with_num (mlit "halt") n

/- HOL4:
  (stack_prog_to_display_list k ns [] = []) ∧
  (stack_prog_to_display_list k ns (x::xs) =
    case k of 0 => []
    | SUC k =>
    stack_prog_to_display k ns x :: stack_prog_to_display_list k ns xs) -/
def stack_prog_to_display_list : Nat → spt mlstring → List stackLang.prog → List sExp
  | _, _, [] => []
  | 0, _, _ :: _ => []
  | k + 1, ns, x :: xs => stack_prog_to_display k ns x :: stack_prog_to_display_list k ns xs
end

/- HOL4:
  stack_fun_to_display names (n,body,md) =
    Tuple [String «func»;
           String (attach_name names (SOME n));
           stack_prog_to_display 1000000000 names body] -/
def stack_fun_to_display {α : Type} (names : spt mlstring) : Nat × stackLang.prog × α → sExp
  | (n, body, _) => Tuple [.String (mlit "func"), .String (attach_name names (some n)),
      stack_prog_to_display 1000000000 names body]

/- HOL4:
  lab_asm_to_display ns la = case la of
    | labLang$Jump (Lab s n) =>
        Item NONE «jump»
          [String (attach_name ns (SOME s)); num_to_display n]
    | JumpCmp c r ri (Lab s n) =>
        Item NONE «jump_cmp»
          [Tuple [asm_cmp_to_display c; num_to_display r;
                  asm_reg_imm_to_display ri];
           String (attach_name ns (SOME s)); num_to_display n]
    | Call (Lab s n) =>
        Item NONE «call»
          [String (attach_name ns (SOME s)); num_to_display n]
    | LocValue r (Lab s n) =>
        Item NONE «loc_value»
          [num_to_display r; String (attach_name ns (SOME s)); num_to_display n]
    | CallFFI name => Item NONE «call_FFI» [string_imp name]
    | Install => empty_item «install»
    | Halt => empty_item «halt» -/
def lab_asm_to_display (ns : spt mlstring) : labLang.asm_with_lab → sExp
  | .Jump (.Lab s n) => Item none (mlit "jump")
      [.String (attach_name ns (some s)), num_to_display n]
  | .JumpCmp c r ri (.Lab s n) => Item none (mlit "jump_cmp")
      [Tuple [asm_cmp_to_display c, num_to_display r, asm_reg_imm_to_display ri],
       .String (attach_name ns (some s)), num_to_display n]
  | .Call (.Lab s n) => Item none (mlit "call")
      [.String (attach_name ns (some s)), num_to_display n]
  | .LocValue r (.Lab s n) => Item none (mlit "loc_value")
      [num_to_display r, .String (attach_name ns (some s)), num_to_display n]
  | .CallFFI name => Item none (mlit "call_FFI") [string_imp name]
  | .Install => empty_item (mlit "install")
  | .Halt => empty_item (mlit "halt")

/- HOL4:
  lab_line_to_display ns line = case line of
    | Label s n le =>
        Item NONE «label» [String (attach_name ns (SOME s)); num_to_display n]
    | Asm aoc enc len => (case aoc of
      | Asmi i => Item NONE «asm» [asm_asm_to_display i]
      | ShareMem mop r a => Item NONE «share_mem» [asm_memop_to_display mop;
                                                   num_to_display r;
                                                   asm_addr_to_display a])
    | LabAsm la pos enc len => lab_asm_to_display ns la -/
def lab_line_to_display (ns : spt mlstring) : labLang.line → sExp
  | .Label s n _ => Item none (mlit "label") [.String (attach_name ns (some s)), num_to_display n]
  | .Asm (.Asmi i) _ _ => Item none (mlit "asm") [asm_asm_to_display i]
  | .Asm (.ShareMem mop r a) _ _ => Item none (mlit "share_mem")
      [asm_memop_to_display mop, num_to_display r, asm_addr_to_display a]
  | .LabAsm la _ _ _ => lab_asm_to_display ns la

/- HOL4:
  lab_fun_to_display names (Section n lines _) =
    List (String (attach_name names (SOME n))
           :: MAP (lab_line_to_display names) lines) -/
def lab_fun_to_display (names : spt mlstring) : labLang.sec → sExp
  | .Section n lines _ => .List (.String (attach_name names (some n)) :: lines.map (lab_line_to_display names))

/- HOL4:
  word_seqs z =
    case z of
    | wordLang$Seq x y => Append (word_seqs x) (word_seqs y)
    | _ => List [z] -/
def word_seqs : wordLang.prog → app_list wordLang.prog
  | .Seq x y => .Append (word_seqs x) (word_seqs y)
  | z => .List [z]

mutual
/- HOL4:
  (word_exp_to_display (wordLang$Const v)
    = Item NONE «Const» [int_to_display v]) /\
  (word_exp_to_display (Var n)
    = item_with_num «Var» n) /\
  (word_exp_to_display (Lookup st)
    = Item NONE «Lookup» [store_name_to_display st]) /\
  (word_exp_to_display (Load exp2)
    = Item NONE «MemLoad» [word_exp_to_display exp2]) /\
  (word_exp_to_display (Op bop exs)
    = Item NONE «Op» (asm_binop_to_display bop
        :: word_exp_to_display_list exs)) /\
  (word_exp_to_display (Shift sh exp exp1)
    = Item NONE «Shift» [
      shift_to_display sh;
      word_exp_to_display exp;
      word_exp_to_display exp1
    ]) -/
def word_exp_to_display : wordLang.exp → sExp
  | .Const v => Item none (mlit "Const") [int_to_display v]
  | .Var n => item_with_num (mlit "Var") n
  | .Lookup st => Item none (mlit "Lookup") [store_name_to_display st]
  | .Load e => Item none (mlit "MemLoad") [word_exp_to_display e]
  | .Op bop es => Item none (mlit "Op") (asm_binop_to_display bop :: word_exp_to_display_list es)
  | .Shift sh x y => Item none (mlit "Shift") [shift_to_display sh, word_exp_to_display x, word_exp_to_display y]

/- HOL4:
  (word_exp_to_display_list [] = []) ∧
  (word_exp_to_display_list (x::xs) =
    word_exp_to_display x :: word_exp_to_display_list xs) -/
def word_exp_to_display_list : List wordLang.exp → List sExp
  | [] => []
  | x :: xs => word_exp_to_display x :: word_exp_to_display_list xs
end

/- HOL4:
  ws_to_display [] = [] ∧
  ws_to_display ((b,x)::xs) =
    Tuple [bool_to_display b; int_to_display x] :: ws_to_display xs -/
def ws_to_display : List (Prop × Int) → List sExp
  | [] => []
  | (b, x) :: xs => Tuple [bool_to_display b, int_to_display x] :: ws_to_display xs

/- HOL4:
  num_sets_to_display (l,r) =
    Tuple [num_set_to_display l;
           num_set_to_display r] -/
def num_sets_to_display {α β : Type} : spt α × spt β → sExp
  | (l, r) => Tuple [num_set_to_display l, num_set_to_display r]

mutual
/- HOL4:
  (word_prog_to_display 0 ns x = empty_item «...») /\
  (word_prog_to_display (SUC k) ns Skip = empty_item «skip») /\
  (word_prog_to_display (SUC k) ns (Move n mvs) = Item NONE «move»
    [num_to_display n; displayLang$Tuple (MAP (\(n1, n2). Tuple
        [num_to_display n1;
         String «:=»;
         num_to_display n2]) mvs)]) /\
  (word_prog_to_display (SUC k) ns (Inst i) =
    Item NONE «inst» [asm_inst_to_display i]) /\
  (word_prog_to_display (SUC k) ns (Assign n exp) =
     Tuple [num_to_display n;
            String «:=»;
            word_exp_to_display exp]) /\
  (word_prog_to_display (SUC k) ns (Get n sn) = Tuple
    [num_to_display n; String «<-»; store_name_to_display sn]) /\
  (word_prog_to_display (SUC k) ns (Set sn exp) = Tuple
    [store_name_to_display sn; String «<-»; word_exp_to_display exp]) /\
  (word_prog_to_display (SUC k) ns (Store exp n) = Tuple
    [String «mem»; word_exp_to_display exp;
     String «:=»; num_to_display n]) /\
  (word_prog_to_display (SUC k) ns (ShareInst mop n exp) = Tuple
    [String «share_mem»; asm_memop_to_display mop;
     num_to_display n; word_exp_to_display exp]) /\
  (word_prog_to_display (SUC k) ns (MustTerminate prog) = Item NONE «must_terminate»
    [word_prog_to_display k ns prog]) /\
  (word_prog_to_display (SUC k) ns (Call a b c d) = Item NONE «call»
    [word_prog_to_display_ret k ns a;
     option_to_display (λn. String (attach_name ns (SOME n))) b;
     list_to_display num_to_display c;
     word_prog_to_display_handler k ns d]) /\
  (word_prog_to_display (SUC k) ns (OpCurrHeap b n1 n2) = Tuple
    [num_to_display n1; String «:=»; String «CurrHeap»;
     asm_binop_to_display b; num_to_display n2]) /\
  (word_prog_to_display (SUC k) ns (Seq prog1 prog2) =
    (let xs = append (Append (word_seqs prog1) (word_seqs prog2)) in
       separate_lines «seq» (word_prog_to_display_list k ns xs))) /\
  (word_prog_to_display (SUC k) ns (If cmp n reg p1 p2) =
    Item NONE «if»
      [Tuple [asm_cmp_to_display cmp;
              num_to_display n;
              asm_reg_imm_to_display reg];
       word_prog_to_display k ns p1; word_prog_to_display k ns p2]) /\
  (word_prog_to_display (SUC k) ns (Loop ns1 p ns2) =
    Item NONE «Loop»
      [num_set_to_display ns1;
       word_prog_to_display k ns p;
       num_set_to_display ns2]) /\
  (word_prog_to_display (SUC k) ns (Alloc n ms) = Item NONE «alloc»
    [num_to_display n; num_sets_to_display ms]) /\
  (word_prog_to_display (SUC k) ns (StoreConsts a b c d ws) = Item NONE «store_consts»
    [num_to_display a;
     num_to_display b;
     num_to_display c;
     num_to_display d;
     Tuple (ws_to_display ws)]) /\
  (word_prog_to_display (SUC k) ns (Raise n) = item_with_num «raise» n) /\
  (word_prog_to_display (SUC k) ns (Break n) = item_with_num «break» n) ∧
  (word_prog_to_display (SUC k) ns (Continue n) = item_with_num «continue» n) ∧
  (word_prog_to_display (SUC k) ns (Return n vs) =
     Item NONE «return»
       [num_to_display n;
        Tuple (MAP num_to_display vs)]) ∧
  (word_prog_to_display (SUC k) ns Tick = empty_item «tick») /\
  (word_prog_to_display (SUC k) ns (LocValue n1 n2) =
    Item NONE «loc_value» [String (attach_name ns (SOME n1)); num_to_display n2]) /\
  (word_prog_to_display (SUC k) ns (Install n1 n2 n3 n4 n5 ms) =
    Item NONE «install» (MAP num_to_display [n1; n2; n3; n4; n5]
        ++ [num_sets_to_display ms])) /\
  (word_prog_to_display (SUC k) ns (DataBufferWrite n1 n2) =
    item_with_nums «data_buffer_write» [n1; n2]) /\
  (word_prog_to_display (SUC k) ns (FFI nm n1 n2 n3 n4 ms) =
    Item NONE «ffi» (string_imp nm :: MAP num_to_display [n1; n2; n3; n4]
        ++ [num_sets_to_display ms]))  ∧
  (word_prog_to_display (SUC k) ns (wordLang$PtrEq dst v1 v2 tw fw) = Item NONE «ptr_eq»
    [num_to_display dst; num_to_display v1; num_to_display v2;
     int_to_display tw; int_to_display fw]) -/
def word_prog_to_display : Nat → spt mlstring → wordLang.prog → sExp
  | 0, _, _ => empty_item (mlit "...")
  | k + 1, ns, prog =>
    match prog with
    | .Skip => empty_item (mlit "skip")
    | .Move n mvs => Item none (mlit "move")
        [num_to_display n, Tuple (mvs.map (fun (n1, n2) =>
          Tuple [num_to_display n1, .String (mlit ":="), num_to_display n2]))]
    | .Inst i => Item none (mlit "inst") [asm_inst_to_display i]
    | .Assign n e => Tuple [num_to_display n, .String (mlit ":="), word_exp_to_display e]
    | .Get n sn => Tuple [num_to_display n, .String (mlit "<-"), store_name_to_display sn]
    | .Set sn e => Tuple [store_name_to_display sn, .String (mlit "<-"), word_exp_to_display e]
    | .Store e n => Tuple [.String (mlit "mem"), word_exp_to_display e, .String (mlit ":="), num_to_display n]
    | .ShareInst mop n e => Tuple
        [.String (mlit "share_mem"), asm_memop_to_display mop, num_to_display n, word_exp_to_display e]
    | .MustTerminate p => Item none (mlit "must_terminate") [word_prog_to_display k ns p]
    | .Call a b c d => Item none (mlit "call")
        [word_prog_to_display_ret k ns a,
         option_to_display (fun n => .String (attach_name ns (some n))) b,
         list_to_display num_to_display c, word_prog_to_display_handler k ns d]
    | .OpCurrHeap b n1 n2 => Tuple
        [num_to_display n1, .String (mlit ":="), .String (mlit "CurrHeap"),
         asm_binop_to_display b, num_to_display n2]
    | .Seq x y =>
        let xs := misc.append (.Append (word_seqs x) (word_seqs y))
        separate_lines (mlit "seq") (word_prog_to_display_list k ns xs)
    | .If cmp n reg p1 p2 => Item none (mlit "if")
        [Tuple [asm_cmp_to_display cmp, num_to_display n, asm_reg_imm_to_display reg],
         word_prog_to_display k ns p1, word_prog_to_display k ns p2]
    | .Loop ns1 p ns2 => Item none (mlit "Loop")
        [num_set_to_display ns1, word_prog_to_display k ns p, num_set_to_display ns2]
    | .Alloc n ms => Item none (mlit "alloc") [num_to_display n, num_sets_to_display ms]
    | .StoreConsts a b c d ws => Item none (mlit "store_consts")
        [num_to_display a, num_to_display b, num_to_display c, num_to_display d, Tuple (ws_to_display ws)]
    | .Raise n => item_with_num (mlit "raise") n
    | .Break n => item_with_num (mlit "break") n
    | .Continue n => item_with_num (mlit "continue") n
    | .Return n vs => Item none (mlit "return") [num_to_display n, Tuple (vs.map num_to_display)]
    | .Tick => empty_item (mlit "tick")
    | .LocValue n1 n2 => Item none (mlit "loc_value") [.String (attach_name ns (some n1)), num_to_display n2]
    | .Install n1 n2 n3 n4 n5 ms => Item none (mlit "install")
        (MAP num_to_display [n1, n2, n3, n4, n5] ++ [num_sets_to_display ms])
    | .DataBufferWrite n1 n2 => item_with_nums (mlit "data_buffer_write") [n1, n2]
    | .FFI nm n1 n2 n3 n4 ms => Item none (mlit "ffi")
        (string_imp nm :: (MAP num_to_display [n1, n2, n3, n4] ++ [num_sets_to_display ms]))
    | .PtrEq dst v1 v2 tw fw => Item none (mlit "ptr_eq")
        [num_to_display dst, num_to_display v1, num_to_display v2, int_to_display tw, int_to_display fw]

/- HOL4:
  (word_prog_to_display_list k ns [] = []) ∧
  (word_prog_to_display_list k ns (x::xs) =
    case k of 0 => []
    | SUC k =>
    word_prog_to_display k ns x :: word_prog_to_display_list k ns xs) -/
def word_prog_to_display_list : Nat → spt mlstring → List wordLang.prog → List sExp
  | _, _, [] => []
  | 0, _, _ :: _ => []
  | k + 1, ns, x :: xs => word_prog_to_display k ns x :: word_prog_to_display_list k ns xs

/- HOL4:
  (word_prog_to_display_ret k ns NONE = empty_item «tail») /\
  (word_prog_to_display_ret k ns (SOME (vs, ms, prog, n2, n3)) =
    case k of 0 => empty_item «...»
    | SUC k =>
    Item NONE «returning» [Tuple [Tuple (MAP num_to_display vs); num_sets_to_display ms;
        word_prog_to_display k ns prog;
        String (attach_name ns (SOME n2));
        num_to_display n3]]) -/
def word_prog_to_display_ret :
    Nat → spt mlstring → Option (List Nat × wordLang.cutsets × wordLang.prog × Nat × Nat) → sExp
  | _, _, none => empty_item (mlit "tail")
  | 0, _, some _ => empty_item (mlit "...")
  | k + 1, ns, some (vs, ms, p, n2, n3) => Item none (mlit "returning")
      [Tuple [Tuple (vs.map num_to_display), num_sets_to_display ms, word_prog_to_display k ns p,
        .String (attach_name ns (some n2)), num_to_display n3]]

/- HOL4:
  (word_prog_to_display_handler k ns NONE = empty_item «no_handler») /\
  (word_prog_to_display_handler k ns (SOME (n1, prog, n2, n3)) =
    case k of 0 => empty_item «...»
    | SUC k =>
    Item NONE «handler» [Tuple [num_to_display n1;
        word_prog_to_display k ns prog;
        String (attach_name ns (SOME n2));
        num_to_display n3]]) -/
def word_prog_to_display_handler :
    Nat → spt mlstring → Option (Nat × wordLang.prog × Nat × Nat) → sExp
  | _, _, none => empty_item (mlit "no_handler")
  | 0, _, some _ => empty_item (mlit "...")
  | k + 1, ns, some (n1, p, n2, n3) => Item none (mlit "handler")
      [Tuple [num_to_display n1, word_prog_to_display k ns p,
        .String (attach_name ns (some n2)), num_to_display n3]]
end

/- HOL4:
  word_fun_to_display names (n,argc,body,md) =
    Tuple [String «func»;
           String (attach_name names (SOME n));
           Tuple (GENLIST (λn. num_to_display (2 * n)) argc);
           word_prog_to_display 1000000000 names body] -/
def word_fun_to_display {α : Type} (names : spt mlstring) : Nat × Nat × wordLang.prog × α → sExp
  | (k, argc, body, _) => Tuple [.String (mlit "func"), .String (attach_name names (some k)),
      Tuple (GENLIST (fun i => num_to_display (2 * i)) argc), word_prog_to_display 1000000000 names body]

/- HOL4: Datatype:
  tap_config = <| explore_flag : bool |>
End -/
structure tap_config where
  explore_flag : Prop
  deriving Inhabited

/- HOL4: ∀f b. tap_config b with explore_flag updated_by f = tap_config (f b) -/
def tap_config.explore_flag_fupd (f : Prop → Prop) (t : tap_config) : tap_config :=
  { t with explore_flag := f t.explore_flag }

/- HOL4: ∀a0 f. tap_config_CASE (tap_config a0) f = f a0 -/
def tap_config_CASE {α : Type} (t : tap_config) (f : Prop → α) : α := f t.explore_flag

/- HOL4: ∀a0. tap_config_size (tap_config a0) = 1 + bool_size a0 -/
def tap_config_size (t : tap_config) : Nat := 1 + bool_size t.explore_flag

/- HOL4: (∀a. tap_config_ABS (tap_config_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ (tap_config_REP (tap_config_ABS r) ⇔ r) -/
opaque tap_config_bij : HOL.Aux.DatatypeBijection Prop tap_config := {
  abs := tap_config.mk
  rep := tap_config.explore_flag
  abs_rep := fun _ => rfl
  rep_abs := fun _ => rfl
}

/- HOL4: ∀a. tap_config_ABS (tap_config_REP a) = a -/
def tap_config_ABS := tap_config_bij.abs

/- HOL4: ∀r. (λx. T) r ⇔ (tap_config_REP (tap_config_ABS r) ⇔ r) -/
def tap_config_REP := tap_config_bij.rep

/- HOL4: tap_config_CONS = tap_config_ABS -/
abbrev tap_config_CONS := tap_config_ABS

/- HOL4:
  default_tap_config = <| explore_flag := F |> -/
def default_tap_config : tap_config := { explore_flag := False }

/- HOL4:
  map_to_append f [] = Nil ∧
  map_to_append f (x::xs) = Append (List (f x)) (map_to_append f xs) -/
def map_to_append {α β : Type} (f : α → List β) : List α → app_list β
  | [] => .Nil
  | x :: xs => .Append (.List (f x)) (map_to_append f xs)

/- HOL4:
  source_to_strs decs =
    map_to_append (str_tree_to_strs «\n\n» o
                   display_to_str_tree o
                   source_to_display_dec) decs -/
def source_to_strs (decs : List ast.dec) : app_list mlstring :=
  map_to_append (str_tree_to_strs (mlit "\n\n") ∘ display_to_str_tree ∘ source_to_display_dec) decs

/- HOL4:
  flat_to_strs (decs:flatLang$exp list) =
    map_to_append (str_tree_to_strs «\n\n» o
                   display_to_str_tree o
                   flat_to_display) decs -/
def flat_to_strs (decs : List flatLang.exp) : app_list mlstring :=
  map_to_append (str_tree_to_strs (mlit "\n\n") ∘ display_to_str_tree ∘ flat_to_display) decs

/- HOL4:
  clos_to_strs (decs,funs) =
    let names = clos_to_bvl$get_src_names (decs ++ MAP (FST o SND o SND) funs) LN in
      Append (map_to_append (str_tree_to_strs «\n\n» o
                             display_to_str_tree o
                             clos_dec_to_display names) decs)
             (map_to_append (str_tree_to_strs «\n\n» o
                             display_to_str_tree o
                             clos_fun_to_display names) funs) -/
def clos_to_strs {α : Type} :
    List closLang.exp × List (Nat × Nat × closLang.exp × α) → app_list mlstring
  | (decs, funs) =>
      let names := clos_to_bvl.get_src_names (decs ++ funs.map (fun p => p.2.2.1)) LN
      .Append (map_to_append (str_tree_to_strs (mlit "\n\n") ∘ display_to_str_tree ∘ clos_dec_to_display names) decs)
        (map_to_append (str_tree_to_strs (mlit "\n\n") ∘ display_to_str_tree ∘ clos_fun_to_display names) funs)

/- HOL4:
  bvl_to_strs xs =
    let names = fromAList (MAP (λ(n,_,_,md). (n, case md of Metadata name _ => name)) xs) in
    map_to_append (str_tree_to_strs «\n\n» o
                   display_to_str_tree o
                   bvl_fun_to_display names) xs -/
def bvl_to_strs (xs : List (Nat × Nat × bvl.exp × metadata)) : app_list mlstring :=
  let names := sptree.fromAList (xs.map (fun (n, _, _, md) =>
    (n, match md with | .Metadata name _ => name)))
  map_to_append (str_tree_to_strs (mlit "\n\n") ∘ display_to_str_tree ∘ bvl_fun_to_display names) xs

/- HOL4:
  bvi_to_strs xs =
    let names = fromAList (MAP (λ(n,_,_,md). (n, case md of Metadata name _ => name)) xs) in
    map_to_append (str_tree_to_strs «\n\n» o
                   display_to_str_tree o
                   bvi_fun_to_display names) xs -/
def bvi_to_strs (xs : List (Nat × Nat × bvi.exp × metadata)) : app_list mlstring :=
  let names := sptree.fromAList (xs.map (fun (n, _, _, md) =>
    (n, match md with | .Metadata name _ => name)))
  map_to_append (str_tree_to_strs (mlit "\n\n") ∘ display_to_str_tree ∘ bvi_fun_to_display names) xs

/- HOL4:
  data_to_strs xs =
    let names = fromAList (MAP (λ(n,_,_,md). (n, case md of Metadata name _ => name)) xs) in
    map_to_append (str_tree_to_strs «\n\n» o
                   display_to_str_tree o
                   data_fun_to_display names) xs -/
def data_to_strs (xs : List (Nat × Nat × dataLang.prog × metadata)) : app_list mlstring :=
  let names := sptree.fromAList (xs.map (fun (n, _, _, md) =>
    (n, match md with | .Metadata name _ => name)))
  map_to_append (str_tree_to_strs (mlit "\n\n") ∘ display_to_str_tree ∘ data_fun_to_display names) xs

/- HOL4:
  word_to_strs xs =
    let names = fromAList (MAP (λ(n,_,_,md). (n, case md of Metadata name _ => name)) xs) in
    map_to_append (str_tree_to_strs «\n\n» o
                   display_to_str_tree o
                   word_fun_to_display names) xs -/
def word_to_strs (xs : List (Nat × Nat × wordLang.prog × metadata)) : app_list mlstring :=
  let names := sptree.fromAList (xs.map (fun (n, _, _, md) =>
    (n, match md with | .Metadata name _ => name)))
  map_to_append (str_tree_to_strs (mlit "\n\n") ∘ display_to_str_tree ∘ word_fun_to_display names) xs

/- HOL4:
  stack_to_strs xs =
    let names = fromAList (MAP (λ(n,_,md). (n, case md of Metadata name _ => name)) xs) in
    map_to_append (str_tree_to_strs «\n\n» o
                   display_to_str_tree o
                   stack_fun_to_display names) xs -/
def stack_to_strs (xs : List (Nat × stackLang.prog × metadata)) : app_list mlstring :=
  let names := sptree.fromAList (xs.map (fun (n, _, md) =>
    (n, match md with | .Metadata name _ => name)))
  map_to_append (str_tree_to_strs (mlit "\n\n") ∘ display_to_str_tree ∘ stack_fun_to_display names) xs

/- HOL4:
  lab_to_strs xs =
    let names = fromAList (MAP (λsec. (Section_num sec,
      case Section_metadata sec of Metadata name _ => name)) xs) in
    map_to_append (str_tree_to_strs «\n\n» o
                   display_to_str_tree o
                   lab_fun_to_display names) xs -/
def lab_to_strs (xs : List labLang.sec) : app_list mlstring :=
  let names := sptree.fromAList (xs.map (fun sec =>
    (labLang.Section_num sec, match labLang.Section_metadata sec with | .Metadata name _ => name)))
  map_to_append (str_tree_to_strs (mlit "\n\n") ∘ display_to_str_tree ∘ lab_fun_to_display names) xs

end presLang

namespace Aux.M16PartR
open HOL misc

theorem flattenAux {α : Type} (x : app_list α) (ys : List α) :
    append_aux x ys = append x ++ ys := by
  induction x generalizing ys with
  | Nil => rfl
  | List xs => simp [append, append_aux]
  | Append x y hx hy =>
    change append_aux x (append_aux y ys) = append_aux x (append_aux y []) ++ ys
    rw [hx, hx (append_aux y []), hy, List.append_assoc]
    rfl

theorem flatten {α : Type} (x y : app_list α) :
    append (.Append x y) = append x ++ append y :=
  flattenAux x (append y)

theorem sizeAppend {α : Type} (f : α → Nat) (xs ys : List α) :
    list_size f (xs ++ ys) = list_size f xs + list_size f ys := by
  induction xs <;> simp_all [list_size, Nat.add_assoc]

end Aux.M16PartR

namespace presLang
open HOL
open misc (app_list append)

/- HOL4: ∀x. MEM a (append (data_seqs x)) ⇒ prog_size a ≤ prog_size x -/
theorem MEM_append_data_seqs (a : dataLang.prog) (x : dataLang.prog) :
    MEM a (append (data_seqs x)) → dataLang.prog_size a ≤ dataLang.prog_size x := by
  induction x using data_seqs.induct with
  | case1 p q hp hq =>
    simp only [data_seqs, Aux.M16PartR.flatten, MEM, List.mem_append, dataLang.prog_size]
    intro h
    rcases h with h | h
    · exact Nat.le_trans (hp h) (by omega)
    · exact Nat.le_trans (hq h) (by omega)
  | _ => simp [data_seqs, append, misc.append_aux, MEM] <;> rintro rfl <;> exact Nat.le_refl _

/- HOL4: ∀x. list_size prog_size (append (data_seqs x)) = prog_size x + 1 -/
theorem list_size_append_data_seqs (x : dataLang.prog) :
    list_size dataLang.prog_size (append (data_seqs x)) = dataLang.prog_size x + 1 := by
  induction x using data_seqs.induct with
  | case1 p q hp hq =>
    simp only [data_seqs, Aux.M16PartR.flatten, Aux.M16PartR.sizeAppend, hp, hq, dataLang.prog_size]
    omega
  | _ => simp [data_seqs, append, misc.append_aux, list_size, Nat.add_comm]

/- HOL4: ∀x. MEM a (append (stack_seqs x)) ⇒ prog_size a ≤ prog_size x -/
theorem MEM_append_stack_seqs (a : stackLang.prog) (x : stackLang.prog) :
    MEM a (append (stack_seqs x)) → stackLang.prog_size a ≤ stackLang.prog_size x := by
  induction x using stack_seqs.induct with
  | case1 p q hp hq =>
    simp only [stack_seqs, Aux.M16PartR.flatten, MEM, List.mem_append, stackLang.prog_size]
    intro h
    rcases h with h | h
    · exact Nat.le_trans (hp h) (by omega)
    · exact Nat.le_trans (hq h) (by omega)
  | _ => simp [stack_seqs, append, misc.append_aux, MEM] <;> rintro rfl <;> exact Nat.le_refl _

/- HOL4: ∀x. list_size prog_size (append (stack_seqs x)) = prog_size x + 1 -/
theorem list_size_append_stack_seqs (x : stackLang.prog) :
    list_size stackLang.prog_size (append (stack_seqs x)) = stackLang.prog_size x + 1 := by
  induction x using stack_seqs.induct with
  | case1 p q hp hq =>
    simp only [stack_seqs, Aux.M16PartR.flatten, Aux.M16PartR.sizeAppend, hp, hq, stackLang.prog_size]
    omega
  | _ => simp [stack_seqs, append, misc.append_aux, list_size, Nat.add_comm]

/- HOL4: ∀x. MEM a (append (word_seqs x)) ⇒ prog_size a ≤ prog_size x -/
theorem MEM_append_word_seqs (a : wordLang.prog) (x : wordLang.prog) :
    MEM a (append (word_seqs x)) → wordLang.prog_size a ≤ wordLang.prog_size x := by
  induction x using word_seqs.induct with
  | case1 p q hp hq =>
    simp only [word_seqs, Aux.M16PartR.flatten, MEM, List.mem_append, wordLang.prog_size]
    intro h
    rcases h with h | h
    · exact Nat.le_trans (hp h) (by omega)
    · exact Nat.le_trans (hq h) (by omega)
  | _ => simp [word_seqs, append, misc.append_aux, MEM] <;> rintro rfl <;> exact Nat.le_refl _

end presLang

/-! ## More theorems of the script -/

namespace presLang
open Classical
open HOL
open jsonLang (num_to_hex_digit)

/- HOL4: ∀i. i < 16 ⇒ num_to_hex_digit i = STRING (HEX i) "" -/
theorem num_to_hex_digit_eq (i : Nat) : i < 16 → num_to_hex_digit i = [HEX i] := by
  intro hi
  unfold num_to_hex_digit HEX
  by_cases h : i < 10
  · simp [h]
  · simp [h, hi, show 55 + i = 65 + (i - 10) by omega]

/- HOL4: num_to_hex (w2n w) = word_to_hex_string w -/
theorem num_to_hex_eq {α : Type} (w : word α) : num_to_hex (w2n w) = word_to_hex_string w := by
  unfold word_to_hex_string w2s n2s
  generalize w2n w = n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [num_to_hex, n2l, num_to_hex_digit_eq _ (Nat.mod_lt _ (by decide))]
    by_cases h : n < 16
    · simp [h]
    · have lt := Nat.div_lt_self (by omega : 0 < n) (by decide : 1 < 16)
      simp [h, ih _ lt]

end presLang
