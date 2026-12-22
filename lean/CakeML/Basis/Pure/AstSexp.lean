-- Translation of CakeML `basis/pure/ast_sexpScript.sml` (milestone 7).
import CakeML.Semantics.Ast
import CakeML.Basis.Pure.Mlsexp
import CakeML.Basis.Pure.Mlint
import CakeML.Basis.Pure.Mlstring
import CakeML.Basis.Pure.Mllist

noncomputable section
open Classical
namespace ast_sexp
open HOL mlstring «namespace» mlsexp
open mllist (nth)
open mlint (num_to_str fromNatString)


/- HOL4: 0 < LENGTH ls ⇒ MEM (HD ls) ls -/
theorem HD_MEM {α : Type} [Nonempty α] (ls : List α) : 0 < LENGTH ls → MEM (HD ls) ls := by
  cases ls <;> simp [LENGTH, HD, MEM]

/- HOL4: (∀f. from_option f NONE = Atom «NONE») ∧ ∀f x. from_option f (SOME x) = Expr [Atom «SOME»; f x] -/
def from_option {α : Type} (f : α → sexp) : Option α → sexp
  | none => Atom (mlit "NONE")
  | some x => Expr [Atom (mlit "SOME"), f x]
/- HOL4: Definition from_int_pair_def:
  from_int_pair (a, b) =
    Expr [Atom (mlint$toString a); Atom (mlint$toString b)] -/
def from_int_pair : Int × Int → sexp
  | (a, b) => Expr [Atom (mlint.toString a), Atom (mlint.toString b)]
/- HOL4: (∀n. from_id (Short n) = Expr [Atom «Short»; Atom n]) ∧
  ∀m i. from_id (Long m i) = Expr [Atom «Long»; Atom m; from_id i] -/
def from_id : «namespace».id mlstring mlstring → sexp
  | .Short n => Expr [Atom (mlit "Short"), Atom n]
  | .Long m i => Expr [Atom (mlit "Long"), Atom m, from_id i]
/- HOL4: Definition from_lit_def:
  (from_lit (IntLit i)  = Expr [Atom «IntLit» ; Atom (mlint$toString i)]) ∧
  (from_lit (Char c)    = Expr [Atom «Char»   ; Atom (chr_to_str c)]) ∧
  (from_lit (StrLit s)  = Expr [Atom «StrLit» ; Atom s]) ∧
  (from_lit (Word8 w)   = Expr [Atom «Word8»  ; Atom (num_to_str (w2n w))]) ∧
  (from_lit (Word64 w)  = Expr [Atom «Word64» ; Atom (num_to_str (w2n w))]) ∧
  (from_lit (Float64 w) = Expr [Atom «Float64»; Atom (num_to_str (w2n w))]) -/
def from_lit : ast.lit → sexp
  | .IntLit i => Expr [Atom (mlit "IntLit"), Atom (mlint.toString i)]
  | .Char c => Expr [Atom (mlit "Char"), Atom (chr_to_str c)]
  | .StrLit s => Expr [Atom (mlit "StrLit"), Atom s]
  | .Word8 w => Expr [Atom (mlit "Word8"), Atom (num_to_str (w2n w))]
  | .Word64 w => Expr [Atom (mlit "Word64"), Atom (num_to_str (w2n w))]
  | .Float64 w => Expr [Atom (mlit "Float64"), Atom (num_to_str (w2n w))]
/- HOL4: from_shift Lsl = Atom «Lsl» ∧ from_shift Lsr = Atom «Lsr» ∧ from_shift Asr = Atom «Asr» ∧ from_shift Ror = Atom «Ror» -/
def from_shift : ast.shift → sexp
  | .Lsl => Atom (mlit "Lsl")
  | .Lsr => Atom (mlit "Lsr")
  | .Asr => Atom (mlit "Asr")
  | .Ror => Atom (mlit "Ror")
/- HOL4: from_div_round TowardsZero = Atom «TowardsZero» ∧ from_div_round RoundDown = Atom «RoundDown» -/
def from_div_round : ast.div_round → sexp
  | .TowardsZero => Atom (mlit "TowardsZero")
  | .RoundDown => Atom (mlit "RoundDown")
/- HOL4: from_arith Add = Atom «Add» ∧ from_arith Sub = Atom «Sub» ∧ from_arith Mul = Atom «Mul» ∧
  (∀r. from_arith (Div r) = Expr [Atom «Div»; from_div_round r]) ∧
  (∀r. from_arith (Mod r) = Expr [Atom «Mod»; from_div_round r]) ∧ from_arith Neg = Atom «Neg» ∧
  from_arith And = Atom «And» ∧ from_arith Xor = Atom «Xor» ∧ from_arith Or = Atom «Or» ∧ from_arith Not = Atom «Not» ∧
  from_arith Absolute = Atom «Absolute» ∧ from_arith Sqrt = Atom «Sqrt» ∧ from_arith FMA = Atom «FMA» ∧
  ∀s. from_arith (Shift s) = Expr [Atom «Shift»; from_shift s] -/
def from_arith : ast.arith → sexp
  | .Add => Atom (mlit "Add")
  | .Sub => Atom (mlit "Sub")
  | .Mul => Atom (mlit "Mul")
  | .Div r => Expr [Atom (mlit "Div"), from_div_round r]
  | .Mod r => Expr [Atom (mlit "Mod"), from_div_round r]
  | .Neg => Atom (mlit "Neg")
  | .And => Atom (mlit "And")
  | .Xor => Atom (mlit "Xor")
  | .Or => Atom (mlit "Or")
  | .Not => Atom (mlit "Not")
  | .Absolute => Atom (mlit "Absolute")
  | .Sqrt => Atom (mlit "Sqrt")
  | .FMA => Atom (mlit "FMA")
  | .Shift s => Expr [Atom (mlit "Shift"), from_shift s]
/- HOL4: from_word_size W8 = Atom «W8» ∧ from_word_size W64 = Atom «W64» -/
def from_word_size : ast.word_size → sexp
  | .W8 => Atom (mlit "W8")
  | .W64 => Atom (mlit "W64")
/- HOL4: from_thunk_mode Evaluated = Atom «Evaluated» ∧ from_thunk_mode NotEvaluated = Atom «NotEvaluated» -/
def from_thunk_mode : ast.thunk_mode → sexp
  | .Evaluated => Atom (mlit "Evaluated")
  | .NotEvaluated => Atom (mlit "NotEvaluated")
/- HOL4: (∀m. from_thunk_op (AllocThunk m) = Expr [Atom «AllocThunk»; from_thunk_mode m]) ∧
  (∀m. from_thunk_op (UpdateThunk m) = Expr [Atom «UpdateThunk»; from_thunk_mode m]) ∧
  from_thunk_op ForceThunk = Atom «ForceThunk» -/
def from_thunk_op : ast.thunk_op → sexp
  | .AllocThunk m => Expr [Atom (mlit "AllocThunk"), from_thunk_mode m]
  | .UpdateThunk m => Expr [Atom (mlit "UpdateThunk"), from_thunk_mode m]
  | .ForceThunk => Atom (mlit "ForceThunk")
/- HOL4: from_opb Lt = Atom «Lt» ∧ from_opb Gt = Atom «Gt» ∧ from_opb Leq = Atom «Leq» ∧ from_opb Geq = Atom «Geq» -/
def from_opb : ast.opb → sexp
  | .Lt => Atom (mlit "Lt")
  | .Gt => Atom (mlit "Gt")
  | .Leq => Atom (mlit "Leq")
  | .Geq => Atom (mlit "Geq")
/- HOL4: from_test Equal = Atom «Equal» ∧ (∀c. from_test (Compare c) = Expr [Atom «Compare»; from_opb c]) ∧
  ∀c. from_test (AltCompare c) = Expr [Atom «AltCompare»; from_opb c] -/
def from_test : ast.test → sexp
  | .Equal => Atom (mlit "Equal")
  | .Compare c => Expr [Atom (mlit "Compare"), from_opb c]
  | .AltCompare c => Expr [Atom (mlit "AltCompare"), from_opb c]
/- HOL4: from_prim_type BoolT = Atom «BoolT» ∧ from_prim_type IntT = Atom «IntT» ∧ from_prim_type CharT = Atom «CharT» ∧
  from_prim_type StrT = Atom «StrT» ∧ (∀w. from_prim_type (WordT w) = Expr [Atom «WordT»; from_word_size w]) ∧
  from_prim_type Float64T = Atom «Float64T» -/
def from_prim_type : ast.prim_type → sexp
  | .BoolT => Atom (mlit "BoolT")
  | .IntT => Atom (mlit "IntT")
  | .CharT => Atom (mlit "CharT")
  | .StrT => Atom (mlit "StrT")
  | .WordT w => Expr [Atom (mlit "WordT"), from_word_size w]
  | .Float64T => Atom (mlit "Float64T")
/- HOL4: (∀a t. from_op (Arith a t) = Expr [Atom «Arith»; from_arith a; from_prim_type t]) ∧
  (∀a. from_op (UnsafeIndexArith a) = Expr [Atom «UnsafeIndexArith»; from_arith a]) ∧
  (∀t. from_op (UnsafeIndexTest t) = Expr [Atom «UnsafeIndexTest»; from_test t]) ∧
  (∀t1 t2. from_op (FromTo t1 t2) = Expr [Atom «FromTo»; from_prim_type t1; from_prim_type t2]) ∧
  from_op Equality = Atom «Equality» ∧ from_op PolyCompare = Atom «PolyCompare» ∧ from_op PtrEq = Atom «PtrEq» ∧
  (∀x t. from_op (Test x t) = Expr [Atom «Test»; from_test x; from_prim_type t]) ∧ from_op Opapp = Atom «Opapp» ∧
  from_op Opassign = Atom «Opassign» ∧ from_op Opref = Atom «Opref» ∧ from_op Opderef = Atom «Opderef» ∧
  from_op Aw8alloc = Atom «Aw8alloc» ∧ from_op Aw8sub = Atom «Aw8sub» ∧ from_op Aw8length = Atom «Aw8length» ∧
  from_op Aw8ScanEq = Atom «Aw8ScanEq» ∧ from_op Aw8ScanNeq = Atom «Aw8ScanNeq» ∧ from_op Aw8update = Atom «Aw8update» ∧
  from_op Aw8subBit = Atom «Aw8subBit» ∧ from_op Aw8updateBit = Atom «Aw8updateBit» ∧
  from_op CopyStrStr = Atom «CopyStrStr» ∧ from_op CopyStrAw8 = Atom «CopyStrAw8» ∧
  from_op CopyAw8Str = Atom «CopyAw8Str» ∧ from_op CopyVecVec = Atom «CopyVecVec» ∧
  from_op CopyVecArr = Atom «CopyVecArr» ∧ from_op CopyArrVec = Atom «CopyArrVec» ∧
  from_op CopyArrArr = Atom «CopyArrArr» ∧ from_op CopyAw8Aw8 = Atom «CopyAw8Aw8» ∧
  from_op XorAw8Str_unsafe = Atom «XorAw8Str_unsafe» ∧ from_op Implode = Atom «Implode» ∧
  from_op Explode = Atom «Explode» ∧ from_op Strsub = Atom «Strsub» ∧ from_op Strlen = Atom «Strlen» ∧
  from_op StrScanEq = Atom «StrScanEq» ∧ from_op StrScanNeq = Atom «StrScanNeq» ∧ from_op Strcat = Atom «Strcat» ∧
  from_op VfromList = Atom «VfromList» ∧ from_op Vsub = Atom «Vsub» ∧ from_op Vlength = Atom «Vlength» ∧
  from_op Aalloc = Atom «Aalloc» ∧ from_op AallocEmpty = Atom «AallocEmpty» ∧ from_op AallocFixed = Atom «AallocFixed» ∧
  from_op Asub = Atom «Asub» ∧ from_op Alength = Atom «Alength» ∧ from_op Aupdate = Atom «Aupdate» ∧
  from_op Strsub_unsafe = Atom «Strsub_unsafe» ∧ from_op Vsub_unsafe = Atom «Vsub_unsafe» ∧
  from_op Asub_unsafe = Atom «Asub_unsafe» ∧ from_op Aupdate_unsafe = Atom «Aupdate_unsafe» ∧
  from_op Aw8sub_unsafe = Atom «Aw8sub_unsafe» ∧ from_op Aw8update_unsafe = Atom «Aw8update_unsafe» ∧
  from_op Aw8subBit_unsafe = Atom «Aw8subBit_unsafe» ∧ from_op Aw8updateBit_unsafe = Atom «Aw8updateBit_unsafe» ∧
  (∀t. from_op (ThunkOp t) = Expr [Atom «ThunkOp»; from_thunk_op t]) ∧ from_op ListAppend = Atom «ListAppend» ∧
  from_op ConfigGC = Atom «ConfigGC» ∧ (∀s. from_op (FFI s) = Expr [Atom «FFI»; Atom s]) ∧ from_op Eval = Atom «Eval» ∧
  from_op Env_id = Atom «Env_id» -/
def from_op : ast.op → sexp
  | .Arith a t => Expr [Atom (mlit "Arith"), from_arith a, from_prim_type t]
  | .UnsafeIndexArith a => Expr [Atom (mlit "UnsafeIndexArith"), from_arith a]
  | .UnsafeIndexTest t => Expr [Atom (mlit "UnsafeIndexTest"), from_test t]
  | .FromTo t1 t2 => Expr [Atom (mlit "FromTo"), from_prim_type t1, from_prim_type t2]
  | .Equality => Atom (mlit "Equality")
  | .PolyCompare => Atom (mlit "PolyCompare")
  | .PtrEq => Atom (mlit "PtrEq")
  | .Test x t => Expr [Atom (mlit "Test"), from_test x, from_prim_type t]
  | .Opapp => Atom (mlit "Opapp")
  | .Opassign => Atom (mlit "Opassign")
  | .Opref => Atom (mlit "Opref")
  | .Opderef => Atom (mlit "Opderef")
  | .Aw8alloc => Atom (mlit "Aw8alloc")
  | .Aw8sub => Atom (mlit "Aw8sub")
  | .Aw8length => Atom (mlit "Aw8length")
  | .Aw8ScanEq => Atom (mlit "Aw8ScanEq")
  | .Aw8ScanNeq => Atom (mlit "Aw8ScanNeq")
  | .Aw8update => Atom (mlit "Aw8update")
  | .Aw8subBit => Atom (mlit "Aw8subBit")
  | .Aw8updateBit => Atom (mlit "Aw8updateBit")
  | .CopyStrStr => Atom (mlit "CopyStrStr")
  | .CopyStrAw8 => Atom (mlit "CopyStrAw8")
  | .CopyAw8Str => Atom (mlit "CopyAw8Str")
  | .CopyVecVec => Atom (mlit "CopyVecVec")
  | .CopyVecArr => Atom (mlit "CopyVecArr")
  | .CopyArrVec => Atom (mlit "CopyArrVec")
  | .CopyArrArr => Atom (mlit "CopyArrArr")
  | .CopyAw8Aw8 => Atom (mlit "CopyAw8Aw8")
  | .XorAw8Str_unsafe => Atom (mlit "XorAw8Str_unsafe")
  | .Implode => Atom (mlit "Implode")
  | .Explode => Atom (mlit "Explode")
  | .Strsub => Atom (mlit "Strsub")
  | .Strlen => Atom (mlit "Strlen")
  | .StrScanEq => Atom (mlit "StrScanEq")
  | .StrScanNeq => Atom (mlit "StrScanNeq")
  | .Strcat => Atom (mlit "Strcat")
  | .VfromList => Atom (mlit "VfromList")
  | .Vsub => Atom (mlit "Vsub")
  | .Vlength => Atom (mlit "Vlength")
  | .Aalloc => Atom (mlit "Aalloc")
  | .AallocEmpty => Atom (mlit "AallocEmpty")
  | .AallocFixed => Atom (mlit "AallocFixed")
  | .Asub => Atom (mlit "Asub")
  | .Alength => Atom (mlit "Alength")
  | .Aupdate => Atom (mlit "Aupdate")
  | .Strsub_unsafe => Atom (mlit "Strsub_unsafe")
  | .Vsub_unsafe => Atom (mlit "Vsub_unsafe")
  | .Asub_unsafe => Atom (mlit "Asub_unsafe")
  | .Aupdate_unsafe => Atom (mlit "Aupdate_unsafe")
  | .Aw8sub_unsafe => Atom (mlit "Aw8sub_unsafe")
  | .Aw8update_unsafe => Atom (mlit "Aw8update_unsafe")
  | .Aw8subBit_unsafe => Atom (mlit "Aw8subBit_unsafe")
  | .Aw8updateBit_unsafe => Atom (mlit "Aw8updateBit_unsafe")
  | .ThunkOp t => Expr [Atom (mlit "ThunkOp"), from_thunk_op t]
  | .ListAppend => Atom (mlit "ListAppend")
  | .ConfigGC => Atom (mlit "ConfigGC")
  | .FFI s => Expr [Atom (mlit "FFI"), Atom s]
  | .Eval => Atom (mlit "Eval")
  | .Env_id => Atom (mlit "Env_id")
mutual
/- HOL4: (∀n. from_ast_t (Atvar n) = Expr [Atom «Atvar»; Atom n]) ∧
  (∀t2 t1. from_ast_t (Atfun t1 t2) = Expr [Atom «Atfun»; from_ast_t t1; from_ast_t t2]) ∧
  (∀ts. from_ast_t (Attup ts) = Expr [Atom «Attup»; Expr (from_ast_ts ts)]) ∧
  (∀ts i. from_ast_t (Atapp ts i) = Expr [Atom «Atapp»; Expr (from_ast_ts ts); from_id i]) ∧ from_ast_ts [] = [] ∧
  ∀ts t. from_ast_ts (t::ts) = from_ast_t t::from_ast_ts ts -/
def from_ast_t : ast.ast_t → sexp
  | .Atvar n => Expr [Atom (mlit "Atvar"), Atom n]
  | .Atfun t1 t2 => Expr [Atom (mlit "Atfun"), from_ast_t t1, from_ast_t t2]
  | .Attup ts => Expr [Atom (mlit "Attup"), Expr (from_ast_ts ts)]
  | .Atapp ts i => Expr [Atom (mlit "Atapp"), Expr (from_ast_ts ts), from_id i]
/- HOL4: (∀n. from_ast_t (Atvar n) = Expr [Atom «Atvar»; Atom n]) ∧
  (∀t2 t1. from_ast_t (Atfun t1 t2) = Expr [Atom «Atfun»; from_ast_t t1; from_ast_t t2]) ∧
  (∀ts. from_ast_t (Attup ts) = Expr [Atom «Attup»; Expr (from_ast_ts ts)]) ∧
  (∀ts i. from_ast_t (Atapp ts i) = Expr [Atom «Atapp»; Expr (from_ast_ts ts); from_id i]) ∧ from_ast_ts [] = [] ∧
  ∀ts t. from_ast_ts (t::ts) = from_ast_t t::from_ast_ts ts -/
def from_ast_ts : List ast.ast_t → List sexp
  | [] => []
  | t :: ts => (from_ast_t t) :: (from_ast_ts ts)
end
mutual
/- HOL4: from_pat Pany = Atom «Pany» ∧ (∀n. from_pat (Pvar n) = Expr [Atom «Pvar»; Atom n]) ∧
  (∀l. from_pat (Plit l) = Expr [Atom «Plit»; from_lit l]) ∧
  (∀ps io. from_pat (Pcon io ps) = Expr [Atom «Pcon»; from_option from_id io; Expr (from_pats ps)]) ∧
  (∀p. from_pat (Pref p) = Expr [Atom «Pref»; from_pat p]) ∧
  (∀p n. from_pat (Pas p n) = Expr [Atom «Pas»; from_pat p; Atom n]) ∧
  (∀t p. from_pat (Ptannot p t) = Expr [Atom «Ptannot»; from_pat p; from_ast_t t]) ∧ from_pats [] = [] ∧
  ∀ps p. from_pats (p::ps) = from_pat p::from_pats ps -/
def from_pat : ast.pat → sexp
  | .Pany => Atom (mlit "Pany")
  | .Pvar n => Expr [Atom (mlit "Pvar"), Atom n]
  | .Plit l => Expr [Atom (mlit "Plit"), from_lit l]
  | .Pcon io ps => Expr [Atom (mlit "Pcon"), from_option from_id io, Expr (from_pats ps)]
  | .Pref p => Expr [Atom (mlit "Pref"), from_pat p]
  | .Pas p n => Expr [Atom (mlit "Pas"), from_pat p, Atom n]
  | .Ptannot p t => Expr [Atom (mlit "Ptannot"), from_pat p, from_ast_t t]
/- HOL4: from_pat Pany = Atom «Pany» ∧ (∀n. from_pat (Pvar n) = Expr [Atom «Pvar»; Atom n]) ∧
  (∀l. from_pat (Plit l) = Expr [Atom «Plit»; from_lit l]) ∧
  (∀ps io. from_pat (Pcon io ps) = Expr [Atom «Pcon»; from_option from_id io; Expr (from_pats ps)]) ∧
  (∀p. from_pat (Pref p) = Expr [Atom «Pref»; from_pat p]) ∧
  (∀p n. from_pat (Pas p n) = Expr [Atom «Pas»; from_pat p; Atom n]) ∧
  (∀t p. from_pat (Ptannot p t) = Expr [Atom «Ptannot»; from_pat p; from_ast_t t]) ∧ from_pats [] = [] ∧
  ∀ps p. from_pats (p::ps) = from_pat p::from_pats ps -/
def from_pats : List ast.pat → List sexp
  | [] => []
  | p :: ps => (from_pat p) :: (from_pats ps)
end
/- HOL4: from_lop Andalso = Atom «Andalso» ∧ from_lop Orelse = Atom «Orelse» -/
def from_lop : ast.lop → sexp
  | .Andalso => Atom (mlit "Andalso")
  | .Orelse => Atom (mlit "Orelse")
/- HOL4: from_locs NoLocs = Atom «NoLocs» ∧
  ∀p1 p2. from_locs (Locs p1 p2) = Expr [Atom «Locs»; from_int_pair p1; from_int_pair p2] -/
def from_locs : ast.locs → sexp
  | .NoLocs => Atom (mlit "NoLocs")
  | .Locs p1 p2 => Expr [Atom (mlit "Locs"), from_int_pair p1, from_int_pair p2]
mutual
/- HOL4: from_shape AnyA = Atom «AnyA» ∧ (∀ty. from_shape (PrimA ty) = Expr [Atom «PrimA»; from_prim_type ty]) ∧
  (∀i. from_shape (ConsA i) = Expr [Atom «ConsA»; from_id i]) ∧
  (∀sas. from_shape (TupleA sas) = Expr [Atom «TupleA»; Expr (from_shapes sas)]) ∧
  (∀sa. from_shape (ListA sa) = Expr [Atom «ListA»; from_shape sa]) ∧ from_shapes [] = [] ∧
  ∀sas sa. from_shapes (sa::sas) = from_shape sa::from_shapes sas -/
def from_shape : ast.shape_assert → sexp
  | .AnyA => Atom (mlit "AnyA")
  | .PrimA ty => Expr [Atom (mlit "PrimA"), from_prim_type ty]
  | .ConsA i => Expr [Atom (mlit "ConsA"), from_id i]
  | .TupleA sas => Expr [Atom (mlit "TupleA"), Expr (from_shapes sas)]
  | .ListA sa => Expr [Atom (mlit "ListA"), from_shape sa]
/- HOL4: from_shape AnyA = Atom «AnyA» ∧ (∀ty. from_shape (PrimA ty) = Expr [Atom «PrimA»; from_prim_type ty]) ∧
  (∀i. from_shape (ConsA i) = Expr [Atom «ConsA»; from_id i]) ∧
  (∀sas. from_shape (TupleA sas) = Expr [Atom «TupleA»; Expr (from_shapes sas)]) ∧
  (∀sa. from_shape (ListA sa) = Expr [Atom «ListA»; from_shape sa]) ∧ from_shapes [] = [] ∧
  ∀sas sa. from_shapes (sa::sas) = from_shape sa::from_shapes sas -/
def from_shapes : List ast.shape_assert → List sexp
  | [] => []
  | sa :: sas => (from_shape sa) :: (from_shapes sas)
end
mutual
/- HOL4: (∀e. from_exp (Raise e) = Expr [Atom «Raise»; from_exp e]) ∧
  (∀pes e. from_exp (Handle e pes) = Expr [Atom «Handle»; from_exp e; Expr (from_pes pes)]) ∧
  (∀l. from_exp (Lit l) = Expr [Atom «Lit»; from_lit l]) ∧
  (∀io es. from_exp (Con io es) = Expr [Atom «Con»; from_option from_id io; Expr (from_exps es)]) ∧
  (∀i. from_exp (Var i) = Expr [Atom «Ident»; from_id i]) ∧
  (∀x e. from_exp (Fun x e) = Expr [Atom «Fun»; Atom x; from_exp e]) ∧
  (∀oper es. from_exp (App oper es) = Expr [Atom «App»; from_op oper; Expr (from_exps es)]) ∧
  (∀lo e2 e1. from_exp (Log lo e1 e2) = Expr [Atom «Log»; from_lop lo; from_exp e1; from_exp e2]) ∧
  (∀e3 e2 e1. from_exp (If e1 e2 e3) = Expr [Atom «If»; from_exp e1; from_exp e2; from_exp e3]) ∧
  (∀pes e. from_exp (Mat e pes) = Expr [Atom «Mat»; from_exp e; Expr (from_pes pes)]) ∧
  (∀vo e2 e1. from_exp (Let vo e1 e2) = Expr [Atom «Let»; from_option Atom vo; from_exp e1; from_exp e2]) ∧
  (∀funs e. from_exp (Letrec funs e) = Expr [Atom «Letrec»; Expr (from_funs funs); from_exp e]) ∧
  (∀t e. from_exp (Tannot e t) = Expr [Atom «Tannot»; from_exp e; from_ast_t t]) ∧
  (∀l e. from_exp (Lannot e l) = Expr [Atom «Lannot»; from_exp e; from_locs l]) ∧
  (∀ms e. from_exp (Open ms e) = Expr [Atom «Open»; Expr (MAP Atom ms); from_exp e]) ∧
  (∀sa e. from_exp (Assert e sa) = Expr [Atom «Assert»; from_exp e; from_shape sa]) ∧ from_exps [] = [] ∧
  (∀es e. from_exps (e::es) = from_exp e::from_exps es) ∧ from_pes [] = [] ∧
  (∀pes p e. from_pes ((p,e)::pes) = Expr [from_pat p; from_exp e]::from_pes pes) ∧ from_funs [] = [] ∧
  ∀x funs f e. from_funs ((f,x,e)::funs) = Expr [Atom f; Atom x; from_exp e]::from_funs funs -/
def from_exp : ast.exp → sexp
  | .Raise e => Expr [Atom (mlit "Raise"), from_exp e]
  | .Handle e pes => Expr [Atom (mlit "Handle"), from_exp e, Expr (from_pes pes)]
  | .Lit l => Expr [Atom (mlit "Lit"), from_lit l]
  | .Con io es => Expr [Atom (mlit "Con"), from_option from_id io, Expr (from_exps es)]
  | .Ident i => Expr [Atom (mlit "Ident"), from_id i]
  | .Fun x e => Expr [Atom (mlit "Fun"), Atom x, from_exp e]
  | .App oper es => Expr [Atom (mlit "App"), from_op oper, Expr (from_exps es)]
  | .Log lo e1 e2 => Expr [Atom (mlit "Log"), from_lop lo, from_exp e1, from_exp e2]
  | .If e1 e2 e3 => Expr [Atom (mlit "If"), from_exp e1, from_exp e2, from_exp e3]
  | .Mat e pes => Expr [Atom (mlit "Mat"), from_exp e, Expr (from_pes pes)]
  | .Let vo e1 e2 => Expr [Atom (mlit "Let"), from_option Atom vo, from_exp e1, from_exp e2]
  | .Letrec funs e => Expr [Atom (mlit "Letrec"), Expr (from_funs funs), from_exp e]
  | .Tannot e t => Expr [Atom (mlit "Tannot"), from_exp e, from_ast_t t]
  | .Lannot e l => Expr [Atom (mlit "Lannot"), from_exp e, from_locs l]
  | .Open ms e => Expr [Atom (mlit "Open"), Expr (MAP Atom ms), from_exp e]
  | .Assert e sa => Expr [Atom (mlit "Assert"), from_exp e, from_shape sa]
/- HOL4: (∀e. from_exp (Raise e) = Expr [Atom «Raise»; from_exp e]) ∧
  (∀pes e. from_exp (Handle e pes) = Expr [Atom «Handle»; from_exp e; Expr (from_pes pes)]) ∧
  (∀l. from_exp (Lit l) = Expr [Atom «Lit»; from_lit l]) ∧
  (∀io es. from_exp (Con io es) = Expr [Atom «Con»; from_option from_id io; Expr (from_exps es)]) ∧
  (∀i. from_exp (Var i) = Expr [Atom «Ident»; from_id i]) ∧
  (∀x e. from_exp (Fun x e) = Expr [Atom «Fun»; Atom x; from_exp e]) ∧
  (∀oper es. from_exp (App oper es) = Expr [Atom «App»; from_op oper; Expr (from_exps es)]) ∧
  (∀lo e2 e1. from_exp (Log lo e1 e2) = Expr [Atom «Log»; from_lop lo; from_exp e1; from_exp e2]) ∧
  (∀e3 e2 e1. from_exp (If e1 e2 e3) = Expr [Atom «If»; from_exp e1; from_exp e2; from_exp e3]) ∧
  (∀pes e. from_exp (Mat e pes) = Expr [Atom «Mat»; from_exp e; Expr (from_pes pes)]) ∧
  (∀vo e2 e1. from_exp (Let vo e1 e2) = Expr [Atom «Let»; from_option Atom vo; from_exp e1; from_exp e2]) ∧
  (∀funs e. from_exp (Letrec funs e) = Expr [Atom «Letrec»; Expr (from_funs funs); from_exp e]) ∧
  (∀t e. from_exp (Tannot e t) = Expr [Atom «Tannot»; from_exp e; from_ast_t t]) ∧
  (∀l e. from_exp (Lannot e l) = Expr [Atom «Lannot»; from_exp e; from_locs l]) ∧
  (∀ms e. from_exp (Open ms e) = Expr [Atom «Open»; Expr (MAP Atom ms); from_exp e]) ∧
  (∀sa e. from_exp (Assert e sa) = Expr [Atom «Assert»; from_exp e; from_shape sa]) ∧ from_exps [] = [] ∧
  (∀es e. from_exps (e::es) = from_exp e::from_exps es) ∧ from_pes [] = [] ∧
  (∀pes p e. from_pes ((p,e)::pes) = Expr [from_pat p; from_exp e]::from_pes pes) ∧ from_funs [] = [] ∧
  ∀x funs f e. from_funs ((f,x,e)::funs) = Expr [Atom f; Atom x; from_exp e]::from_funs funs -/
def from_exps : List ast.exp → List sexp
  | [] => []
  | e :: es => (from_exp e) :: (from_exps es)
/- HOL4: (∀e. from_exp (Raise e) = Expr [Atom «Raise»; from_exp e]) ∧
  (∀pes e. from_exp (Handle e pes) = Expr [Atom «Handle»; from_exp e; Expr (from_pes pes)]) ∧
  (∀l. from_exp (Lit l) = Expr [Atom «Lit»; from_lit l]) ∧
  (∀io es. from_exp (Con io es) = Expr [Atom «Con»; from_option from_id io; Expr (from_exps es)]) ∧
  (∀i. from_exp (Var i) = Expr [Atom «Ident»; from_id i]) ∧
  (∀x e. from_exp (Fun x e) = Expr [Atom «Fun»; Atom x; from_exp e]) ∧
  (∀oper es. from_exp (App oper es) = Expr [Atom «App»; from_op oper; Expr (from_exps es)]) ∧
  (∀lo e2 e1. from_exp (Log lo e1 e2) = Expr [Atom «Log»; from_lop lo; from_exp e1; from_exp e2]) ∧
  (∀e3 e2 e1. from_exp (If e1 e2 e3) = Expr [Atom «If»; from_exp e1; from_exp e2; from_exp e3]) ∧
  (∀pes e. from_exp (Mat e pes) = Expr [Atom «Mat»; from_exp e; Expr (from_pes pes)]) ∧
  (∀vo e2 e1. from_exp (Let vo e1 e2) = Expr [Atom «Let»; from_option Atom vo; from_exp e1; from_exp e2]) ∧
  (∀funs e. from_exp (Letrec funs e) = Expr [Atom «Letrec»; Expr (from_funs funs); from_exp e]) ∧
  (∀t e. from_exp (Tannot e t) = Expr [Atom «Tannot»; from_exp e; from_ast_t t]) ∧
  (∀l e. from_exp (Lannot e l) = Expr [Atom «Lannot»; from_exp e; from_locs l]) ∧
  (∀ms e. from_exp (Open ms e) = Expr [Atom «Open»; Expr (MAP Atom ms); from_exp e]) ∧
  (∀sa e. from_exp (Assert e sa) = Expr [Atom «Assert»; from_exp e; from_shape sa]) ∧ from_exps [] = [] ∧
  (∀es e. from_exps (e::es) = from_exp e::from_exps es) ∧ from_pes [] = [] ∧
  (∀pes p e. from_pes ((p,e)::pes) = Expr [from_pat p; from_exp e]::from_pes pes) ∧ from_funs [] = [] ∧
  ∀x funs f e. from_funs ((f,x,e)::funs) = Expr [Atom f; Atom x; from_exp e]::from_funs funs -/
def from_pes : List (ast.pat × ast.exp) → List sexp
  | [] => []
  | (p, e) :: pes => (Expr [from_pat p, from_exp e]) :: (from_pes pes)
/- HOL4: (∀e. from_exp (Raise e) = Expr [Atom «Raise»; from_exp e]) ∧
  (∀pes e. from_exp (Handle e pes) = Expr [Atom «Handle»; from_exp e; Expr (from_pes pes)]) ∧
  (∀l. from_exp (Lit l) = Expr [Atom «Lit»; from_lit l]) ∧
  (∀io es. from_exp (Con io es) = Expr [Atom «Con»; from_option from_id io; Expr (from_exps es)]) ∧
  (∀i. from_exp (Var i) = Expr [Atom «Ident»; from_id i]) ∧
  (∀x e. from_exp (Fun x e) = Expr [Atom «Fun»; Atom x; from_exp e]) ∧
  (∀oper es. from_exp (App oper es) = Expr [Atom «App»; from_op oper; Expr (from_exps es)]) ∧
  (∀lo e2 e1. from_exp (Log lo e1 e2) = Expr [Atom «Log»; from_lop lo; from_exp e1; from_exp e2]) ∧
  (∀e3 e2 e1. from_exp (If e1 e2 e3) = Expr [Atom «If»; from_exp e1; from_exp e2; from_exp e3]) ∧
  (∀pes e. from_exp (Mat e pes) = Expr [Atom «Mat»; from_exp e; Expr (from_pes pes)]) ∧
  (∀vo e2 e1. from_exp (Let vo e1 e2) = Expr [Atom «Let»; from_option Atom vo; from_exp e1; from_exp e2]) ∧
  (∀funs e. from_exp (Letrec funs e) = Expr [Atom «Letrec»; Expr (from_funs funs); from_exp e]) ∧
  (∀t e. from_exp (Tannot e t) = Expr [Atom «Tannot»; from_exp e; from_ast_t t]) ∧
  (∀l e. from_exp (Lannot e l) = Expr [Atom «Lannot»; from_exp e; from_locs l]) ∧
  (∀ms e. from_exp (Open ms e) = Expr [Atom «Open»; Expr (MAP Atom ms); from_exp e]) ∧
  (∀sa e. from_exp (Assert e sa) = Expr [Atom «Assert»; from_exp e; from_shape sa]) ∧ from_exps [] = [] ∧
  (∀es e. from_exps (e::es) = from_exp e::from_exps es) ∧ from_pes [] = [] ∧
  (∀pes p e. from_pes ((p,e)::pes) = Expr [from_pat p; from_exp e]::from_pes pes) ∧ from_funs [] = [] ∧
  ∀x funs f e. from_funs ((f,x,e)::funs) = Expr [Atom f; Atom x; from_exp e]::from_funs funs -/
def from_funs : List (mlstring × mlstring × ast.exp) → List sexp
  | [] => []
  | (f, x, e) :: funs => (Expr [Atom f, Atom x, from_exp e]) :: (from_funs funs)
end
/- HOL4: ∀cn ts. from_ctor (cn,ts) = Expr [Atom cn; Expr (from_ast_ts ts)] -/
def from_ctor : mlstring × List ast.ast_t → sexp
  | (cn, ts) => Expr [Atom cn, Expr (from_ast_ts ts)]
/- HOL4: ∀tvs tn ctors. from_tdef (tvs,tn,ctors) = Expr [Expr (MAP Atom tvs); Atom tn; Expr (MAP from_ctor ctors)] -/
def from_tdef : List mlstring × mlstring × List (mlstring × List ast.ast_t) → sexp
  | (tvs, tn, ctors) => Expr [Expr (MAP Atom tvs), Atom tn, Expr (MAP from_ctor ctors)]
/- HOL4: ∀tds. from_type_def tds = Expr (MAP from_tdef tds) -/
def from_type_def (tds : ast.type_def) : sexp :=
  Expr (MAP from_tdef tds)
mutual
/- HOL4: (∀p l e. from_dec (Dlet l p e) = Expr [Atom «Dlet»; from_locs l; from_pat p; from_exp e]) ∧
  (∀l funs. from_dec (Dletrec l funs) = Expr [Atom «Dletrec»; from_locs l; Expr (from_funs funs)]) ∧
  (∀tds l. from_dec (Dtype l tds) = Expr [Atom «Dtype»; from_locs l; from_type_def tds]) ∧
  (∀tvs tn t l.
     from_dec (Dtabbrev l tvs tn t) = Expr [Atom «Dtabbrev»; from_locs l; Expr (MAP Atom tvs); Atom tn; from_ast_t t]) ∧
  (∀ts l cn. from_dec (Dexn l cn ts) = Expr [Atom «Dexn»; from_locs l; Atom cn; Expr (from_ast_ts ts)]) ∧
  (∀mn ds. from_dec (Dmod mn ds) = Expr [Atom «Dmod»; Atom mn; Expr (from_decs ds)]) ∧
  (∀lds ds. from_dec (Dlocal lds ds) = Expr [Atom «Dlocal»; Expr (from_decs lds); Expr (from_decs ds)]) ∧
  (∀n. from_dec (Denv n) = Expr [Atom «Denv»; Atom n]) ∧
  (∀ms l. from_dec (Dopen l ms) = Expr [Atom «Dopen»; from_locs l; Expr (MAP Atom ms)]) ∧ from_decs [] = [] ∧
  ∀ds d. from_decs (d::ds) = from_dec d::from_decs ds -/
def from_dec : ast.dec → sexp
  | .Dlet l p e => Expr [Atom (mlit "Dlet"), from_locs l, from_pat p, from_exp e]
  | .Dletrec l funs => Expr [Atom (mlit "Dletrec"), from_locs l, Expr (from_funs funs)]
  | .Dtype l tds => Expr [Atom (mlit "Dtype"), from_locs l, from_type_def tds]
  | .Dtabbrev l tvs tn t => Expr [Atom (mlit "Dtabbrev"), from_locs l, Expr (MAP Atom tvs), Atom tn, from_ast_t t]
  | .Dexn l cn ts => Expr [Atom (mlit "Dexn"), from_locs l, Atom cn, Expr (from_ast_ts ts)]
  | .Dmod mn ds => Expr [Atom (mlit "Dmod"), Atom mn, Expr (from_decs ds)]
  | .Dlocal lds ds => Expr [Atom (mlit "Dlocal"), Expr (from_decs lds), Expr (from_decs ds)]
  | .Denv n => Expr [Atom (mlit "Denv"), Atom n]
  | .Dopen l ms => Expr [Atom (mlit "Dopen"), from_locs l, Expr (MAP Atom ms)]
/- HOL4: (∀p l e. from_dec (Dlet l p e) = Expr [Atom «Dlet»; from_locs l; from_pat p; from_exp e]) ∧
  (∀l funs. from_dec (Dletrec l funs) = Expr [Atom «Dletrec»; from_locs l; Expr (from_funs funs)]) ∧
  (∀tds l. from_dec (Dtype l tds) = Expr [Atom «Dtype»; from_locs l; from_type_def tds]) ∧
  (∀tvs tn t l.
     from_dec (Dtabbrev l tvs tn t) = Expr [Atom «Dtabbrev»; from_locs l; Expr (MAP Atom tvs); Atom tn; from_ast_t t]) ∧
  (∀ts l cn. from_dec (Dexn l cn ts) = Expr [Atom «Dexn»; from_locs l; Atom cn; Expr (from_ast_ts ts)]) ∧
  (∀mn ds. from_dec (Dmod mn ds) = Expr [Atom «Dmod»; Atom mn; Expr (from_decs ds)]) ∧
  (∀lds ds. from_dec (Dlocal lds ds) = Expr [Atom «Dlocal»; Expr (from_decs lds); Expr (from_decs ds)]) ∧
  (∀n. from_dec (Denv n) = Expr [Atom «Denv»; Atom n]) ∧
  (∀ms l. from_dec (Dopen l ms) = Expr [Atom «Dopen»; from_locs l; Expr (MAP Atom ms)]) ∧ from_decs [] = [] ∧
  ∀ds d. from_decs (d::ds) = from_dec d::from_decs ds -/
def from_decs : List ast.dec → List sexp
  | [] => []
  | d :: ds => (from_dec d) :: (from_decs ds)
end
/- HOL4: ∀ds. from_dec_list ds = Expr (from_decs ds) -/
def from_dec_list (ds : List ast.dec) : sexp :=
  Expr (from_decs ds)

/- HOL4: dest_atom (Atom s) = SOME s ∧ dest_atom (Expr v1) = NONE -/
def dest_atom : sexp → Option mlstring
  | .Atom s => some s
  | .Expr v1 => none
/- HOL4: dest_expr (Expr ls) = SOME ls ∧ dest_expr (Atom v) = NONE -/
def dest_expr : sexp → Option (List sexp)
  | .Expr ls => some ls
  | .Atom v => none
/- HOL4: ∀sexp.
    to_int_pair sexp =
    do
      ls <- dest_expr sexp;
      OPTION_IGNORE_BIND (assert (LENGTH ls = 2))
        do sa <- dest_atom (nth ls 0); sb <- dest_atom (nth ls 1); a <- fromString sa; b <- fromString sb; SOME (a,b) od
    od -/
def to_int_pair (sexp : sexp) : Option (Int × Int) :=
  OPTION_BIND (dest_expr sexp) (fun ls => OPTION_IGNORE_BIND (OPTION_GUARD ((LENGTH ls) = 2)) (OPTION_BIND (dest_atom (nth ls 0)) (fun sa => OPTION_BIND (dest_atom (nth ls 1)) (fun sb => OPTION_BIND (mlint.fromString sa) (fun a => OPTION_BIND (mlint.fromString sb) (fun b => some (a, b)))))))
/- HOL4: dest_expr s = SOME ls ⇒ list_size sexp_size ls < sexp_size s -/
theorem dest_expr_sexp_size (s : sexp) (ls : List sexp) :
    dest_expr s = some ls → HOL.list_size sexp_size ls < sexp_size s := by
  intro h
  cases s <;> simp [dest_expr] at h
  subst ls
  rename_i l
  have e : HOL.list_size sexp_size l = mlsexp.Aux.sexp_list_size l := by
    induction l <;> simp_all [HOL.list_size, mlsexp.Aux.sexp_list_size, Nat.add_assoc]
  rw [sexp_size,e]
  omega

/- HOL4: dest_expr s = SOME ls ⇒
  ∀a. MEM a ls ⇒ sexp_size a < sexp_size s -/
theorem dest_expr_sexp_size_MEM (s : sexp) (ls : List sexp) :
    dest_expr s = some ls → ∀ a, MEM a ls → sexp_size a < sexp_size s := by
  intro h a ha
  apply Nat.lt_trans _ (dest_expr_sexp_size s ls h)
  clear h
  induction ls with
  | nil => simp [MEM] at ha
  | cons x l ih =>
    rw [HOL.list_size]
    simp only [MEM, List.mem_cons] at *
    grind

/- HOL4: dest_tagged (Expr (Atom tag::args)) = SOME (tag,args) ∧ dest_tagged (Atom v) = NONE ∧ dest_tagged (Expr []) = NONE ∧
  dest_tagged (Expr (Expr v9::v5)) = NONE -/
def dest_tagged : sexp → Option (mlstring × List sexp)
  | .Expr ((.Atom tag) :: args) => some (tag, args)
  | .Atom v => none
  | .Expr [] => none
  | .Expr ((.Expr v9) :: v5) => none

/- HOL4: dest_tagged s = SOME (tag, args) ⇒
  ∀a. MEM a args ⇒ sexp_size a < sexp_size s -/
theorem dest_tagged_sexp_size (s : sexp) (tag : mlstring) (args : List sexp) :
    dest_tagged s = some (tag, args) → ∀ a, MEM a args → sexp_size a < sexp_size s := by
  intro h a ha
  unfold dest_tagged at h
  split at h <;> simp at h
  obtain ⟨rfl,rfl⟩ := h
  exact dest_expr_sexp_size_MEM _ _ rfl a (List.mem_cons_of_mem _ ha)

namespace Aux
theorem lt_length {l : List sexp} {i n : Nat} (h : LENGTH l = n) (hi : i < n) : i < l.length := by
  have : LENGTH l = l.length := by
    clear h
    induction l with
    | nil => rfl
    | cons x xs ih => simp_all [LENGTH]
  omega
theorem nth_lt : ∀ {l : List sexp} {i : Nat}, i < l.length → sizeOf (nth l i) < sizeOf l
  | [], _, h => by simp at h
  | x :: xs, 0, _ => by simp [nth, EL, HD]; omega
  | x :: xs, i + 1, h => by
    have := nth_lt (l := xs) (i := i) (by simpa using h)
    simp [nth, EL, TL] at this ⊢
    omega
theorem expr_lt {s : sexp} {ls : List sexp} (h : dest_expr s = some ls) : sizeOf ls < sizeOf s := by
  cases s <;> simp [dest_expr] at h
  subst h; simp
theorem tagged_lt {s : sexp} {tag : mlstring} {args : List sexp} (h : dest_tagged s = some (tag, args))
    {i : Nat} (hi : i < args.length) : sizeOf (nth args i) < sizeOf s := by
  have h2 := nth_lt hi
  unfold dest_tagged at h
  split at h <;> simp at h
  obtain ⟨_, rfl⟩ := h
  simp; omega
end Aux

/-- termination of the readers below: every call is on a part of the argument -/
local macro "sexp_decrease" : tactic => `(tactic| (all_goals first
  | exact Aux.tagged_lt ‹dest_tagged _ = some _› (Aux.lt_length (‹_ ∧ LENGTH _ = _›).2 (by decide))
  | exact Nat.lt_trans (Aux.expr_lt ‹dest_expr _ = some _›)
      (Aux.tagged_lt ‹dest_tagged _ = some _› (Aux.lt_length (‹_ ∧ LENGTH _ = _›).2 (by decide)))
  | exact Nat.lt_trans (Nat.lt_trans (Aux.nth_lt (Aux.lt_length ‹LENGTH _ = _› (by decide)))
      (Aux.expr_lt ‹dest_expr _ = some _›)) (by simp <;> omega)
  | (simp <;> omega)))

/- HOL4: to_option v0 (Atom s) = (if s = «NONE» then SOME NONE else NONE) ∧
  to_option f (Expr v3) =
  do
    (tag,args) <- dest_tagged (Expr v3);
    OPTION_IGNORE_BIND (assert (tag = «SOME» ∧ LENGTH args = 1)) do x <- f (nth args 0); SOME (SOME x) od
  od -/
def to_option {α : Type} : (sexp → Option α) → sexp → Option (Option α)
  | v0, .Atom s => if s = (mlit "NONE") then some none else none
  | f, .Expr v3 => OPTION_BIND (dest_tagged (Expr v3)) (fun (tag, args) => OPTION_IGNORE_BIND (OPTION_GUARD ((tag = (mlit "SOME")) ∧ ((LENGTH args) = 1))) (OPTION_BIND (f (nth args 0)) (fun x => some (some x))))
/- HOL4: ∀sexp.
    to_id sexp =
    do
      (tag,args) <- dest_tagged sexp;
      if tag = «Short» ∧ LENGTH args = 1 then do n <- dest_atom (nth args 0); SOME (Short n) od
      else if tag = «Long» ∧ LENGTH args = 2 then
        do m <- dest_atom (nth args 0); i <- to_id (nth args 1); SOME (Long m i) od
      else NONE
    od -/
def to_id : sexp → Option («namespace».id mlstring mlstring)
  | sexp => match _h : dest_tagged sexp with | none => none | some (tag, args) => if _h : (tag = (mlit "Short")) ∧ ((LENGTH args) = 1) then OPTION_BIND (dest_atom (nth args 0)) (fun n => some (Short n)) else if _h : (tag = (mlit "Long")) ∧ ((LENGTH args) = 2) then OPTION_BIND (dest_atom (nth args 0)) (fun m => OPTION_BIND (to_id (nth args 1)) (fun i => some (Long m i))) else none
termination_by s => sizeOf s
decreasing_by sexp_decrease
/- HOL4: Definition to_lit_def:
  to_lit sexp =
  do
    (tag, args) <- dest_tagged sexp;
    assert (LENGTH args = 1);
    s <- dest_atom (nth args 0);
    if tag = «IntLit» then
      do
        i <- mlint$fromString s;
        return (IntLit i)
      od
    else if tag = «Char» then
      do
        assert (strlen s = 1);
        return (Char (strsub s 0))
      od
    else if tag = «StrLit» then
      return (StrLit s)
    else if tag = «Word8» then
      do
        n <- fromNatString s;
        assert (n < dimword (:8));
        return (Word8 (n2w n))
      od
    else if tag = «Word64» then
      do
        n <- fromNatString s;
        assert (n < dimword (:64));
        return (Word64 (n2w n))
      od
    else if tag = «Float64» then
      do
        n <- fromNatString s;
        assert (n < dimword (:64));
        return (Float64 (n2w n))
      od
    else fail
  od -/
def to_lit (sexp : sexp) : Option ast.lit :=
  OPTION_BIND (dest_tagged sexp) fun (tag, args) =>
    OPTION_IGNORE_BIND (OPTION_GUARD (LENGTH args = 1))
      (OPTION_BIND (dest_atom (nth args 0)) fun s =>
        if tag = mlit "IntLit" then OPTION_BIND (mlint.fromString s) fun i => some (ast.IntLit i)
        else if tag = mlit "Char" then
          OPTION_IGNORE_BIND (OPTION_GUARD (strlen s = 1)) (some (ast.Char (strsub s 0)))
        else if tag = mlit "StrLit" then some (ast.StrLit s)
        else if tag = mlit "Word8" then
          OPTION_BIND (fromNatString s) fun n =>
            OPTION_IGNORE_BIND (OPTION_GUARD (n < dimword (Fin 8))) (some (ast.Word8 (n2w n)))
        else if tag = mlit "Word64" then
          OPTION_BIND (fromNatString s) fun n =>
            OPTION_IGNORE_BIND (OPTION_GUARD (n < dimword (Fin 64))) (some (ast.Word64 (n2w n)))
        else if tag = mlit "Float64" then
          OPTION_BIND (fromNatString s) fun n =>
            OPTION_IGNORE_BIND (OPTION_GUARD (n < dimword (Fin 64))) (some (ast.Float64 (n2w n)))
        else none)
/- HOL4: to_shift (Atom s) =
  (if s = «Lsl» then SOME Lsl
   else if s = «Lsr» then SOME Lsr
   else if s = «Asr» then SOME Asr
   else if s = «Ror» then SOME Ror
   else NONE) ∧ to_shift (Expr v1) = NONE -/
def to_shift : sexp → Option ast.shift
  | .Atom s => if s = (mlit "Lsl") then some ast.Lsl else if s = (mlit "Lsr") then some ast.Lsr else if s = (mlit "Asr") then some ast.Asr else if s = (mlit "Ror") then some ast.Ror else none
  | .Expr v1 => none
/- HOL4: to_div_round (Atom s) =
  (if s = «TowardsZero» then SOME TowardsZero else if s = «RoundDown» then SOME RoundDown else NONE) ∧
  to_div_round (Expr v1) = NONE -/
def to_div_round : sexp → Option ast.div_round
  | .Atom s => if s = (mlit "TowardsZero") then some ast.TowardsZero else if s = (mlit "RoundDown") then some ast.RoundDown else none
  | .Expr v1 => none
/- HOL4: to_arith (Atom s) =
  (if s = «Add» then SOME Add
   else if s = «Sub» then SOME Sub
   else if s = «Mul» then SOME Mul
   else if s = «Neg» then SOME Neg
   else if s = «And» then SOME And
   else if s = «Xor» then SOME Xor
   else if s = «Or» then SOME Or
   else if s = «Not» then SOME Not
   else if s = «Absolute» then SOME Absolute
   else if s = «Sqrt» then SOME Sqrt
   else if s = «FMA» then SOME FMA
   else NONE) ∧
  to_arith (Expr v1) =
  do
    (tag,args) <- dest_tagged (Expr v1);
    OPTION_IGNORE_BIND (assert (LENGTH args = 1))
      (if tag = «Shift» then do s <- to_shift (nth args 0); SOME (Shift s) od
       else if tag = «Div» then do r <- to_div_round (nth args 0); SOME (Div r) od
       else if tag = «Mod» then do r <- to_div_round (nth args 0); SOME (Mod r) od
       else NONE)
  od -/
def to_arith : sexp → Option ast.arith
  | .Atom s => if s = (mlit "Add") then some ast.Add else if s = (mlit "Sub") then some ast.Sub else if s = (mlit "Mul") then some ast.Mul else if s = (mlit "Neg") then some ast.Neg else if s = (mlit "And") then some ast.And else if s = (mlit "Xor") then some ast.Xor else if s = (mlit "Or") then some ast.Or else if s = (mlit "Not") then some ast.Not else if s = (mlit "Absolute") then some ast.Absolute else if s = (mlit "Sqrt") then some ast.Sqrt else if s = (mlit "FMA") then some ast.FMA else none
  | .Expr v1 => OPTION_BIND (dest_tagged (Expr v1)) (fun (tag, args) => OPTION_IGNORE_BIND (OPTION_GUARD ((LENGTH args) = 1)) (if tag = (mlit "Shift") then OPTION_BIND (to_shift (nth args 0)) (fun s => some (ast.Shift s)) else if tag = (mlit "Div") then OPTION_BIND (to_div_round (nth args 0)) (fun r => some (ast.Div r)) else if tag = (mlit "Mod") then OPTION_BIND (to_div_round (nth args 0)) (fun r => some (ast.Mod r)) else none))
/- HOL4: to_word_size (Atom s) = (if s = «W8» then SOME W8 else if s = «W64» then SOME W64 else NONE) ∧
  to_word_size (Expr v1) = NONE -/
def to_word_size : sexp → Option ast.word_size
  | .Atom s => if s = (mlit "W8") then some ast.W8 else if s = (mlit "W64") then some ast.W64 else none
  | .Expr v1 => none
/- HOL4: to_thunk_mode (Atom s) =
  (if s = «Evaluated» then SOME Evaluated else if s = «NotEvaluated» then SOME NotEvaluated else NONE) ∧
  to_thunk_mode (Expr v1) = NONE -/
def to_thunk_mode : sexp → Option ast.thunk_mode
  | .Atom s => if s = (mlit "Evaluated") then some ast.Evaluated else if s = (mlit "NotEvaluated") then some ast.NotEvaluated else none
  | .Expr v1 => none
/- HOL4: to_thunk_op (Atom s) = (if s = «ForceThunk» then SOME ForceThunk else NONE) ∧
  to_thunk_op (Expr v1) =
  do
    (tag,args) <- dest_tagged (Expr v1);
    OPTION_IGNORE_BIND (assert (LENGTH args = 1))
      do
        m <- to_thunk_mode (nth args 0);
        if tag = «AllocThunk» then SOME (AllocThunk m) else if tag = «UpdateThunk» then SOME (UpdateThunk m) else NONE
      od
  od -/
def to_thunk_op : sexp → Option ast.thunk_op
  | .Atom s => if s = (mlit "ForceThunk") then some ast.ForceThunk else none
  | .Expr v1 => OPTION_BIND (dest_tagged (Expr v1)) (fun (tag, args) => OPTION_IGNORE_BIND (OPTION_GUARD ((LENGTH args) = 1)) (OPTION_BIND (to_thunk_mode (nth args 0)) (fun m => if tag = (mlit "AllocThunk") then some (ast.AllocThunk m) else if tag = (mlit "UpdateThunk") then some (ast.UpdateThunk m) else none)))
/- HOL4: to_opb (Atom s) =
  (if s = «Lt» then SOME Lt
   else if s = «Gt» then SOME Gt
   else if s = «Leq» then SOME Leq
   else if s = «Geq» then SOME Geq
   else NONE) ∧ to_opb (Expr v1) = NONE -/
def to_opb : sexp → Option ast.opb
  | .Atom s => if s = (mlit "Lt") then some ast.Lt else if s = (mlit "Gt") then some ast.Gt else if s = (mlit "Leq") then some ast.Leq else if s = (mlit "Geq") then some ast.Geq else none
  | .Expr v1 => none
/- HOL4: to_test (Atom s) = (if s = «Equal» then SOME Equal else NONE) ∧
  to_test (Expr v1) =
  do
    (tag,args) <- dest_tagged (Expr v1);
    OPTION_IGNORE_BIND (assert (LENGTH args = 1))
      do
        c <- to_opb (nth args 0);
        if tag = «Compare» then SOME (Compare c) else if tag = «AltCompare» then SOME (AltCompare c) else NONE
      od
  od -/
def to_test : sexp → Option ast.test
  | .Atom s => if s = (mlit "Equal") then some ast.Equal else none
  | .Expr v1 => OPTION_BIND (dest_tagged (Expr v1)) (fun (tag, args) => OPTION_IGNORE_BIND (OPTION_GUARD ((LENGTH args) = 1)) (OPTION_BIND (to_opb (nth args 0)) (fun c => if tag = (mlit "Compare") then some (ast.Compare c) else if tag = (mlit "AltCompare") then some (ast.AltCompare c) else none)))
/- HOL4: to_prim_type (Atom s) =
  (if s = «BoolT» then SOME BoolT
   else if s = «IntT» then SOME IntT
   else if s = «CharT» then SOME CharT
   else if s = «StrT» then SOME StrT
   else if s = «Float64T» then SOME Float64T
   else NONE) ∧
  to_prim_type (Expr v1) =
  do
    (tag,args) <- dest_tagged (Expr v1);
    OPTION_IGNORE_BIND (assert (tag = «WordT» ∧ LENGTH args = 1)) do w <- to_word_size (nth args 0); SOME (WordT w) od
  od -/
def to_prim_type : sexp → Option ast.prim_type
  | .Atom s => if s = (mlit "BoolT") then some ast.BoolT else if s = (mlit "IntT") then some ast.IntT else if s = (mlit "CharT") then some ast.CharT else if s = (mlit "StrT") then some ast.StrT else if s = (mlit "Float64T") then some ast.Float64T else none
  | .Expr v1 => OPTION_BIND (dest_tagged (Expr v1)) (fun (tag, args) => OPTION_IGNORE_BIND (OPTION_GUARD ((tag = (mlit "WordT")) ∧ ((LENGTH args) = 1))) (OPTION_BIND (to_word_size (nth args 0)) (fun w => some (ast.WordT w))))
/- HOL4: to_op (Atom s) =
  (if s = «Equality» then SOME Equality
   else if s = «PolyCompare» then SOME PolyCompare
   else if s = «PtrEq» then SOME PtrEq
   else if s = «Opapp» then SOME Opapp
   else if s = «Opassign» then SOME Opassign
   else if s = «Opref» then SOME Opref
   else if s = «Opderef» then SOME Opderef
   else if s = «Aw8alloc» then SOME Aw8alloc
   else if s = «Aw8sub» then SOME Aw8sub
   else if s = «Aw8length» then SOME Aw8length
   else if s = «Aw8ScanEq» then SOME Aw8ScanEq
   else if s = «Aw8ScanNeq» then SOME Aw8ScanNeq
   else if s = «Aw8update» then SOME Aw8update
   else if s = «Aw8subBit» then SOME Aw8subBit
   else if s = «Aw8updateBit» then SOME Aw8updateBit
   else if s = «CopyStrStr» then SOME CopyStrStr
   else if s = «CopyStrAw8» then SOME CopyStrAw8
   else if s = «CopyAw8Str» then SOME CopyAw8Str
   else if s = «CopyVecVec» then SOME CopyVecVec
   else if s = «CopyVecArr» then SOME CopyVecArr
   else if s = «CopyArrVec» then SOME CopyArrVec
   else if s = «CopyArrArr» then SOME CopyArrArr
   else if s = «CopyAw8Aw8» then SOME CopyAw8Aw8
   else if s = «XorAw8Str_unsafe» then SOME XorAw8Str_unsafe
   else if s = «Implode» then SOME Implode
   else if s = «Explode» then SOME Explode
   else if s = «Strsub» then SOME Strsub
   else if s = «Strlen» then SOME Strlen
   else if s = «StrScanEq» then SOME StrScanEq
   else if s = «StrScanNeq» then SOME StrScanNeq
   else if s = «Strcat» then SOME Strcat
   else if s = «VfromList» then SOME VfromList
   else if s = «Vsub» then SOME Vsub
   else if s = «Vlength» then SOME Vlength
   else if s = «Aalloc» then SOME Aalloc
   else if s = «AallocEmpty» then SOME AallocEmpty
   else if s = «AallocFixed» then SOME AallocFixed
   else if s = «Asub» then SOME Asub
   else if s = «Alength» then SOME Alength
   else if s = «Aupdate» then SOME Aupdate
   else if s = «Strsub_unsafe» then SOME Strsub_unsafe
   else if s = «Vsub_unsafe» then SOME Vsub_unsafe
   else if s = «Asub_unsafe» then SOME Asub_unsafe
   else if s = «Aupdate_unsafe» then SOME Aupdate_unsafe
   else if s = «Aw8sub_unsafe» then SOME Aw8sub_unsafe
   else if s = «Aw8update_unsafe» then SOME Aw8update_unsafe
   else if s = «Aw8subBit_unsafe» then SOME Aw8subBit_unsafe
   else if s = «Aw8updateBit_unsafe» then SOME Aw8updateBit_unsafe
   else if s = «ListAppend» then SOME ListAppend
   else if s = «ConfigGC» then SOME ConfigGC
   else if s = «Eval» then SOME Eval
   else if s = «Env_id» then SOME Env_id
   else NONE) ∧
  to_op (Expr v1) =
  do
    (tag,args) <- dest_tagged (Expr v1);
    if tag = «Arith» ∧ LENGTH args = 2 then
      do a <- to_arith (nth args 0); t <- to_prim_type (nth args 1); SOME (Arith a t) od
    else if tag = «UnsafeIndexArith» ∧ LENGTH args = 1 then do a <- to_arith (nth args 0); SOME (UnsafeIndexArith a) od
    else if tag = «UnsafeIndexTest» ∧ LENGTH args = 1 then do t <- to_test (nth args 0); SOME (UnsafeIndexTest t) od
    else if tag = «FromTo» ∧ LENGTH args = 2 then
      do t1 <- to_prim_type (nth args 0); t2 <- to_prim_type (nth args 1); SOME (FromTo t1 t2) od
    else if tag = «Test» ∧ LENGTH args = 2 then
      do x <- to_test (nth args 0); t <- to_prim_type (nth args 1); SOME (Test x t) od
    else if tag = «ThunkOp» ∧ LENGTH args = 1 then do t <- to_thunk_op (nth args 0); SOME (ThunkOp t) od
    else if tag = «FFI» ∧ LENGTH args = 1 then do s <- dest_atom (nth args 0); SOME (FFI s) od
    else NONE
  od -/
def to_op : sexp → Option ast.op
  | .Atom s => if s = (mlit "Equality") then some ast.Equality else if s = (mlit "PolyCompare") then some ast.PolyCompare else if s = (mlit "PtrEq") then some ast.PtrEq else if s = (mlit "Opapp") then some ast.Opapp else if s = (mlit "Opassign") then some ast.Opassign else if s = (mlit "Opref") then some ast.Opref else if s = (mlit "Opderef") then some ast.Opderef else if s = (mlit "Aw8alloc") then some ast.Aw8alloc else if s = (mlit "Aw8sub") then some ast.Aw8sub else if s = (mlit "Aw8length") then some ast.Aw8length else if s = (mlit "Aw8ScanEq") then some ast.Aw8ScanEq else if s = (mlit "Aw8ScanNeq") then some ast.Aw8ScanNeq else if s = (mlit "Aw8update") then some ast.Aw8update else if s = (mlit "Aw8subBit") then some ast.Aw8subBit else if s = (mlit "Aw8updateBit") then some ast.Aw8updateBit else if s = (mlit "CopyStrStr") then some ast.CopyStrStr else if s = (mlit "CopyStrAw8") then some ast.CopyStrAw8 else if s = (mlit "CopyAw8Str") then some ast.CopyAw8Str else if s = (mlit "CopyVecVec") then some ast.CopyVecVec else if s = (mlit "CopyVecArr") then some ast.CopyVecArr else if s = (mlit "CopyArrVec") then some ast.CopyArrVec else if s = (mlit "CopyArrArr") then some ast.CopyArrArr else if s = (mlit "CopyAw8Aw8") then some ast.CopyAw8Aw8 else if s = (mlit "XorAw8Str_unsafe") then some ast.XorAw8Str_unsafe else if s = (mlit "Implode") then some ast.Implode else if s = (mlit "Explode") then some ast.Explode else if s = (mlit "Strsub") then some ast.Strsub else if s = (mlit "Strlen") then some ast.Strlen else if s = (mlit "StrScanEq") then some ast.StrScanEq else if s = (mlit "StrScanNeq") then some ast.StrScanNeq else if s = (mlit "Strcat") then some ast.Strcat else if s = (mlit "VfromList") then some ast.VfromList else if s = (mlit "Vsub") then some ast.Vsub else if s = (mlit "Vlength") then some ast.Vlength else if s = (mlit "Aalloc") then some ast.Aalloc else if s = (mlit "AallocEmpty") then some ast.AallocEmpty else if s = (mlit "AallocFixed") then some ast.AallocFixed else if s = (mlit "Asub") then some ast.Asub else if s = (mlit "Alength") then some ast.Alength else if s = (mlit "Aupdate") then some ast.Aupdate else if s = (mlit "Strsub_unsafe") then some ast.Strsub_unsafe else if s = (mlit "Vsub_unsafe") then some ast.Vsub_unsafe else if s = (mlit "Asub_unsafe") then some ast.Asub_unsafe else if s = (mlit "Aupdate_unsafe") then some ast.Aupdate_unsafe else if s = (mlit "Aw8sub_unsafe") then some ast.Aw8sub_unsafe else if s = (mlit "Aw8update_unsafe") then some ast.Aw8update_unsafe else if s = (mlit "Aw8subBit_unsafe") then some ast.Aw8subBit_unsafe else if s = (mlit "Aw8updateBit_unsafe") then some ast.Aw8updateBit_unsafe else if s = (mlit "ListAppend") then some ast.ListAppend else if s = (mlit "ConfigGC") then some ast.ConfigGC else if s = (mlit "Eval") then some ast.Eval else if s = (mlit "Env_id") then some ast.Env_id else none
  | .Expr v1 => OPTION_BIND (dest_tagged (Expr v1)) (fun (tag, args) => if (tag = (mlit "Arith")) ∧ ((LENGTH args) = 2) then OPTION_BIND (to_arith (nth args 0)) (fun a => OPTION_BIND (to_prim_type (nth args 1)) (fun t => some (ast.Arith a t))) else if (tag = (mlit "UnsafeIndexArith")) ∧ ((LENGTH args) = 1) then OPTION_BIND (to_arith (nth args 0)) (fun a => some (ast.UnsafeIndexArith a)) else if (tag = (mlit "UnsafeIndexTest")) ∧ ((LENGTH args) = 1) then OPTION_BIND (to_test (nth args 0)) (fun t => some (ast.UnsafeIndexTest t)) else if (tag = (mlit "FromTo")) ∧ ((LENGTH args) = 2) then OPTION_BIND (to_prim_type (nth args 0)) (fun t1 => OPTION_BIND (to_prim_type (nth args 1)) (fun t2 => some (ast.FromTo t1 t2))) else if (tag = (mlit "Test")) ∧ ((LENGTH args) = 2) then OPTION_BIND (to_test (nth args 0)) (fun x => OPTION_BIND (to_prim_type (nth args 1)) (fun t => some (ast.Test x t))) else if (tag = (mlit "ThunkOp")) ∧ ((LENGTH args) = 1) then OPTION_BIND (to_thunk_op (nth args 0)) (fun t => some (ast.ThunkOp t)) else if (tag = (mlit "FFI")) ∧ ((LENGTH args) = 1) then OPTION_BIND (dest_atom (nth args 0)) (fun s => some (ast.FFI s)) else none)
mutual
/- HOL4: (∀sexp.
     to_ast_t sexp =
     do
       (tag,args) <- dest_tagged sexp;
       if tag = «Atvar» ∧ LENGTH args = 1 then do n <- dest_atom (nth args 0); SOME (Atvar n) od
       else if tag = «Atfun» ∧ LENGTH args = 2 then
         do t1 <- to_ast_t (nth args 0); t2 <- to_ast_t (nth args 1); SOME (Atfun t1 t2) od
       else if tag = «Attup» ∧ LENGTH args = 1 then
         do ls <- dest_expr (nth args 0); ts <- to_ast_ts ls; SOME (Attup ts) od
       else if tag = «Atapp» ∧ LENGTH args = 2 then
         do ls <- dest_expr (nth args 0); ts <- to_ast_ts ls; i <- to_id (nth args 1); SOME (Atapp ts i) od
       else NONE
     od) ∧ to_ast_ts [] = SOME [] ∧ ∀ss s. to_ast_ts (s::ss) = do t <- to_ast_t s; ts <- to_ast_ts ss; SOME (t::ts) od -/
def to_ast_t : sexp → Option ast.ast_t
  | sexp => match _h : dest_tagged sexp with | none => none | some (tag, args) => if _h : (tag = (mlit "Atvar")) ∧ ((LENGTH args) = 1) then OPTION_BIND (dest_atom (nth args 0)) (fun n => some (ast.Atvar n)) else if _h : (tag = (mlit "Atfun")) ∧ ((LENGTH args) = 2) then OPTION_BIND (to_ast_t (nth args 0)) (fun t1 => OPTION_BIND (to_ast_t (nth args 1)) (fun t2 => some (ast.Atfun t1 t2))) else if _h : (tag = (mlit "Attup")) ∧ ((LENGTH args) = 1) then match _h : dest_expr (nth args 0) with | none => none | some ls => OPTION_BIND (to_ast_ts ls) (fun ts => some (ast.Attup ts)) else if _h : (tag = (mlit "Atapp")) ∧ ((LENGTH args) = 2) then match _h : dest_expr (nth args 0) with | none => none | some ls => OPTION_BIND (to_ast_ts ls) (fun ts => OPTION_BIND (to_id (nth args 1)) (fun i => some (ast.Atapp ts i))) else none
termination_by s => sizeOf s
decreasing_by sexp_decrease
/- HOL4: (∀sexp.
     to_ast_t sexp =
     do
       (tag,args) <- dest_tagged sexp;
       if tag = «Atvar» ∧ LENGTH args = 1 then do n <- dest_atom (nth args 0); SOME (Atvar n) od
       else if tag = «Atfun» ∧ LENGTH args = 2 then
         do t1 <- to_ast_t (nth args 0); t2 <- to_ast_t (nth args 1); SOME (Atfun t1 t2) od
       else if tag = «Attup» ∧ LENGTH args = 1 then
         do ls <- dest_expr (nth args 0); ts <- to_ast_ts ls; SOME (Attup ts) od
       else if tag = «Atapp» ∧ LENGTH args = 2 then
         do ls <- dest_expr (nth args 0); ts <- to_ast_ts ls; i <- to_id (nth args 1); SOME (Atapp ts i) od
       else NONE
     od) ∧ to_ast_ts [] = SOME [] ∧ ∀ss s. to_ast_ts (s::ss) = do t <- to_ast_t s; ts <- to_ast_ts ss; SOME (t::ts) od -/
def to_ast_ts : List sexp → Option (List ast.ast_t)
  | [] => some []
  | s :: ss => OPTION_BIND (to_ast_t s) (fun t => OPTION_BIND (to_ast_ts ss) (fun ts => some (t :: ts)))
termination_by s => sizeOf s
decreasing_by sexp_decrease
end
mutual
/- HOL4: (∀s. to_pat (Atom s) = if s = «Pany» then SOME Pany else NONE) ∧
  (∀v3.
     to_pat (Expr v3) =
     do
       (tag,args) <- dest_tagged (Expr v3);
       if tag = «Pvar» ∧ LENGTH args = 1 then do n <- dest_atom (nth args 0); SOME (Pvar n) od
       else if tag = «Plit» ∧ LENGTH args = 1 then do l <- to_lit (nth args 0); SOME (Plit l) od
       else if tag = «Pcon» ∧ LENGTH args = 2 then
         do io <- to_option to_id (nth args 0); ls <- dest_expr (nth args 1); ps <- to_pats ls; SOME (Pcon io ps) od
       else if tag = «Pref» ∧ LENGTH args = 1 then do p <- to_pat (nth args 0); SOME (Pref p) od
       else if tag = «Pas» ∧ LENGTH args = 2 then
         do p <- to_pat (nth args 0); n <- dest_atom (nth args 1); SOME (Pas p n) od
       else if tag = «Ptannot» ∧ LENGTH args = 2 then
         do p <- to_pat (nth args 0); t <- to_ast_t (nth args 1); SOME (Ptannot p t) od
       else NONE
     od) ∧ to_pats [] = SOME [] ∧ ∀ss s. to_pats (s::ss) = do p <- to_pat s; ps <- to_pats ss; SOME (p::ps) od -/
def to_pat : sexp → Option ast.pat
  | .Atom s => if _h : s = (mlit "Pany") then some ast.Pany else none
  | .Expr v3 => match _h : dest_tagged (Expr v3) with | none => none | some (tag, args) => if _h : (tag = (mlit "Pvar")) ∧ ((LENGTH args) = 1) then OPTION_BIND (dest_atom (nth args 0)) (fun n => some (ast.Pvar n)) else if _h : (tag = (mlit "Plit")) ∧ ((LENGTH args) = 1) then OPTION_BIND (to_lit (nth args 0)) (fun l => some (ast.Plit l)) else if _h : (tag = (mlit "Pcon")) ∧ ((LENGTH args) = 2) then OPTION_BIND (to_option to_id (nth args 0)) (fun io => match _h : dest_expr (nth args 1) with | none => none | some ls => OPTION_BIND (to_pats ls) (fun ps => some (ast.Pcon io ps))) else if _h : (tag = (mlit "Pref")) ∧ ((LENGTH args) = 1) then OPTION_BIND (to_pat (nth args 0)) (fun p => some (ast.Pref p)) else if _h : (tag = (mlit "Pas")) ∧ ((LENGTH args) = 2) then OPTION_BIND (to_pat (nth args 0)) (fun p => OPTION_BIND (dest_atom (nth args 1)) (fun n => some (ast.Pas p n))) else if _h : (tag = (mlit "Ptannot")) ∧ ((LENGTH args) = 2) then OPTION_BIND (to_pat (nth args 0)) (fun p => OPTION_BIND (to_ast_t (nth args 1)) (fun t => some (ast.Ptannot p t))) else none
termination_by s => sizeOf s
decreasing_by sexp_decrease
/- HOL4: (∀s. to_pat (Atom s) = if s = «Pany» then SOME Pany else NONE) ∧
  (∀v3.
     to_pat (Expr v3) =
     do
       (tag,args) <- dest_tagged (Expr v3);
       if tag = «Pvar» ∧ LENGTH args = 1 then do n <- dest_atom (nth args 0); SOME (Pvar n) od
       else if tag = «Plit» ∧ LENGTH args = 1 then do l <- to_lit (nth args 0); SOME (Plit l) od
       else if tag = «Pcon» ∧ LENGTH args = 2 then
         do io <- to_option to_id (nth args 0); ls <- dest_expr (nth args 1); ps <- to_pats ls; SOME (Pcon io ps) od
       else if tag = «Pref» ∧ LENGTH args = 1 then do p <- to_pat (nth args 0); SOME (Pref p) od
       else if tag = «Pas» ∧ LENGTH args = 2 then
         do p <- to_pat (nth args 0); n <- dest_atom (nth args 1); SOME (Pas p n) od
       else if tag = «Ptannot» ∧ LENGTH args = 2 then
         do p <- to_pat (nth args 0); t <- to_ast_t (nth args 1); SOME (Ptannot p t) od
       else NONE
     od) ∧ to_pats [] = SOME [] ∧ ∀ss s. to_pats (s::ss) = do p <- to_pat s; ps <- to_pats ss; SOME (p::ps) od -/
def to_pats : List sexp → Option (List ast.pat)
  | [] => some []
  | s :: ss => OPTION_BIND (to_pat s) (fun p => OPTION_BIND (to_pats ss) (fun ps => some (p :: ps)))
termination_by s => sizeOf s
decreasing_by sexp_decrease
end
/- HOL4: to_lop (Atom s) = (if s = «Andalso» then SOME Andalso else if s = «Orelse» then SOME Orelse else NONE) ∧
  to_lop (Expr v1) = NONE -/
def to_lop : sexp → Option ast.lop
  | .Atom s => if s = (mlit "Andalso") then some ast.Andalso else if s = (mlit "Orelse") then some ast.Orelse else none
  | .Expr v1 => none
/- HOL4: to_locs (Atom s) = (if s = «NoLocs» then SOME NoLocs else NONE) ∧
  to_locs (Expr v1) =
  do
    (tag,args) <- dest_tagged (Expr v1);
    OPTION_IGNORE_BIND (assert (tag = «Locs» ∧ LENGTH args = 2))
      do p1 <- to_int_pair (nth args 0); p2 <- to_int_pair (nth args 1); SOME (Locs p1 p2) od
  od -/
def to_locs : sexp → Option ast.locs
  | .Atom s => if s = (mlit "NoLocs") then some ast.NoLocs else none
  | .Expr v1 => OPTION_BIND (dest_tagged (Expr v1)) (fun (tag, args) => OPTION_IGNORE_BIND (OPTION_GUARD ((tag = (mlit "Locs")) ∧ ((LENGTH args) = 2))) (OPTION_BIND (to_int_pair (nth args 0)) (fun p1 => OPTION_BIND (to_int_pair (nth args 1)) (fun p2 => some (ast.Locs p1 p2)))))
mutual
/- HOL4: (∀s. to_shape (Atom s) = if s = «AnyA» then SOME AnyA else NONE) ∧
  (∀v3.
     to_shape (Expr v3) =
     do
       (tag,args) <- dest_tagged (Expr v3);
       if tag = «PrimA» ∧ LENGTH args = 1 then do ty <- to_prim_type (nth args 0); SOME (PrimA ty) od
       else if tag = «ConsA» ∧ LENGTH args = 1 then do i <- to_id (nth args 0); SOME (ConsA i) od
       else if tag = «TupleA» ∧ LENGTH args = 1 then
         do ls <- dest_expr (nth args 0); sas <- to_shapes ls; SOME (TupleA sas) od
       else if tag = «ListA» ∧ LENGTH args = 1 then do sa <- to_shape (nth args 0); SOME (ListA sa) od
       else NONE
     od) ∧ to_shapes [] = SOME [] ∧
  ∀ss s. to_shapes (s::ss) = do sa <- to_shape s; sas <- to_shapes ss; SOME (sa::sas) od -/
def to_shape : sexp → Option ast.shape_assert
  | .Atom s => if _h : s = (mlit "AnyA") then some ast.AnyA else none
  | .Expr v3 => match _h : dest_tagged (Expr v3) with | none => none | some (tag, args) => if _h : (tag = (mlit "PrimA")) ∧ ((LENGTH args) = 1) then OPTION_BIND (to_prim_type (nth args 0)) (fun ty => some (ast.PrimA ty)) else if _h : (tag = (mlit "ConsA")) ∧ ((LENGTH args) = 1) then OPTION_BIND (to_id (nth args 0)) (fun i => some (ast.ConsA i)) else if _h : (tag = (mlit "TupleA")) ∧ ((LENGTH args) = 1) then match _h : dest_expr (nth args 0) with | none => none | some ls => OPTION_BIND (to_shapes ls) (fun sas => some (ast.TupleA sas)) else if _h : (tag = (mlit "ListA")) ∧ ((LENGTH args) = 1) then OPTION_BIND (to_shape (nth args 0)) (fun sa => some (ast.ListA sa)) else none
termination_by s => sizeOf s
decreasing_by sexp_decrease
/- HOL4: (∀s. to_shape (Atom s) = if s = «AnyA» then SOME AnyA else NONE) ∧
  (∀v3.
     to_shape (Expr v3) =
     do
       (tag,args) <- dest_tagged (Expr v3);
       if tag = «PrimA» ∧ LENGTH args = 1 then do ty <- to_prim_type (nth args 0); SOME (PrimA ty) od
       else if tag = «ConsA» ∧ LENGTH args = 1 then do i <- to_id (nth args 0); SOME (ConsA i) od
       else if tag = «TupleA» ∧ LENGTH args = 1 then
         do ls <- dest_expr (nth args 0); sas <- to_shapes ls; SOME (TupleA sas) od
       else if tag = «ListA» ∧ LENGTH args = 1 then do sa <- to_shape (nth args 0); SOME (ListA sa) od
       else NONE
     od) ∧ to_shapes [] = SOME [] ∧
  ∀ss s. to_shapes (s::ss) = do sa <- to_shape s; sas <- to_shapes ss; SOME (sa::sas) od -/
def to_shapes : List sexp → Option (List ast.shape_assert)
  | [] => some []
  | s :: ss => OPTION_BIND (to_shape s) (fun sa => OPTION_BIND (to_shapes ss) (fun sas => some (sa :: sas)))
termination_by s => sizeOf s
decreasing_by sexp_decrease
end
mutual
/- HOL4: (∀sexp.
     to_exp sexp =
     do
       (tag,args) <- dest_tagged sexp;
       if tag = «Raise» ∧ LENGTH args = 1 then do e <- to_exp (nth args 0); SOME (Raise e) od
       else if tag = «Handle» ∧ LENGTH args = 2 then
         do e <- to_exp (nth args 0); ls <- dest_expr (nth args 1); pes <- to_pes ls; SOME (Handle e pes) od
       else if tag = «Lit» ∧ LENGTH args = 1 then do l <- to_lit (nth args 0); SOME (Lit l) od
       else if tag = «Con» ∧ LENGTH args = 2 then
         do io <- to_option to_id (nth args 0); ls <- dest_expr (nth args 1); es <- to_exps ls; SOME (Con io es) od
       else if tag = «Ident» ∧ LENGTH args = 1 then do i <- to_id (nth args 0); SOME (Var i) od
       else if tag = «Fun» ∧ LENGTH args = 2 then
         do x <- dest_atom (nth args 0); e <- to_exp (nth args 1); SOME (Fun x e) od
       else if tag = «App» ∧ LENGTH args = 2 then
         do oper <- to_op (nth args 0); ls <- dest_expr (nth args 1); es <- to_exps ls; SOME (App oper es) od
       else if tag = «Log» ∧ LENGTH args = 3 then
         do lo <- to_lop (nth args 0); e1 <- to_exp (nth args 1); e2 <- to_exp (nth args 2); SOME (Log lo e1 e2) od
       else if tag = «If» ∧ LENGTH args = 3 then
         do e1 <- to_exp (nth args 0); e2 <- to_exp (nth args 1); e3 <- to_exp (nth args 2); SOME (If e1 e2 e3) od
       else if tag = «Mat» ∧ LENGTH args = 2 then
         do e <- to_exp (nth args 0); ls <- dest_expr (nth args 1); pes <- to_pes ls; SOME (Mat e pes) od
       else if tag = «Let» ∧ LENGTH args = 3 then
         do
           vo <- to_option dest_atom (nth args 0);
           e1 <- to_exp (nth args 1);
           e2 <- to_exp (nth args 2);
           SOME (Let vo e1 e2)
         od
       else if tag = «Letrec» ∧ LENGTH args = 2 then
         do ls <- dest_expr (nth args 0); funs <- to_funs ls; e <- to_exp (nth args 1); SOME (Letrec funs e) od
       else if tag = «Tannot» ∧ LENGTH args = 2 then
         do e <- to_exp (nth args 0); t <- to_ast_t (nth args 1); SOME (Tannot e t) od
       else if tag = «Lannot» ∧ LENGTH args = 2 then
         do e <- to_exp (nth args 0); l <- to_locs (nth args 1); SOME (Lannot e l) od
       else if tag = «Open» ∧ LENGTH args = 2 then
         do ls <- dest_expr (nth args 0); ms <- OPT_MMAP dest_atom ls; e <- to_exp (nth args 1); SOME (Open ms e) od
       else if tag = «Assert» ∧ LENGTH args = 2 then
         do e <- to_exp (nth args 0); sa <- to_shape (nth args 1); SOME (Assert e sa) od
       else NONE
     od) ∧ to_exps [] = SOME [] ∧ (∀ss s. to_exps (s::ss) = do e <- to_exp s; es <- to_exps ss; SOME (e::es) od) ∧
  to_pes [] = SOME [] ∧
  (∀ss s.
     to_pes (s::ss) =
     do
       ls <- dest_expr s;
       OPTION_IGNORE_BIND (assert (LENGTH ls = 2))
         do p <- to_pat (nth ls 0); e <- to_exp (nth ls 1); pes <- to_pes ss; SOME ((p,e)::pes) od
     od) ∧ to_funs [] = SOME [] ∧
  ∀ss s.
    to_funs (s::ss) =
    do
      ls <- dest_expr s;
      OPTION_IGNORE_BIND (assert (LENGTH ls = 3))
        do
          f <- dest_atom (nth ls 0);
          x <- dest_atom (nth ls 1);
          e <- to_exp (nth ls 2);
          funs <- to_funs ss;
          SOME ((f,x,e)::funs)
        od
    od -/
def to_exp : sexp → Option ast.exp
  | sexp => match _h : dest_tagged sexp with | none => none | some (tag, args) => if _h : (tag = (mlit "Raise")) ∧ ((LENGTH args) = 1) then OPTION_BIND (to_exp (nth args 0)) (fun e => some (ast.Raise e)) else if _h : (tag = (mlit "Handle")) ∧ ((LENGTH args) = 2) then OPTION_BIND (to_exp (nth args 0)) (fun e => match _h : dest_expr (nth args 1) with | none => none | some ls => OPTION_BIND (to_pes ls) (fun pes => some (ast.Handle e pes))) else if _h : (tag = (mlit "Lit")) ∧ ((LENGTH args) = 1) then OPTION_BIND (to_lit (nth args 0)) (fun l => some (ast.Lit l)) else if _h : (tag = (mlit "Con")) ∧ ((LENGTH args) = 2) then OPTION_BIND (to_option to_id (nth args 0)) (fun io => match _h : dest_expr (nth args 1) with | none => none | some ls => OPTION_BIND (to_exps ls) (fun es => some (ast.Con io es))) else if _h : (tag = (mlit "Ident")) ∧ ((LENGTH args) = 1) then OPTION_BIND (to_id (nth args 0)) (fun i => some (ast.Var i)) else if _h : (tag = (mlit "Fun")) ∧ ((LENGTH args) = 2) then OPTION_BIND (dest_atom (nth args 0)) (fun x => OPTION_BIND (to_exp (nth args 1)) (fun e => some (ast.Fun x e))) else if _h : (tag = (mlit "App")) ∧ ((LENGTH args) = 2) then OPTION_BIND (to_op (nth args 0)) (fun oper => match _h : dest_expr (nth args 1) with | none => none | some ls => OPTION_BIND (to_exps ls) (fun es => some (ast.App oper es))) else if _h : (tag = (mlit "Log")) ∧ ((LENGTH args) = 3) then OPTION_BIND (to_lop (nth args 0)) (fun lo => OPTION_BIND (to_exp (nth args 1)) (fun e1 => OPTION_BIND (to_exp (nth args 2)) (fun e2 => some (ast.Log lo e1 e2)))) else if _h : (tag = (mlit "If")) ∧ ((LENGTH args) = 3) then OPTION_BIND (to_exp (nth args 0)) (fun e1 => OPTION_BIND (to_exp (nth args 1)) (fun e2 => OPTION_BIND (to_exp (nth args 2)) (fun e3 => some (ast.If e1 e2 e3)))) else if _h : (tag = (mlit "Mat")) ∧ ((LENGTH args) = 2) then OPTION_BIND (to_exp (nth args 0)) (fun e => match _h : dest_expr (nth args 1) with | none => none | some ls => OPTION_BIND (to_pes ls) (fun pes => some (ast.Mat e pes))) else if _h : (tag = (mlit "Let")) ∧ ((LENGTH args) = 3) then OPTION_BIND (to_option dest_atom (nth args 0)) (fun vo => OPTION_BIND (to_exp (nth args 1)) (fun e1 => OPTION_BIND (to_exp (nth args 2)) (fun e2 => some (ast.Let vo e1 e2)))) else if _h : (tag = (mlit "Letrec")) ∧ ((LENGTH args) = 2) then match _h : dest_expr (nth args 0) with | none => none | some ls => OPTION_BIND (to_funs ls) (fun funs => OPTION_BIND (to_exp (nth args 1)) (fun e => some (ast.Letrec funs e))) else if _h : (tag = (mlit "Tannot")) ∧ ((LENGTH args) = 2) then OPTION_BIND (to_exp (nth args 0)) (fun e => OPTION_BIND (to_ast_t (nth args 1)) (fun t => some (ast.Tannot e t))) else if _h : (tag = (mlit "Lannot")) ∧ ((LENGTH args) = 2) then OPTION_BIND (to_exp (nth args 0)) (fun e => OPTION_BIND (to_locs (nth args 1)) (fun l => some (ast.Lannot e l))) else if _h : (tag = (mlit "Open")) ∧ ((LENGTH args) = 2) then match _h : dest_expr (nth args 0) with | none => none | some ls => OPTION_BIND (OPT_MMAP dest_atom ls) (fun ms => OPTION_BIND (to_exp (nth args 1)) (fun e => some (ast.Open ms e))) else if _h : (tag = (mlit "Assert")) ∧ ((LENGTH args) = 2) then OPTION_BIND (to_exp (nth args 0)) (fun e => OPTION_BIND (to_shape (nth args 1)) (fun sa => some (ast.Assert e sa))) else none
termination_by s => sizeOf s
decreasing_by sexp_decrease
/- HOL4: (∀sexp.
     to_exp sexp =
     do
       (tag,args) <- dest_tagged sexp;
       if tag = «Raise» ∧ LENGTH args = 1 then do e <- to_exp (nth args 0); SOME (Raise e) od
       else if tag = «Handle» ∧ LENGTH args = 2 then
         do e <- to_exp (nth args 0); ls <- dest_expr (nth args 1); pes <- to_pes ls; SOME (Handle e pes) od
       else if tag = «Lit» ∧ LENGTH args = 1 then do l <- to_lit (nth args 0); SOME (Lit l) od
       else if tag = «Con» ∧ LENGTH args = 2 then
         do io <- to_option to_id (nth args 0); ls <- dest_expr (nth args 1); es <- to_exps ls; SOME (Con io es) od
       else if tag = «Ident» ∧ LENGTH args = 1 then do i <- to_id (nth args 0); SOME (Var i) od
       else if tag = «Fun» ∧ LENGTH args = 2 then
         do x <- dest_atom (nth args 0); e <- to_exp (nth args 1); SOME (Fun x e) od
       else if tag = «App» ∧ LENGTH args = 2 then
         do oper <- to_op (nth args 0); ls <- dest_expr (nth args 1); es <- to_exps ls; SOME (App oper es) od
       else if tag = «Log» ∧ LENGTH args = 3 then
         do lo <- to_lop (nth args 0); e1 <- to_exp (nth args 1); e2 <- to_exp (nth args 2); SOME (Log lo e1 e2) od
       else if tag = «If» ∧ LENGTH args = 3 then
         do e1 <- to_exp (nth args 0); e2 <- to_exp (nth args 1); e3 <- to_exp (nth args 2); SOME (If e1 e2 e3) od
       else if tag = «Mat» ∧ LENGTH args = 2 then
         do e <- to_exp (nth args 0); ls <- dest_expr (nth args 1); pes <- to_pes ls; SOME (Mat e pes) od
       else if tag = «Let» ∧ LENGTH args = 3 then
         do
           vo <- to_option dest_atom (nth args 0);
           e1 <- to_exp (nth args 1);
           e2 <- to_exp (nth args 2);
           SOME (Let vo e1 e2)
         od
       else if tag = «Letrec» ∧ LENGTH args = 2 then
         do ls <- dest_expr (nth args 0); funs <- to_funs ls; e <- to_exp (nth args 1); SOME (Letrec funs e) od
       else if tag = «Tannot» ∧ LENGTH args = 2 then
         do e <- to_exp (nth args 0); t <- to_ast_t (nth args 1); SOME (Tannot e t) od
       else if tag = «Lannot» ∧ LENGTH args = 2 then
         do e <- to_exp (nth args 0); l <- to_locs (nth args 1); SOME (Lannot e l) od
       else if tag = «Open» ∧ LENGTH args = 2 then
         do ls <- dest_expr (nth args 0); ms <- OPT_MMAP dest_atom ls; e <- to_exp (nth args 1); SOME (Open ms e) od
       else if tag = «Assert» ∧ LENGTH args = 2 then
         do e <- to_exp (nth args 0); sa <- to_shape (nth args 1); SOME (Assert e sa) od
       else NONE
     od) ∧ to_exps [] = SOME [] ∧ (∀ss s. to_exps (s::ss) = do e <- to_exp s; es <- to_exps ss; SOME (e::es) od) ∧
  to_pes [] = SOME [] ∧
  (∀ss s.
     to_pes (s::ss) =
     do
       ls <- dest_expr s;
       OPTION_IGNORE_BIND (assert (LENGTH ls = 2))
         do p <- to_pat (nth ls 0); e <- to_exp (nth ls 1); pes <- to_pes ss; SOME ((p,e)::pes) od
     od) ∧ to_funs [] = SOME [] ∧
  ∀ss s.
    to_funs (s::ss) =
    do
      ls <- dest_expr s;
      OPTION_IGNORE_BIND (assert (LENGTH ls = 3))
        do
          f <- dest_atom (nth ls 0);
          x <- dest_atom (nth ls 1);
          e <- to_exp (nth ls 2);
          funs <- to_funs ss;
          SOME ((f,x,e)::funs)
        od
    od -/
def to_exps : List sexp → Option (List ast.exp)
  | [] => some []
  | s :: ss => OPTION_BIND (to_exp s) (fun e => OPTION_BIND (to_exps ss) (fun es => some (e :: es)))
termination_by s => sizeOf s
decreasing_by sexp_decrease
/- HOL4: (∀sexp.
     to_exp sexp =
     do
       (tag,args) <- dest_tagged sexp;
       if tag = «Raise» ∧ LENGTH args = 1 then do e <- to_exp (nth args 0); SOME (Raise e) od
       else if tag = «Handle» ∧ LENGTH args = 2 then
         do e <- to_exp (nth args 0); ls <- dest_expr (nth args 1); pes <- to_pes ls; SOME (Handle e pes) od
       else if tag = «Lit» ∧ LENGTH args = 1 then do l <- to_lit (nth args 0); SOME (Lit l) od
       else if tag = «Con» ∧ LENGTH args = 2 then
         do io <- to_option to_id (nth args 0); ls <- dest_expr (nth args 1); es <- to_exps ls; SOME (Con io es) od
       else if tag = «Ident» ∧ LENGTH args = 1 then do i <- to_id (nth args 0); SOME (Var i) od
       else if tag = «Fun» ∧ LENGTH args = 2 then
         do x <- dest_atom (nth args 0); e <- to_exp (nth args 1); SOME (Fun x e) od
       else if tag = «App» ∧ LENGTH args = 2 then
         do oper <- to_op (nth args 0); ls <- dest_expr (nth args 1); es <- to_exps ls; SOME (App oper es) od
       else if tag = «Log» ∧ LENGTH args = 3 then
         do lo <- to_lop (nth args 0); e1 <- to_exp (nth args 1); e2 <- to_exp (nth args 2); SOME (Log lo e1 e2) od
       else if tag = «If» ∧ LENGTH args = 3 then
         do e1 <- to_exp (nth args 0); e2 <- to_exp (nth args 1); e3 <- to_exp (nth args 2); SOME (If e1 e2 e3) od
       else if tag = «Mat» ∧ LENGTH args = 2 then
         do e <- to_exp (nth args 0); ls <- dest_expr (nth args 1); pes <- to_pes ls; SOME (Mat e pes) od
       else if tag = «Let» ∧ LENGTH args = 3 then
         do
           vo <- to_option dest_atom (nth args 0);
           e1 <- to_exp (nth args 1);
           e2 <- to_exp (nth args 2);
           SOME (Let vo e1 e2)
         od
       else if tag = «Letrec» ∧ LENGTH args = 2 then
         do ls <- dest_expr (nth args 0); funs <- to_funs ls; e <- to_exp (nth args 1); SOME (Letrec funs e) od
       else if tag = «Tannot» ∧ LENGTH args = 2 then
         do e <- to_exp (nth args 0); t <- to_ast_t (nth args 1); SOME (Tannot e t) od
       else if tag = «Lannot» ∧ LENGTH args = 2 then
         do e <- to_exp (nth args 0); l <- to_locs (nth args 1); SOME (Lannot e l) od
       else if tag = «Open» ∧ LENGTH args = 2 then
         do ls <- dest_expr (nth args 0); ms <- OPT_MMAP dest_atom ls; e <- to_exp (nth args 1); SOME (Open ms e) od
       else if tag = «Assert» ∧ LENGTH args = 2 then
         do e <- to_exp (nth args 0); sa <- to_shape (nth args 1); SOME (Assert e sa) od
       else NONE
     od) ∧ to_exps [] = SOME [] ∧ (∀ss s. to_exps (s::ss) = do e <- to_exp s; es <- to_exps ss; SOME (e::es) od) ∧
  to_pes [] = SOME [] ∧
  (∀ss s.
     to_pes (s::ss) =
     do
       ls <- dest_expr s;
       OPTION_IGNORE_BIND (assert (LENGTH ls = 2))
         do p <- to_pat (nth ls 0); e <- to_exp (nth ls 1); pes <- to_pes ss; SOME ((p,e)::pes) od
     od) ∧ to_funs [] = SOME [] ∧
  ∀ss s.
    to_funs (s::ss) =
    do
      ls <- dest_expr s;
      OPTION_IGNORE_BIND (assert (LENGTH ls = 3))
        do
          f <- dest_atom (nth ls 0);
          x <- dest_atom (nth ls 1);
          e <- to_exp (nth ls 2);
          funs <- to_funs ss;
          SOME ((f,x,e)::funs)
        od
    od -/
def to_pes : List sexp → Option (List (ast.pat × ast.exp))
  | [] => some []
  | s :: ss => match _h : dest_expr s with | none => none | some ls => if _h : (LENGTH ls) = 2 then OPTION_BIND (to_pat (nth ls 0)) (fun p => OPTION_BIND (to_exp (nth ls 1)) (fun e => OPTION_BIND (to_pes ss) (fun pes => some ((p, e) :: pes)))) else none
termination_by s => sizeOf s
decreasing_by sexp_decrease
/- HOL4: (∀sexp.
     to_exp sexp =
     do
       (tag,args) <- dest_tagged sexp;
       if tag = «Raise» ∧ LENGTH args = 1 then do e <- to_exp (nth args 0); SOME (Raise e) od
       else if tag = «Handle» ∧ LENGTH args = 2 then
         do e <- to_exp (nth args 0); ls <- dest_expr (nth args 1); pes <- to_pes ls; SOME (Handle e pes) od
       else if tag = «Lit» ∧ LENGTH args = 1 then do l <- to_lit (nth args 0); SOME (Lit l) od
       else if tag = «Con» ∧ LENGTH args = 2 then
         do io <- to_option to_id (nth args 0); ls <- dest_expr (nth args 1); es <- to_exps ls; SOME (Con io es) od
       else if tag = «Ident» ∧ LENGTH args = 1 then do i <- to_id (nth args 0); SOME (Var i) od
       else if tag = «Fun» ∧ LENGTH args = 2 then
         do x <- dest_atom (nth args 0); e <- to_exp (nth args 1); SOME (Fun x e) od
       else if tag = «App» ∧ LENGTH args = 2 then
         do oper <- to_op (nth args 0); ls <- dest_expr (nth args 1); es <- to_exps ls; SOME (App oper es) od
       else if tag = «Log» ∧ LENGTH args = 3 then
         do lo <- to_lop (nth args 0); e1 <- to_exp (nth args 1); e2 <- to_exp (nth args 2); SOME (Log lo e1 e2) od
       else if tag = «If» ∧ LENGTH args = 3 then
         do e1 <- to_exp (nth args 0); e2 <- to_exp (nth args 1); e3 <- to_exp (nth args 2); SOME (If e1 e2 e3) od
       else if tag = «Mat» ∧ LENGTH args = 2 then
         do e <- to_exp (nth args 0); ls <- dest_expr (nth args 1); pes <- to_pes ls; SOME (Mat e pes) od
       else if tag = «Let» ∧ LENGTH args = 3 then
         do
           vo <- to_option dest_atom (nth args 0);
           e1 <- to_exp (nth args 1);
           e2 <- to_exp (nth args 2);
           SOME (Let vo e1 e2)
         od
       else if tag = «Letrec» ∧ LENGTH args = 2 then
         do ls <- dest_expr (nth args 0); funs <- to_funs ls; e <- to_exp (nth args 1); SOME (Letrec funs e) od
       else if tag = «Tannot» ∧ LENGTH args = 2 then
         do e <- to_exp (nth args 0); t <- to_ast_t (nth args 1); SOME (Tannot e t) od
       else if tag = «Lannot» ∧ LENGTH args = 2 then
         do e <- to_exp (nth args 0); l <- to_locs (nth args 1); SOME (Lannot e l) od
       else if tag = «Open» ∧ LENGTH args = 2 then
         do ls <- dest_expr (nth args 0); ms <- OPT_MMAP dest_atom ls; e <- to_exp (nth args 1); SOME (Open ms e) od
       else if tag = «Assert» ∧ LENGTH args = 2 then
         do e <- to_exp (nth args 0); sa <- to_shape (nth args 1); SOME (Assert e sa) od
       else NONE
     od) ∧ to_exps [] = SOME [] ∧ (∀ss s. to_exps (s::ss) = do e <- to_exp s; es <- to_exps ss; SOME (e::es) od) ∧
  to_pes [] = SOME [] ∧
  (∀ss s.
     to_pes (s::ss) =
     do
       ls <- dest_expr s;
       OPTION_IGNORE_BIND (assert (LENGTH ls = 2))
         do p <- to_pat (nth ls 0); e <- to_exp (nth ls 1); pes <- to_pes ss; SOME ((p,e)::pes) od
     od) ∧ to_funs [] = SOME [] ∧
  ∀ss s.
    to_funs (s::ss) =
    do
      ls <- dest_expr s;
      OPTION_IGNORE_BIND (assert (LENGTH ls = 3))
        do
          f <- dest_atom (nth ls 0);
          x <- dest_atom (nth ls 1);
          e <- to_exp (nth ls 2);
          funs <- to_funs ss;
          SOME ((f,x,e)::funs)
        od
    od -/
def to_funs : List sexp → Option (List (mlstring × mlstring × ast.exp))
  | [] => some []
  | s :: ss => match _h : dest_expr s with | none => none | some ls => if _h : (LENGTH ls) = 3 then OPTION_BIND (dest_atom (nth ls 0)) (fun f => OPTION_BIND (dest_atom (nth ls 1)) (fun x => OPTION_BIND (to_exp (nth ls 2)) (fun e => OPTION_BIND (to_funs ss) (fun funs => some ((f, x, e) :: funs))))) else none
termination_by s => sizeOf s
decreasing_by sexp_decrease
end
/- HOL4: ∀sexp.
    to_ctor sexp =
    do
      ls <- dest_expr sexp;
      OPTION_IGNORE_BIND (assert (LENGTH ls = 2))
        do cn <- dest_atom (nth ls 0); tls <- dest_expr (nth ls 1); ts <- to_ast_ts tls; SOME (cn,ts) od
    od -/
def to_ctor (sexp : sexp) : Option (mlstring × List ast.ast_t) :=
  OPTION_BIND (dest_expr sexp) (fun ls => OPTION_IGNORE_BIND (OPTION_GUARD ((LENGTH ls) = 2)) (OPTION_BIND (dest_atom (nth ls 0)) (fun cn => OPTION_BIND (dest_expr (nth ls 1)) (fun tls => OPTION_BIND (to_ast_ts tls) (fun ts => some (cn, ts))))))
/- HOL4: ∀sexp.
    to_tdef sexp =
    do
      ls <- dest_expr sexp;
      OPTION_IGNORE_BIND (assert (LENGTH ls = 3))
        do
          tvls <- dest_expr (nth ls 0);
          tvs <- OPT_MMAP dest_atom tvls;
          tn <- dest_atom (nth ls 1);
          cls <- dest_expr (nth ls 2);
          ctors <- OPT_MMAP to_ctor cls;
          SOME (tvs,tn,ctors)
        od
    od -/
def to_tdef (sexp : sexp) : Option (List mlstring × mlstring × List (mlstring × List ast.ast_t)) :=
  OPTION_BIND (dest_expr sexp) (fun ls => OPTION_IGNORE_BIND (OPTION_GUARD ((LENGTH ls) = 3)) (OPTION_BIND (dest_expr (nth ls 0)) (fun tvls => OPTION_BIND (OPT_MMAP dest_atom tvls) (fun tvs => OPTION_BIND (dest_atom (nth ls 1)) (fun tn => OPTION_BIND (dest_expr (nth ls 2)) (fun cls => OPTION_BIND (OPT_MMAP to_ctor cls) (fun ctors => some (tvs, tn, ctors))))))))
/- HOL4: ∀sexp. to_type_def sexp = do ls <- dest_expr sexp; OPT_MMAP to_tdef ls od -/
def to_type_def (sexp : sexp) : Option ast.type_def :=
  OPTION_BIND (dest_expr sexp) (fun ls => OPT_MMAP to_tdef ls)
mutual
/- HOL4: (∀sexp.
     to_dec sexp =
     do
       (tag,args) <- dest_tagged sexp;
       if tag = «Dlet» ∧ LENGTH args = 3 then
         do l <- to_locs (nth args 0); p <- to_pat (nth args 1); e <- to_exp (nth args 2); SOME (Dlet l p e) od
       else if tag = «Dletrec» ∧ LENGTH args = 2 then
         do l <- to_locs (nth args 0); ls <- dest_expr (nth args 1); funs <- to_funs ls; SOME (Dletrec l funs) od
       else if tag = «Dtype» ∧ LENGTH args = 2 then
         do l <- to_locs (nth args 0); tds <- to_type_def (nth args 1); SOME (Dtype l tds) od
       else if tag = «Dtabbrev» ∧ LENGTH args = 4 then
         do
           l <- to_locs (nth args 0);
           tvls <- dest_expr (nth args 1);
           tvs <- OPT_MMAP dest_atom tvls;
           tn <- dest_atom (nth args 2);
           t <- to_ast_t (nth args 3);
           SOME (Dtabbrev l tvs tn t)
         od
       else if tag = «Dexn» ∧ LENGTH args = 3 then
         do
           l <- to_locs (nth args 0);
           cn <- dest_atom (nth args 1);
           tls <- dest_expr (nth args 2);
           ts <- to_ast_ts tls;
           SOME (Dexn l cn ts)
         od
       else if tag = «Dmod» ∧ LENGTH args = 2 then
         do mn <- dest_atom (nth args 0); ls <- dest_expr (nth args 1); ds <- to_decs ls; SOME (Dmod mn ds) od
       else if tag = «Dlocal» ∧ LENGTH args = 2 then
         do
           lls <- dest_expr (nth args 0);
           lds <- to_decs lls;
           ls <- dest_expr (nth args 1);
           ds <- to_decs ls;
           SOME (Dlocal lds ds)
         od
       else if tag = «Denv» ∧ LENGTH args = 1 then do n <- dest_atom (nth args 0); SOME (Denv n) od
       else if tag = «Dopen» ∧ LENGTH args = 2 then
         do l <- to_locs (nth args 0); ls <- dest_expr (nth args 1); ms <- OPT_MMAP dest_atom ls; SOME (Dopen l ms) od
       else NONE
     od) ∧ to_decs [] = SOME [] ∧ ∀ss s. to_decs (s::ss) = do d <- to_dec s; ds <- to_decs ss; SOME (d::ds) od -/
def to_dec : sexp → Option ast.dec
  | sexp => match _h : dest_tagged sexp with | none => none | some (tag, args) => if _h : (tag = (mlit "Dlet")) ∧ ((LENGTH args) = 3) then OPTION_BIND (to_locs (nth args 0)) (fun l => OPTION_BIND (to_pat (nth args 1)) (fun p => OPTION_BIND (to_exp (nth args 2)) (fun e => some (ast.Dlet l p e)))) else if _h : (tag = (mlit "Dletrec")) ∧ ((LENGTH args) = 2) then OPTION_BIND (to_locs (nth args 0)) (fun l => match _h : dest_expr (nth args 1) with | none => none | some ls => OPTION_BIND (to_funs ls) (fun funs => some (ast.Dletrec l funs))) else if _h : (tag = (mlit "Dtype")) ∧ ((LENGTH args) = 2) then OPTION_BIND (to_locs (nth args 0)) (fun l => OPTION_BIND (to_type_def (nth args 1)) (fun tds => some (ast.Dtype l tds))) else if _h : (tag = (mlit "Dtabbrev")) ∧ ((LENGTH args) = 4) then OPTION_BIND (to_locs (nth args 0)) (fun l => match _h : dest_expr (nth args 1) with | none => none | some tvls => OPTION_BIND (OPT_MMAP dest_atom tvls) (fun tvs => OPTION_BIND (dest_atom (nth args 2)) (fun tn => OPTION_BIND (to_ast_t (nth args 3)) (fun t => some (ast.Dtabbrev l tvs tn t))))) else if _h : (tag = (mlit "Dexn")) ∧ ((LENGTH args) = 3) then OPTION_BIND (to_locs (nth args 0)) (fun l => OPTION_BIND (dest_atom (nth args 1)) (fun cn => match _h : dest_expr (nth args 2) with | none => none | some tls => OPTION_BIND (to_ast_ts tls) (fun ts => some (ast.Dexn l cn ts)))) else if _h : (tag = (mlit "Dmod")) ∧ ((LENGTH args) = 2) then OPTION_BIND (dest_atom (nth args 0)) (fun mn => match _h : dest_expr (nth args 1) with | none => none | some ls => OPTION_BIND (to_decs ls) (fun ds => some (ast.Dmod mn ds))) else if _h : (tag = (mlit "Dlocal")) ∧ ((LENGTH args) = 2) then match _h : dest_expr (nth args 0) with | none => none | some lls => OPTION_BIND (to_decs lls) (fun lds => match _h : dest_expr (nth args 1) with | none => none | some ls => OPTION_BIND (to_decs ls) (fun ds => some (ast.Dlocal lds ds))) else if _h : (tag = (mlit "Denv")) ∧ ((LENGTH args) = 1) then OPTION_BIND (dest_atom (nth args 0)) (fun n => some (ast.Denv n)) else if _h : (tag = (mlit "Dopen")) ∧ ((LENGTH args) = 2) then OPTION_BIND (to_locs (nth args 0)) (fun l => match _h : dest_expr (nth args 1) with | none => none | some ls => OPTION_BIND (OPT_MMAP dest_atom ls) (fun ms => some (ast.Dopen l ms))) else none
termination_by s => sizeOf s
decreasing_by sexp_decrease
/- HOL4: (∀sexp.
     to_dec sexp =
     do
       (tag,args) <- dest_tagged sexp;
       if tag = «Dlet» ∧ LENGTH args = 3 then
         do l <- to_locs (nth args 0); p <- to_pat (nth args 1); e <- to_exp (nth args 2); SOME (Dlet l p e) od
       else if tag = «Dletrec» ∧ LENGTH args = 2 then
         do l <- to_locs (nth args 0); ls <- dest_expr (nth args 1); funs <- to_funs ls; SOME (Dletrec l funs) od
       else if tag = «Dtype» ∧ LENGTH args = 2 then
         do l <- to_locs (nth args 0); tds <- to_type_def (nth args 1); SOME (Dtype l tds) od
       else if tag = «Dtabbrev» ∧ LENGTH args = 4 then
         do
           l <- to_locs (nth args 0);
           tvls <- dest_expr (nth args 1);
           tvs <- OPT_MMAP dest_atom tvls;
           tn <- dest_atom (nth args 2);
           t <- to_ast_t (nth args 3);
           SOME (Dtabbrev l tvs tn t)
         od
       else if tag = «Dexn» ∧ LENGTH args = 3 then
         do
           l <- to_locs (nth args 0);
           cn <- dest_atom (nth args 1);
           tls <- dest_expr (nth args 2);
           ts <- to_ast_ts tls;
           SOME (Dexn l cn ts)
         od
       else if tag = «Dmod» ∧ LENGTH args = 2 then
         do mn <- dest_atom (nth args 0); ls <- dest_expr (nth args 1); ds <- to_decs ls; SOME (Dmod mn ds) od
       else if tag = «Dlocal» ∧ LENGTH args = 2 then
         do
           lls <- dest_expr (nth args 0);
           lds <- to_decs lls;
           ls <- dest_expr (nth args 1);
           ds <- to_decs ls;
           SOME (Dlocal lds ds)
         od
       else if tag = «Denv» ∧ LENGTH args = 1 then do n <- dest_atom (nth args 0); SOME (Denv n) od
       else if tag = «Dopen» ∧ LENGTH args = 2 then
         do l <- to_locs (nth args 0); ls <- dest_expr (nth args 1); ms <- OPT_MMAP dest_atom ls; SOME (Dopen l ms) od
       else NONE
     od) ∧ to_decs [] = SOME [] ∧ ∀ss s. to_decs (s::ss) = do d <- to_dec s; ds <- to_decs ss; SOME (d::ds) od -/
def to_decs : List sexp → Option (List ast.dec)
  | [] => some []
  | s :: ss => OPTION_BIND (to_dec s) (fun d => OPTION_BIND (to_decs ss) (fun ds => some (d :: ds)))
termination_by s => sizeOf s
decreasing_by sexp_decrease
end
/- HOL4: ∀sexp. to_dec_list sexp = do ls <- dest_expr sexp; to_decs ls od -/
def to_dec_list (sexp : sexp) : Option (List ast.dec) :=
  OPTION_BIND (dest_expr sexp) (fun ls => to_decs ls)

/- HOL4: (∀x. f (g x) = SOME x) ⇒ OPT_MMAP f (MAP g ls) = SOME ls -/
theorem opt_mmap_map_some {α β : Type} (f : β → Option α) (g : α → β) (ls : List α) :
    (∀ x, f (g x) = some x) → OPT_MMAP f (MAP g ls) = some ls := by
  intro h
  induction ls <;> simp_all [OPT_MMAP, MAP, OPTION_BIND]

/- HOL4: (∀x. f (g x) = SOME x) ⇒ to_option f (from_option g opt) = SOME opt -/
theorem to_from_option_some {α : Type} (f : sexp → Option α) (g : α → sexp) (opt : Option α) :
    (∀ x, f (g x) = some x) → to_option f (from_option g opt) = some opt := by
  intro h
  cases opt <;> simp [from_option, to_option, dest_atom, dest_tagged, dest_expr, OPTION_IGNORE_BIND, OPTION_GUARD, OPTION_BIND, LENGTH, nth, EL, TL, HD, h]

/- HOL4: to_int_pair (from_int_pair p) = SOME p -/
theorem to_from_int_pair_ok (p : Int × Int) : to_int_pair (from_int_pair p) = some p := by
  cases p
  simp [from_int_pair, to_int_pair, dest_atom, dest_tagged, dest_expr, OPTION_IGNORE_BIND, OPTION_GUARD, OPTION_BIND, LENGTH, nth, EL, TL, HD, mlint.fromString_toString]

/- HOL4: to_id (from_id id) = SOME id -/
theorem to_from_id_ok (id : «namespace».id mlstring mlstring) : to_id (from_id id) = some id := by
  induction id <;> rw [from_id, to_id] <;> simp_all [dest_atom, dest_tagged, dest_expr, OPTION_IGNORE_BIND, OPTION_GUARD, OPTION_BIND, LENGTH, nth, EL, TL, HD]

/- HOL4: to_lit (from_lit lit) = SOME lit -/
theorem to_from_lit_ok (lit : ast.lit) : to_lit (from_lit lit) = some lit := by
  have bound : ∀ {α : Type} (w : word α), w2n w < dimword α := fun w => w.isLt
  cases lit <;> simp +decide [from_lit, to_lit, mlit, bound, mlint.fromString_toString, mlint.fromNatString_toString, strlen, chr_to_str, strsub, dest_atom, dest_tagged, dest_expr, OPTION_IGNORE_BIND, OPTION_GUARD, OPTION_BIND, LENGTH, nth, EL, TL, HD]

/- HOL4: to_shift (from_shift s) = SOME s -/
theorem to_from_shift_ok (s : ast.shift) : to_shift (from_shift s) = some s := by
  cases s <;> simp +decide [from_shift, to_shift, mlit]

/- HOL4: to_div_round (from_div_round r) = SOME r -/
theorem to_from_div_round_ok (r : ast.div_round) : to_div_round (from_div_round r) = some r := by
  cases r <;> simp +decide [from_div_round, to_div_round, mlit]

/- HOL4: to_arith (from_arith a) = SOME a -/
theorem to_from_arith_ok (a : ast.arith) : to_arith (from_arith a) = some a := by
  cases a <;> simp +decide [from_arith, to_arith, mlit, to_from_shift_ok, to_from_div_round_ok, mlint.fromNatString_toString, dest_atom, dest_tagged, dest_expr, OPTION_IGNORE_BIND, OPTION_GUARD, OPTION_BIND, LENGTH, nth, EL, TL, HD]

/- HOL4: to_word_size (from_word_size w) = SOME w -/
theorem to_from_word_size_ok (w : ast.word_size) : to_word_size (from_word_size w) = some w := by
  cases w <;> simp +decide [from_word_size, to_word_size, mlit]

/- HOL4: to_prim_type (from_prim_type pt) = SOME pt -/
theorem to_from_prim_type_ok (pt : ast.prim_type) : to_prim_type (from_prim_type pt) = some pt := by
  cases pt <;> simp +decide [from_prim_type, to_prim_type, mlit, to_from_word_size_ok, dest_atom, dest_tagged, dest_expr, OPTION_IGNORE_BIND, OPTION_GUARD, OPTION_BIND, LENGTH, nth, EL, TL, HD]

/- HOL4: to_thunk_mode (from_thunk_mode tm) = SOME tm -/
theorem to_from_thunk_mode_ok (tm : ast.thunk_mode) :
    to_thunk_mode (from_thunk_mode tm) = some tm := by
  cases tm <;> simp +decide [from_thunk_mode, to_thunk_mode, mlit]

/- HOL4: to_thunk_op (from_thunk_op t) = SOME t -/
theorem to_from_thunk_op_ok (t : ast.thunk_op) : to_thunk_op (from_thunk_op t) = some t := by
  cases t <;> simp +decide [from_thunk_op, to_thunk_op, mlit, to_from_thunk_mode_ok, dest_atom, dest_tagged, dest_expr, OPTION_IGNORE_BIND, OPTION_GUARD, OPTION_BIND, LENGTH, nth, EL, TL, HD]

/- HOL4: to_opb (from_opb opb) = SOME opb -/
theorem to_from_opb_ok (opb : ast.opb) : to_opb (from_opb opb) = some opb := by
  cases opb <;> simp +decide [from_opb, to_opb, mlit]

/- HOL4: to_test (from_test t) = SOME t -/
theorem to_from_test_ok (t : ast.test) : to_test (from_test t) = some t := by
  cases t <;> simp +decide [from_test, to_test, mlit, to_from_opb_ok, dest_atom, dest_tagged, dest_expr, OPTION_IGNORE_BIND, OPTION_GUARD, OPTION_BIND, LENGTH, nth, EL, TL, HD]

/- HOL4: to_op (from_op op) = SOME op -/
set_option maxHeartbeats 4000000 in
theorem to_from_op_ok (op : ast.op) : to_op (from_op op) = some op := by
  cases op <;> simp +decide [from_op, to_op, mlit, dest_tagged, dest_atom, OPTION_BIND,
    LENGTH, nth, EL, TL, HD, to_from_test_ok, to_from_arith_ok, to_from_prim_type_ok,
    to_from_thunk_op_ok]


/- HOL4: (∀t. to_ast_t (from_ast_t t) = SOME t) ∧
  (∀ts. to_ast_ts (from_ast_ts ts) = SOME ts) -/
theorem to_from_ast_t_ok :
    (∀ t, to_ast_t (from_ast_t t) = some t) ∧
    (∀ ts, to_ast_ts (from_ast_ts ts) = some ts) := by
  suffices h : ∀ x, to_ast_t (from_ast_t x) = some x by
    refine ⟨h, ?_⟩
    intro xs
    induction xs <;> rw [from_ast_ts, to_ast_ts] <;> simp_all [OPTION_BIND]
  intro x
  induction x using ast.ast_t.rec (motive_2 := fun xs => to_ast_ts (from_ast_ts xs) = some xs)
  all_goals first | rw [from_ast_t, to_ast_t] | rw [from_ast_ts, to_ast_ts]
  all_goals simp_all +decide [mlit, dest_atom, dest_tagged, dest_expr, OPTION_IGNORE_BIND, OPTION_GUARD, OPTION_BIND, LENGTH, nth, EL, TL, HD, to_from_id_ok]

/- HOL4: (∀pat. to_pat (from_pat pat) = SOME pat) ∧
  (∀pats. to_pats (from_pats pats) = SOME pats) -/
theorem to_from_pat_ok :
    (∀ pat, to_pat (from_pat pat) = some pat) ∧
    (∀ pats, to_pats (from_pats pats) = some pats) := by
  suffices h : ∀ x, to_pat (from_pat x) = some x by
    refine ⟨h, ?_⟩
    intro xs
    induction xs <;> rw [from_pats, to_pats] <;> simp_all [OPTION_BIND]
  intro x
  induction x using ast.pat.rec (motive_2 := fun xs => to_pats (from_pats xs) = some xs)
  all_goals first | rw [from_pat, to_pat] | rw [from_pats, to_pats]
  all_goals simp_all +decide [mlit, dest_atom, dest_tagged, dest_expr, OPTION_IGNORE_BIND, OPTION_GUARD, OPTION_BIND, LENGTH, nth, EL, TL, HD, to_from_option_some to_id from_id _ to_from_id_ok, to_from_lit_ok, to_from_ast_t_ok.1]

/- HOL4: to_lop (from_lop lop) = SOME lop -/
theorem to_from_lop_ok (lop : ast.lop) : to_lop (from_lop lop) = some lop := by
  cases lop <;> simp +decide [from_lop, to_lop, mlit]

/- HOL4: to_locs (from_locs locs) = SOME locs -/
theorem to_from_locs_ok (locs : ast.locs) : to_locs (from_locs locs) = some locs := by
  cases locs <;> simp [to_locs, from_locs, dest_atom, dest_tagged, dest_expr, OPTION_IGNORE_BIND, OPTION_GUARD, OPTION_BIND, LENGTH, nth, EL, TL, HD, to_from_int_pair_ok]

/- HOL4: (∀sa. to_shape (from_shape sa) = SOME sa) ∧
  (∀sas. to_shapes (from_shapes sas) = SOME sas) -/
theorem to_from_shape_ok :
    (∀ sa, to_shape (from_shape sa) = some sa) ∧
    (∀ sas, to_shapes (from_shapes sas) = some sas) := by
  suffices h : ∀ x, to_shape (from_shape x) = some x by
    refine ⟨h, ?_⟩
    intro xs
    induction xs <;> rw [from_shapes, to_shapes] <;> simp_all [OPTION_BIND]
  intro x
  induction x using ast.shape_assert.rec (motive_2 := fun xs => to_shapes (from_shapes xs) = some xs)
  all_goals first | rw [from_shape, to_shape] | rw [from_shapes, to_shapes]
  all_goals simp_all +decide [mlit, dest_atom, dest_tagged, dest_expr, OPTION_IGNORE_BIND, OPTION_GUARD, OPTION_BIND, LENGTH, nth, EL, TL, HD, to_from_id_ok, to_from_prim_type_ok]

/- HOL4: (∀e. to_exp (from_exp e) = SOME e) ∧
  (∀es. to_exps (from_exps es) = SOME es) ∧
  (∀pes. to_pes (from_pes pes) = SOME pes) ∧
  (∀funs. to_funs (from_funs funs) = SOME funs) -/
set_option maxHeartbeats 4000000 in
theorem to_from_exp_ok :
    (∀ e, to_exp (from_exp e) = some e) ∧
    (∀ es, to_exps (from_exps es) = some es) ∧
    (∀ pes, to_pes (from_pes pes) = some pes) ∧
    (∀ funs, to_funs (from_funs funs) = some funs) := by
  suffices h : (∀ e, to_exp (from_exp e) = some e) ∧
      (∀ fs, to_funs (from_funs fs) = some fs) ∧
      (∀ es, to_exps (from_exps es) = some es) ∧
      (∀ ps, to_pes (from_pes ps) = some ps) from ⟨h.1,h.2.2.1,h.2.2.2,h.2.1⟩
  apply from_exp.mutual_induct
    (fun e => to_exp (from_exp e) = some e)
    (fun fs => to_funs (from_funs fs) = some fs)
    (fun es => to_exps (from_exps es) = some es)
    (fun ps => to_pes (from_pes ps) = some ps)
  all_goals intros
  all_goals first | rw [from_exp, to_exp] | rw [from_exps, to_exps]
                  | rw [from_funs, to_funs] | rw [from_pes, to_pes]
  all_goals simp +decide [mlit, dest_atom, dest_tagged, dest_expr, OPTION_BIND, LENGTH, nth,
    EL, TL, HD, to_from_option_some to_id from_id _ to_from_id_ok, to_from_lit_ok,
    to_from_option_some dest_atom Atom _ (fun _ => rfl), to_from_id_ok, to_from_op_ok,
    to_from_lop_ok, to_from_ast_t_ok.1, to_from_locs_ok, to_from_shape_ok.1,
    opt_mmap_map_some dest_atom Atom _ (fun _ => rfl), to_from_pat_ok.1, *]

/- HOL4: to_ctor (from_ctor c) = SOME c -/
theorem to_from_ctor_ok (c : mlstring × List ast.ast_t) : to_ctor (from_ctor c) = some c := by
  cases c
  simp [to_ctor, from_ctor, dest_atom, dest_tagged, dest_expr, OPTION_IGNORE_BIND, OPTION_GUARD, OPTION_BIND, LENGTH, nth, EL, TL, HD, to_from_ast_t_ok.2]

/- HOL4: to_tdef (from_tdef td) = SOME td -/
theorem to_from_tdef_ok (td : List mlstring × mlstring × List (mlstring × List ast.ast_t)) :
    to_tdef (from_tdef td) = some td := by
  obtain ⟨a,b,c⟩ := td
  simp [to_tdef, from_tdef, dest_atom, dest_tagged, dest_expr, OPTION_IGNORE_BIND, OPTION_GUARD, OPTION_BIND, LENGTH, nth, EL, TL, HD, opt_mmap_map_some to_ctor from_ctor _ to_from_ctor_ok,
    opt_mmap_map_some dest_atom Atom _ (fun _ => rfl)]

/- HOL4: to_type_def (from_type_def td) = SOME td -/
theorem to_from_type_def_ok (td : ast.type_def) : to_type_def (from_type_def td) = some td := by
  exact opt_mmap_map_some _ _ _ to_from_tdef_ok

/- HOL4: (∀dec. to_dec (from_dec dec) = SOME dec) ∧
  (∀decs. to_decs (from_decs decs) = SOME decs) -/
theorem to_from_dec_ok :
    (∀ dec, to_dec (from_dec dec) = some dec) ∧
    (∀ decs, to_decs (from_decs decs) = some decs) := by
  suffices h : ∀ x, to_dec (from_dec x) = some x by
    refine ⟨h, ?_⟩
    intro xs
    induction xs <;> rw [from_decs, to_decs] <;> simp_all [OPTION_BIND]
  intro x
  induction x using ast.dec.rec (motive_2 := fun xs => to_decs (from_decs xs) = some xs)
  all_goals first | rw [from_dec, to_dec] | rw [from_decs, to_decs]
  all_goals simp_all +decide [mlit, dest_atom, dest_tagged, dest_expr, OPTION_IGNORE_BIND, OPTION_GUARD, OPTION_BIND, LENGTH, nth, EL, TL, HD, to_from_exp_ok.1, to_from_exp_ok.2.2.2, to_from_ast_t_ok.1, to_from_ast_t_ok.2, to_from_pat_ok.1, to_from_type_def_ok, to_from_locs_ok, opt_mmap_map_some dest_atom Atom _ (fun _ => rfl)]

/- HOL4: to_dec_list (from_dec_list decs) = SOME decs -/
theorem to_from_dec_list_ok (decs : List ast.dec) :
    to_dec_list (from_dec_list decs) = some decs := by
  exact to_from_dec_ok.2 decs

end ast_sexp

