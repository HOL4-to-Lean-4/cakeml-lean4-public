-- Translation of CakeML `semantics/proofs/source_cvScript.sml` (milestone 7).
import CakeML.Basis.Pure.BasisCv
import CakeML.Semantics.Ast
import CakeML.Semantics.Namespace
import CakeML.Prelude.Location

noncomputable section
open Classical
namespace source_cv
open HOL mlstring basis_cv
open «namespace» (Short Long Bind)
open ast (lit shift div_round arith word_size thunk_mode thunk_op opb test prim_type op ast_t pat lop locs
  shape_assert exp dec modN varN typeN conN tvarN)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-! ### namespace -/

/- HOL4: from_namespace_namespace_id f0 f1 (Short v0) = cv$Pair (cv$Num 0) (f1 v0) ∧
  from_namespace_namespace_id f0 f1 (Long v0 v1) =
  cv$Pair (cv$Num 1) (cv$Pair (f0 v0) (from_namespace_namespace_id f0 f1 v1)) -/
def from_namespace_namespace_id {μ ν : Type} (f0 : μ → cv) (f1 : ν → cv) : «namespace».id μ ν → cv
  | .Short v0 => cv.Pair (cv.Num 0) (f1 v0)
  | .Long v0 v1 => cv.Pair (cv.Num 1) (cv.Pair (f0 v0) (from_namespace_namespace_id f0 f1 v1))
/- HOL4: to_namespace_id t0 t1 v =
  if cv_has_shape [SOME 1; NONE] v then Long (t0 (cv_fst (cv_snd v))) (to_namespace_id t0 t1 (cv_snd (cv_snd v)))
  else Short (t1 (cv_snd v)) -/
def to_namespace_id{μ ν : Type} (t0 : cv → μ) (t1 : cv → ν) (v : cv) : «namespace».id μ ν :=
  if _h : cv_has_shape [some 1, none] v then Long (t0 (cv_fst (cv_snd v))) (to_namespace_id t0 t1 (cv_snd (cv_snd v))) else Short (t1 (cv_snd v))
termination_by sizeOf v
decreasing_by all_goals cv_smaller
/- HOL4: ∀x x0 x1. to_namespace_id x x0 x1 = to_namespace_id_tupled (x,x0,x1) -/
def to_namespace_id_tupled {μ ν : Type} (x : (cv → μ) × (cv → ν) × cv) : «namespace».id μ ν :=
  to_namespace_id x.1 x.2.1 x.2.2

mutual
/- HOL4: from_namespace_namespace_namespace f0 f1 f2 (Bind v0 v1) =
  cv$Pair (from_list (from_pair f1 f2) v0) (from_list (from_pair f0 (from_namespace_namespace_namespace f0 f1 f2)) v1) -/
def from_namespace_namespace_namespace {μ ν υ : Type} (f0 : μ → cv) (f1 : ν → cv) (f2 : υ → cv) : «namespace».namespace μ ν υ → cv
  | .Bind v0 v1 => cv.Pair (from_list (from_pair f1 f2) v0) (from_namespace_namespace_namespace___1 f0 f1 f2 v1)
/- HOL4: ∀x x0 x1 x2.
    from_namespace_namespace_namespace___1 x x0 x1 x2 =
    from_namespace_namespace_namespace_UNION (INR (INL (x,x0,x1,x2))) -/
def from_namespace_namespace_namespace___1 {μ ν υ : Type} (f0 : μ → cv) (f1 : ν → cv) (f2 : υ → cv) :
    List (μ × «namespace».namespace μ ν υ) → cv
  | [] => cv.Num 0
  | v0 :: v1 => cv.Pair (from_namespace_namespace_namespace___2 f0 f1 f2 v0) (from_namespace_namespace_namespace___1 f0 f1 f2 v1)
/- HOL4: ∀x x0 x1 x2.
    from_namespace_namespace_namespace___2 x x0 x1 x2 =
    from_namespace_namespace_namespace_UNION (INR (INR (x,x0,x1,x2))) -/
def from_namespace_namespace_namespace___2 {μ ν υ : Type} (f0 : μ → cv) (f1 : ν → cv) (f2 : υ → cv) :
    μ × «namespace».namespace μ ν υ → cv
  | (v0, v1) => cv.Pair (f0 v0) (from_namespace_namespace_namespace f0 f1 f2 v1)
end
/- HOL4: ∀x x0 x1 x2.
    from_namespace_namespace_namespace x x0 x1 x2 = from_namespace_namespace_namespace_UNION (INL (x,x0,x1,x2)) -/
/- HOL4: ∀x x0 x1 x2.
    from_namespace_namespace_namespace___1 x x0 x1 x2 =
    from_namespace_namespace_namespace_UNION (INR (INL (x,x0,x1,x2))) -/
/- HOL4: ∀x x0 x1 x2.
    from_namespace_namespace_namespace___2 x x0 x1 x2 =
    from_namespace_namespace_namespace_UNION (INR (INR (x,x0,x1,x2))) -/
def from_namespace_namespace_namespace_UNION {μ ν υ : Type} :
    ((μ → cv) × (ν → cv) × (υ → cv) × «namespace».namespace μ ν υ) ⊕
      ((μ → cv) × (ν → cv) × (υ → cv) × List (μ × «namespace».namespace μ ν υ)) ⊕
        ((μ → cv) × (ν → cv) × (υ → cv) × μ × «namespace».namespace μ ν υ) → cv
  | .inl (x, x0, x1, x2) => from_namespace_namespace_namespace x x0 x1 x2
  | .inr (.inl (x, x0, x1, x2)) => from_namespace_namespace_namespace___1 x x0 x1 x2
  | .inr (.inr (x, x0, x1, x2)) => from_namespace_namespace_namespace___2 x x0 x1 x2

mutual
/- HOL4: to_namespace_namespace t0 t1 t2 v =
  if cv_has_shape [NONE] v then
    Bind (to_list (to_pair t1 t2) (cv_fst v)) (to_list (to_pair t0 (to_namespace_namespace t0 t1 t2)) (cv_snd v))
  else ARB -/
def to_namespace_namespace{μ ν υ : Type} [Nonempty μ] [Nonempty ν] [Nonempty υ] (t0 : cv → μ) (t1 : cv → ν) (t2 : cv → υ) (v : cv) : «namespace».namespace μ ν υ :=
  if _h : cv_has_shape [none] v then Bind (to_list (to_pair t1 t2) (cv_fst v)) (to_namespace_namespace___1 t0 t1 t2 (cv_snd v)) else ARB
termination_by sizeOf v
decreasing_by all_goals cv_smaller
/- HOL4: ∀x x0 x1 x2.
    to_namespace_namespace___1 x x0 x1 x2 = OUTL (OUTR (to_namespace_namespace_UNION (INR (INL (x,x0,x1,x2))))) -/
def to_namespace_namespace___1 {μ ν υ : Type} [Nonempty μ] [Nonempty ν] [Nonempty υ]
    (t0 : cv → μ) (t1 : cv → ν) (t2 : cv → υ) (v : cv) : List (μ × «namespace».namespace μ ν υ) :=
  if _h : cv_has_shape [none] v then
    to_namespace_namespace___2 t0 t1 t2 (cv_fst v) :: to_namespace_namespace___1 t0 t1 t2 (cv_snd v)
  else []
termination_by sizeOf v
decreasing_by all_goals cv_smaller
/- HOL4: ∀x x0 x1 x2.
    to_namespace_namespace___2 x x0 x1 x2 = OUTR (OUTR (to_namespace_namespace_UNION (INR (INR (x,x0,x1,x2))))) -/
def to_namespace_namespace___2 {μ ν υ : Type} [Nonempty μ] [Nonempty ν] [Nonempty υ]
    (t0 : cv → μ) (t1 : cv → ν) (t2 : cv → υ) (v : cv) : μ × «namespace».namespace μ ν υ :=
  if _h : cv_has_shape [none] v then (t0 (cv_fst v), to_namespace_namespace t0 t1 t2 (cv_snd v)) else ARB
termination_by sizeOf v
decreasing_by all_goals cv_smaller
end
/- HOL4: ∀x x0 x1 x2. to_namespace_namespace x x0 x1 x2 = OUTL (to_namespace_namespace_UNION (INL (x,x0,x1,x2))) -/
/- HOL4: ∀x x0 x1 x2.
    to_namespace_namespace___1 x x0 x1 x2 = OUTL (OUTR (to_namespace_namespace_UNION (INR (INL (x,x0,x1,x2))))) -/
/- HOL4: ∀x x0 x1 x2.
    to_namespace_namespace___2 x x0 x1 x2 = OUTR (OUTR (to_namespace_namespace_UNION (INR (INR (x,x0,x1,x2))))) -/
def to_namespace_namespace_UNION {μ ν υ : Type} [Nonempty μ] [Nonempty ν] [Nonempty υ] :
    ((cv → μ) × (cv → ν) × (cv → υ) × cv) ⊕ ((cv → μ) × (cv → ν) × (cv → υ) × cv) ⊕
        ((cv → μ) × (cv → ν) × (cv → υ) × cv) →
      «namespace».namespace μ ν υ ⊕ List (μ × «namespace».namespace μ ν υ) ⊕ (μ × «namespace».namespace μ ν υ)
  | .inl (x, x0, x1, x2) => .inl (to_namespace_namespace x x0 x1 x2)
  | .inr (.inl (x, x0, x1, x2)) => .inr (.inl (to_namespace_namespace___1 x x0 x1 x2))
  | .inr (.inr (x, x0, x1, x2)) => .inr (.inr (to_namespace_namespace___2 x x0 x1 x2))

/-! ### location -/

/- HOL4: from_location_location_locn UNKNOWNpt = cv$Num 0 ∧ from_location_location_locn EOFpt = cv$Num 1 ∧
  from_location_location_locn (POSN v0 v1) = cv$Pair (cv$Num v0) (cv$Num v1) -/
def from_location_location_locn : location.locn → cv
  | .UNKNOWNpt => cv.Num 0
  | .EOFpt => cv.Num 1
  | .POSN v0 v1 => cv.Pair (cv.Num v0) (cv.Num v1)
/- HOL4: ∀v. to_location_locn v =
      if v = cv$Num 0 then UNKNOWNpt else if v = cv$Num 1 then EOFpt else POSN (cv$c2n (cv_fst v)) (cv$c2n (cv_snd v)) -/
def to_location_locn (v : cv) : location.locn :=
  if _h : v = (cv.Num 0) then location.UNKNOWNpt else if _h : v = (cv.Num 1) then location.EOFpt else location.POSN (c2n (cv_fst v)) (c2n (cv_snd v))
/- HOL4: from_location_location_locs (Locs v0 v1) = cv$Pair (from_location_location_locn v0) (from_location_location_locn v1) -/
def from_location_location_locs : location.locs → cv
  | .Locs v0 v1 => cv.Pair (from_location_location_locn v0) (from_location_location_locn v1)
/- HOL4: ∀v. to_location_locs v = Locs (to_location_locn (cv_fst v)) (to_location_locn (cv_snd v)) -/
def to_location_locs (v : cv) : location.locs :=
  location.Locs (to_location_locn (cv_fst v)) (to_location_locn (cv_snd v))

/-! ### ast, types without nested recursion -/

/- HOL4: from_ast_ast_shift Lsl = cv$Num 0 ∧ from_ast_ast_shift Lsr = cv$Num 1 ∧ from_ast_ast_shift Asr = cv$Num 2 ∧
  from_ast_ast_shift Ror = cv$Num 3 -/
def from_ast_ast_shift : shift → cv
  | .Lsl => cv.Num 0
  | .Lsr => cv.Num 1
  | .Asr => cv.Num 2
  | .Ror => cv.Num 3
/- HOL4: ∀v. to_ast_shift v = if v = cv$Num 0 then Lsl else if v = cv$Num 1 then Lsr else if v = cv$Num 2 then Asr else Ror -/
def to_ast_shift (v : cv) : shift :=
  if v = (cv.Num 0) then ast.Lsl else if v = (cv.Num 1) then ast.Lsr else if v = (cv.Num 2) then ast.Asr else ast.Ror
/- HOL4: from_ast_ast_div_round TowardsZero = cv$Num 0 ∧ from_ast_ast_div_round RoundDown = cv$Num 1 -/
def from_ast_ast_div_round : div_round → cv
  | .TowardsZero => cv.Num 0
  | .RoundDown => cv.Num 1
/- HOL4: ∀v. to_ast_div_round v = if v = cv$Num 0 then TowardsZero else RoundDown -/
def to_ast_div_round (v : cv) : div_round :=
  if v = (cv.Num 0) then ast.TowardsZero else ast.RoundDown
/- HOL4: from_ast_ast_arith Add = cv$Num 0 ∧ from_ast_ast_arith Sub = cv$Num 1 ∧ from_ast_ast_arith Mul = cv$Num 2 ∧
  (∀v0. from_ast_ast_arith (Div v0) = cv$Pair (cv$Num 3) (from_ast_ast_div_round v0)) ∧
  (∀v0. from_ast_ast_arith (Mod v0) = cv$Pair (cv$Num 4) (from_ast_ast_div_round v0)) ∧
  from_ast_ast_arith Neg = cv$Num 5 ∧ from_ast_ast_arith And = cv$Num 6 ∧ from_ast_ast_arith Xor = cv$Num 7 ∧
  from_ast_ast_arith Or = cv$Num 8 ∧ from_ast_ast_arith Not = cv$Num 9 ∧ from_ast_ast_arith Absolute = cv$Num 10 ∧
  from_ast_ast_arith Sqrt = cv$Num 11 ∧ from_ast_ast_arith FMA = cv$Num 12 ∧
  ∀v0. from_ast_ast_arith (Shift v0) = cv$Pair (cv$Num 13) (from_ast_ast_shift v0) -/
def from_ast_ast_arith : arith → cv
  | .Add => cv.Num 0
  | .Sub => cv.Num 1
  | .Mul => cv.Num 2
  | .Div v0 => cv.Pair (cv.Num 3) (from_ast_ast_div_round v0)
  | .Mod v0 => cv.Pair (cv.Num 4) (from_ast_ast_div_round v0)
  | .Neg => cv.Num 5
  | .And => cv.Num 6
  | .Xor => cv.Num 7
  | .Or => cv.Num 8
  | .Not => cv.Num 9
  | .Absolute => cv.Num 10
  | .Sqrt => cv.Num 11
  | .FMA => cv.Num 12
  | .Shift v0 => cv.Pair (cv.Num 13) (from_ast_ast_shift v0)
/- HOL4: ∀v. to_ast_arith v =
      if v = cv$Num 0 then Add
      else if v = cv$Num 1 then Sub
      else if v = cv$Num 2 then Mul
      else if cv_has_shape [SOME 3] v then Div (to_ast_div_round (cv_snd v))
      else if cv_has_shape [SOME 4] v then Mod (to_ast_div_round (cv_snd v))
      else if v = cv$Num 5 then Neg
      else if v = cv$Num 6 then And
      else if v = cv$Num 7 then Xor
      else if v = cv$Num 8 then Or
      else if v = cv$Num 9 then Not
      else if v = cv$Num 10 then Absolute
      else if v = cv$Num 11 then Sqrt
      else if v = cv$Num 12 then FMA
      else Shift (to_ast_shift (cv_snd v)) -/
def to_ast_arith (v : cv) : arith :=
  if v = (cv.Num 0) then ast.Add else if v = (cv.Num 1) then ast.Sub else if v = (cv.Num 2) then ast.Mul else if cv_has_shape [some 3] v then ast.Div (to_ast_div_round (cv_snd v)) else if cv_has_shape [some 4] v then ast.Mod (to_ast_div_round (cv_snd v)) else if v = (cv.Num 5) then ast.Neg else if v = (cv.Num 6) then ast.And else if v = (cv.Num 7) then ast.Xor else if v = (cv.Num 8) then ast.Or else if v = (cv.Num 9) then ast.Not else if v = (cv.Num 10) then ast.Absolute else if v = (cv.Num 11) then ast.Sqrt else if v = (cv.Num 12) then ast.FMA else ast.Shift (to_ast_shift (cv_snd v))
/- HOL4: from_ast_ast_word_size W8 = cv$Num 0 ∧ from_ast_ast_word_size W64 = cv$Num 1 -/
def from_ast_ast_word_size : word_size → cv
  | .W8 => cv.Num 0
  | .W64 => cv.Num 1
/- HOL4: ∀v. to_ast_word_size v = if v = cv$Num 0 then W8 else W64 -/
def to_ast_word_size (v : cv) : word_size :=
  if v = (cv.Num 0) then ast.W8 else ast.W64
/- HOL4: from_ast_ast_thunk_mode Evaluated = cv$Num 0 ∧ from_ast_ast_thunk_mode NotEvaluated = cv$Num 1 -/
def from_ast_ast_thunk_mode : thunk_mode → cv
  | .Evaluated => cv.Num 0
  | .NotEvaluated => cv.Num 1
/- HOL4: ∀v. to_ast_thunk_mode v = if v = cv$Num 0 then Evaluated else NotEvaluated -/
def to_ast_thunk_mode (v : cv) : thunk_mode :=
  if v = (cv.Num 0) then ast.Evaluated else ast.NotEvaluated
/- HOL4: (∀v0. from_ast_ast_thunk_op (AllocThunk v0) = cv$Pair (cv$Num 0) (from_ast_ast_thunk_mode v0)) ∧
  (∀v0. from_ast_ast_thunk_op (UpdateThunk v0) = cv$Pair (cv$Num 1) (from_ast_ast_thunk_mode v0)) ∧
  from_ast_ast_thunk_op ForceThunk = cv$Num 2 -/
def from_ast_ast_thunk_op : thunk_op → cv
  | .AllocThunk v0 => cv.Pair (cv.Num 0) (from_ast_ast_thunk_mode v0)
  | .UpdateThunk v0 => cv.Pair (cv.Num 1) (from_ast_ast_thunk_mode v0)
  | .ForceThunk => cv.Num 2
/- HOL4: ∀v. to_ast_thunk_op v =
      if cv_has_shape [SOME 0] v then AllocThunk (to_ast_thunk_mode (cv_snd v))
      else if cv_has_shape [NONE] v then UpdateThunk (to_ast_thunk_mode (cv_snd v))
      else ForceThunk -/
def to_ast_thunk_op (v : cv) : thunk_op :=
  if cv_has_shape [some 0] v then ast.AllocThunk (to_ast_thunk_mode (cv_snd v)) else if cv_has_shape [none] v then ast.UpdateThunk (to_ast_thunk_mode (cv_snd v)) else ast.ForceThunk
/- HOL4: from_ast_ast_opb Lt = cv$Num 0 ∧ from_ast_ast_opb Gt = cv$Num 1 ∧ from_ast_ast_opb Leq = cv$Num 2 ∧
  from_ast_ast_opb Geq = cv$Num 3 -/
def from_ast_ast_opb : opb → cv
  | .Lt => cv.Num 0
  | .Gt => cv.Num 1
  | .Leq => cv.Num 2
  | .Geq => cv.Num 3
/- HOL4: ∀v. to_ast_opb v = if v = cv$Num 0 then Lt else if v = cv$Num 1 then Gt else if v = cv$Num 2 then Leq else Geq -/
def to_ast_opb (v : cv) : opb :=
  if v = (cv.Num 0) then ast.Lt else if v = (cv.Num 1) then ast.Gt else if v = (cv.Num 2) then ast.Leq else ast.Geq
/- HOL4: from_ast_ast_test Equal = cv$Num 0 ∧
  (∀v0. from_ast_ast_test (Compare v0) = cv$Pair (cv$Num 1) (from_ast_ast_opb v0)) ∧
  ∀v0. from_ast_ast_test (AltCompare v0) = cv$Pair (cv$Num 2) (from_ast_ast_opb v0) -/
def from_ast_ast_test : test → cv
  | .Equal => cv.Num 0
  | .Compare v0 => cv.Pair (cv.Num 1) (from_ast_ast_opb v0)
  | .AltCompare v0 => cv.Pair (cv.Num 2) (from_ast_ast_opb v0)
/- HOL4: ∀v. to_ast_test v =
      if v = cv$Num 0 then Equal
      else if cv_has_shape [SOME 1] v then Compare (to_ast_opb (cv_snd v))
      else AltCompare (to_ast_opb (cv_snd v)) -/
def to_ast_test (v : cv) : test :=
  if v = (cv.Num 0) then ast.Equal else if cv_has_shape [some 1] v then ast.Compare (to_ast_opb (cv_snd v)) else ast.AltCompare (to_ast_opb (cv_snd v))
/- HOL4: from_ast_ast_prim_type BoolT = cv$Num 0 ∧ from_ast_ast_prim_type IntT = cv$Num 1 ∧
  from_ast_ast_prim_type CharT = cv$Num 2 ∧ from_ast_ast_prim_type StrT = cv$Num 3 ∧
  (∀v0. from_ast_ast_prim_type (WordT v0) = cv$Pair (cv$Num 4) (from_ast_ast_word_size v0)) ∧
  from_ast_ast_prim_type Float64T = cv$Num 5 -/
def from_ast_ast_prim_type : prim_type → cv
  | .BoolT => cv.Num 0
  | .IntT => cv.Num 1
  | .CharT => cv.Num 2
  | .StrT => cv.Num 3
  | .WordT v0 => cv.Pair (cv.Num 4) (from_ast_ast_word_size v0)
  | .Float64T => cv.Num 5
/- HOL4: ∀v. to_ast_prim_type v =
      if v = cv$Num 0 then BoolT
      else if v = cv$Num 1 then IntT
      else if v = cv$Num 2 then CharT
      else if v = cv$Num 3 then StrT
      else if cv_has_shape [NONE] v then WordT (to_ast_word_size (cv_snd v))
      else Float64T -/
def to_ast_prim_type (v : cv) : prim_type :=
  if v = (cv.Num 0) then ast.BoolT else if v = (cv.Num 1) then ast.IntT else if v = (cv.Num 2) then ast.CharT else if v = (cv.Num 3) then ast.StrT else if cv_has_shape [none] v then ast.WordT (to_ast_word_size (cv_snd v)) else ast.Float64T
/- HOL4: (∀v0 v1.
     from_ast_ast_op (Arith v0 v1) = cv$Pair (cv$Num 0) (cv$Pair (from_ast_ast_arith v0) (from_ast_ast_prim_type v1))) ∧
  (∀v0. from_ast_ast_op (UnsafeIndexArith v0) = cv$Pair (cv$Num 1) (from_ast_ast_arith v0)) ∧
  (∀v0. from_ast_ast_op (UnsafeIndexTest v0) = cv$Pair (cv$Num 2) (from_ast_ast_test v0)) ∧
  (∀v0 v1.
     from_ast_ast_op (FromTo v0 v1) =
     cv$Pair (cv$Num 3) (cv$Pair (from_ast_ast_prim_type v0) (from_ast_ast_prim_type v1))) ∧
  from_ast_ast_op Equality = cv$Num 4 ∧ from_ast_ast_op PolyCompare = cv$Num 5 ∧ from_ast_ast_op PtrEq = cv$Num 6 ∧
  (∀v0 v1.
     from_ast_ast_op (Test v0 v1) = cv$Pair (cv$Num 7) (cv$Pair (from_ast_ast_test v0) (from_ast_ast_prim_type v1))) ∧
  from_ast_ast_op Opapp = cv$Num 8 ∧ from_ast_ast_op Opassign = cv$Num 9 ∧ from_ast_ast_op Opref = cv$Num 10 ∧
  from_ast_ast_op Opderef = cv$Num 11 ∧ from_ast_ast_op Aw8alloc = cv$Num 12 ∧ from_ast_ast_op Aw8sub = cv$Num 13 ∧
  from_ast_ast_op Aw8length = cv$Num 14 ∧ from_ast_ast_op Aw8ScanEq = cv$Num 15 ∧
  from_ast_ast_op Aw8ScanNeq = cv$Num 16 ∧ from_ast_ast_op Aw8update = cv$Num 17 ∧
  from_ast_ast_op Aw8subBit = cv$Num 18 ∧ from_ast_ast_op Aw8updateBit = cv$Num 19 ∧
  from_ast_ast_op CopyStrStr = cv$Num 20 ∧ from_ast_ast_op CopyStrAw8 = cv$Num 21 ∧
  from_ast_ast_op CopyAw8Str = cv$Num 22 ∧ from_ast_ast_op CopyAw8Aw8 = cv$Num 23 ∧
  from_ast_ast_op CopyVecVec = cv$Num 24 ∧ from_ast_ast_op CopyVecArr = cv$Num 25 ∧
  from_ast_ast_op CopyArrVec = cv$Num 26 ∧ from_ast_ast_op CopyArrArr = cv$Num 27 ∧
  from_ast_ast_op XorAw8Str_unsafe = cv$Num 28 ∧ from_ast_ast_op Implode = cv$Num 29 ∧
  from_ast_ast_op Explode = cv$Num 30 ∧ from_ast_ast_op Strsub = cv$Num 31 ∧ from_ast_ast_op Strlen = cv$Num 32 ∧
  from_ast_ast_op StrScanEq = cv$Num 33 ∧ from_ast_ast_op StrScanNeq = cv$Num 34 ∧ from_ast_ast_op Strcat = cv$Num 35 ∧
  from_ast_ast_op VfromList = cv$Num 36 ∧ from_ast_ast_op Vsub = cv$Num 37 ∧ from_ast_ast_op Vlength = cv$Num 38 ∧
  from_ast_ast_op Aalloc = cv$Num 39 ∧ from_ast_ast_op AallocEmpty = cv$Num 40 ∧
  from_ast_ast_op AallocFixed = cv$Num 41 ∧ from_ast_ast_op Asub = cv$Num 42 ∧ from_ast_ast_op Alength = cv$Num 43 ∧
  from_ast_ast_op Aupdate = cv$Num 44 ∧ from_ast_ast_op Strsub_unsafe = cv$Num 45 ∧
  from_ast_ast_op Vsub_unsafe = cv$Num 46 ∧ from_ast_ast_op Asub_unsafe = cv$Num 47 ∧
  from_ast_ast_op Aupdate_unsafe = cv$Num 48 ∧ from_ast_ast_op Aw8sub_unsafe = cv$Num 49 ∧
  from_ast_ast_op Aw8update_unsafe = cv$Num 50 ∧ from_ast_ast_op Aw8subBit_unsafe = cv$Num 51 ∧
  from_ast_ast_op Aw8updateBit_unsafe = cv$Num 52 ∧
  (∀v0. from_ast_ast_op (ThunkOp v0) = cv$Pair (cv$Num 53) (from_ast_ast_thunk_op v0)) ∧
  from_ast_ast_op ListAppend = cv$Num 54 ∧ from_ast_ast_op ConfigGC = cv$Num 55 ∧
  (∀v0. from_ast_ast_op (FFI v0) = cv$Pair (cv$Num 56) (from_mlstring_mlstring_mlstring v0)) ∧
  from_ast_ast_op Eval = cv$Num 57 ∧ from_ast_ast_op Env_id = cv$Num 58 -/
def from_ast_ast_op : op → cv
  | .Arith v0 v1 => cv.Pair (cv.Num 0) (cv.Pair (from_ast_ast_arith v0) (from_ast_ast_prim_type v1))
  | .UnsafeIndexArith v0 => cv.Pair (cv.Num 1) (from_ast_ast_arith v0)
  | .UnsafeIndexTest v0 => cv.Pair (cv.Num 2) (from_ast_ast_test v0)
  | .FromTo v0 v1 => cv.Pair (cv.Num 3) (cv.Pair (from_ast_ast_prim_type v0) (from_ast_ast_prim_type v1))
  | .Equality => cv.Num 4
  | .PolyCompare => cv.Num 5
  | .PtrEq => cv.Num 6
  | .Test v0 v1 => cv.Pair (cv.Num 7) (cv.Pair (from_ast_ast_test v0) (from_ast_ast_prim_type v1))
  | .Opapp => cv.Num 8
  | .Opassign => cv.Num 9
  | .Opref => cv.Num 10
  | .Opderef => cv.Num 11
  | .Aw8alloc => cv.Num 12
  | .Aw8sub => cv.Num 13
  | .Aw8length => cv.Num 14
  | .Aw8ScanEq => cv.Num 15
  | .Aw8ScanNeq => cv.Num 16
  | .Aw8update => cv.Num 17
  | .Aw8subBit => cv.Num 18
  | .Aw8updateBit => cv.Num 19
  | .CopyStrStr => cv.Num 20
  | .CopyStrAw8 => cv.Num 21
  | .CopyAw8Str => cv.Num 22
  | .CopyAw8Aw8 => cv.Num 23
  | .CopyVecVec => cv.Num 24
  | .CopyVecArr => cv.Num 25
  | .CopyArrVec => cv.Num 26
  | .CopyArrArr => cv.Num 27
  | .XorAw8Str_unsafe => cv.Num 28
  | .Implode => cv.Num 29
  | .Explode => cv.Num 30
  | .Strsub => cv.Num 31
  | .Strlen => cv.Num 32
  | .StrScanEq => cv.Num 33
  | .StrScanNeq => cv.Num 34
  | .Strcat => cv.Num 35
  | .VfromList => cv.Num 36
  | .Vsub => cv.Num 37
  | .Vlength => cv.Num 38
  | .Aalloc => cv.Num 39
  | .AallocEmpty => cv.Num 40
  | .AallocFixed => cv.Num 41
  | .Asub => cv.Num 42
  | .Alength => cv.Num 43
  | .Aupdate => cv.Num 44
  | .Strsub_unsafe => cv.Num 45
  | .Vsub_unsafe => cv.Num 46
  | .Asub_unsafe => cv.Num 47
  | .Aupdate_unsafe => cv.Num 48
  | .Aw8sub_unsafe => cv.Num 49
  | .Aw8update_unsafe => cv.Num 50
  | .Aw8subBit_unsafe => cv.Num 51
  | .Aw8updateBit_unsafe => cv.Num 52
  | .ThunkOp v0 => cv.Pair (cv.Num 53) (from_ast_ast_thunk_op v0)
  | .ListAppend => cv.Num 54
  | .ConfigGC => cv.Num 55
  | .FFI v0 => cv.Pair (cv.Num 56) (from_mlstring_mlstring_mlstring v0)
  | .Eval => cv.Num 57
  | .Env_id => cv.Num 58
/- HOL4: ∀v. to_ast_op v =
      if cv_has_shape [SOME 0; NONE] v then
        Arith (to_ast_arith (cv_fst (cv_snd v))) (to_ast_prim_type (cv_snd (cv_snd v)))
      else if cv_has_shape [SOME 1] v then UnsafeIndexArith (to_ast_arith (cv_snd v))
      else if cv_has_shape [SOME 2] v then UnsafeIndexTest (to_ast_test (cv_snd v))
      else if cv_has_shape [SOME 3; NONE] v then
        FromTo (to_ast_prim_type (cv_fst (cv_snd v))) (to_ast_prim_type (cv_snd (cv_snd v)))
      else if v = cv$Num 4 then Equality
      else if v = cv$Num 5 then PolyCompare
      else if v = cv$Num 6 then PtrEq
      else if cv_has_shape [SOME 7; NONE] v then
        Test (to_ast_test (cv_fst (cv_snd v))) (to_ast_prim_type (cv_snd (cv_snd v)))
      else if v = cv$Num 8 then Opapp
      else if v = cv$Num 9 then Opassign
      else if v = cv$Num 10 then Opref
      else if v = cv$Num 11 then Opderef
      else if v = cv$Num 12 then Aw8alloc
      else if v = cv$Num 13 then Aw8sub
      else if v = cv$Num 14 then Aw8length
      else if v = cv$Num 15 then Aw8ScanEq
      else if v = cv$Num 16 then Aw8ScanNeq
      else if v = cv$Num 17 then Aw8update
      else if v = cv$Num 18 then Aw8subBit
      else if v = cv$Num 19 then Aw8updateBit
      else if v = cv$Num 20 then CopyStrStr
      else if v = cv$Num 21 then CopyStrAw8
      else if v = cv$Num 22 then CopyAw8Str
      else if v = cv$Num 23 then CopyAw8Aw8
      else if v = cv$Num 24 then CopyVecVec
      else if v = cv$Num 25 then CopyVecArr
      else if v = cv$Num 26 then CopyArrVec
      else if v = cv$Num 27 then CopyArrArr
      else if v = cv$Num 28 then XorAw8Str_unsafe
      else if v = cv$Num 29 then Implode
      else if v = cv$Num 30 then Explode
      else if v = cv$Num 31 then Strsub
      else if v = cv$Num 32 then Strlen
      else if v = cv$Num 33 then StrScanEq
      else if v = cv$Num 34 then StrScanNeq
      else if v = cv$Num 35 then Strcat
      else if v = cv$Num 36 then VfromList
      else if v = cv$Num 37 then Vsub
      else if v = cv$Num 38 then Vlength
      else if v = cv$Num 39 then Aalloc
      else if v = cv$Num 40 then AallocEmpty
      else if v = cv$Num 41 then AallocFixed
      else if v = cv$Num 42 then Asub
      else if v = cv$Num 43 then Alength
      else if v = cv$Num 44 then Aupdate
      else if v = cv$Num 45 then Strsub_unsafe
      else if v = cv$Num 46 then Vsub_unsafe
      else if v = cv$Num 47 then Asub_unsafe
      else if v = cv$Num 48 then Aupdate_unsafe
      else if v = cv$Num 49 then Aw8sub_unsafe
      else if v = cv$Num 50 then Aw8update_unsafe
      else if v = cv$Num 51 then Aw8subBit_unsafe
      else if v = cv$Num 52 then Aw8updateBit_unsafe
      else if cv_has_shape [SOME 53] v then ThunkOp (to_ast_thunk_op (cv_snd v))
      else if v = cv$Num 54 then ListAppend
      else if v = cv$Num 55 then ConfigGC
      else if cv_has_shape [NONE] v then FFI (to_mlstring_mlstring (cv_snd v))
      else if v = cv$Num 57 then Eval
      else Env_id -/
def to_ast_op (v : cv) : op :=
  if cv_has_shape [some 0, none] v then ast.Arith (to_ast_arith (cv_fst (cv_snd v))) (to_ast_prim_type (cv_snd (cv_snd v))) else if cv_has_shape [some 1] v then ast.UnsafeIndexArith (to_ast_arith (cv_snd v)) else if cv_has_shape [some 2] v then ast.UnsafeIndexTest (to_ast_test (cv_snd v)) else if cv_has_shape [some 3, none] v then ast.FromTo (to_ast_prim_type (cv_fst (cv_snd v))) (to_ast_prim_type (cv_snd (cv_snd v))) else if v = (cv.Num 4) then ast.Equality else if v = (cv.Num 5) then ast.PolyCompare else if v = (cv.Num 6) then ast.PtrEq else if cv_has_shape [some 7, none] v then ast.Test (to_ast_test (cv_fst (cv_snd v))) (to_ast_prim_type (cv_snd (cv_snd v))) else if v = (cv.Num 8) then ast.Opapp else if v = (cv.Num 9) then ast.Opassign else if v = (cv.Num 10) then ast.Opref else if v = (cv.Num 11) then ast.Opderef else if v = (cv.Num 12) then ast.Aw8alloc else if v = (cv.Num 13) then ast.Aw8sub else if v = (cv.Num 14) then ast.Aw8length else if v = (cv.Num 15) then ast.Aw8ScanEq else if v = (cv.Num 16) then ast.Aw8ScanNeq else if v = (cv.Num 17) then ast.Aw8update else if v = (cv.Num 18) then ast.Aw8subBit else if v = (cv.Num 19) then ast.Aw8updateBit else if v = (cv.Num 20) then ast.CopyStrStr else if v = (cv.Num 21) then ast.CopyStrAw8 else if v = (cv.Num 22) then ast.CopyAw8Str else if v = (cv.Num 23) then ast.CopyAw8Aw8 else if v = (cv.Num 24) then ast.CopyVecVec else if v = (cv.Num 25) then ast.CopyVecArr else if v = (cv.Num 26) then ast.CopyArrVec else if v = (cv.Num 27) then ast.CopyArrArr else if v = (cv.Num 28) then ast.XorAw8Str_unsafe else if v = (cv.Num 29) then ast.Implode else if v = (cv.Num 30) then ast.Explode else if v = (cv.Num 31) then ast.Strsub else if v = (cv.Num 32) then ast.Strlen else if v = (cv.Num 33) then ast.StrScanEq else if v = (cv.Num 34) then ast.StrScanNeq else if v = (cv.Num 35) then ast.Strcat else if v = (cv.Num 36) then ast.VfromList else if v = (cv.Num 37) then ast.Vsub else if v = (cv.Num 38) then ast.Vlength else if v = (cv.Num 39) then ast.Aalloc else if v = (cv.Num 40) then ast.AallocEmpty else if v = (cv.Num 41) then ast.AallocFixed else if v = (cv.Num 42) then ast.Asub else if v = (cv.Num 43) then ast.Alength else if v = (cv.Num 44) then ast.Aupdate else if v = (cv.Num 45) then ast.Strsub_unsafe else if v = (cv.Num 46) then ast.Vsub_unsafe else if v = (cv.Num 47) then ast.Asub_unsafe else if v = (cv.Num 48) then ast.Aupdate_unsafe else if v = (cv.Num 49) then ast.Aw8sub_unsafe else if v = (cv.Num 50) then ast.Aw8update_unsafe else if v = (cv.Num 51) then ast.Aw8subBit_unsafe else if v = (cv.Num 52) then ast.Aw8updateBit_unsafe else if cv_has_shape [some 53] v then ast.ThunkOp (to_ast_thunk_op (cv_snd v)) else if v = (cv.Num 54) then ast.ListAppend else if v = (cv.Num 55) then ast.ConfigGC else if cv_has_shape [none] v then ast.FFI (to_mlstring_mlstring (cv_snd v)) else if v = (cv.Num 57) then ast.Eval else ast.Env_id
/- HOL4: from_ast_ast_lop Andalso = cv$Num 0 ∧ from_ast_ast_lop Orelse = cv$Num 1 -/
def from_ast_ast_lop : lop → cv
  | .Andalso => cv.Num 0
  | .Orelse => cv.Num 1
/- HOL4: ∀v. to_ast_lop v = if v = cv$Num 0 then Andalso else Orelse -/
def to_ast_lop (v : cv) : lop :=
  if v = (cv.Num 0) then ast.Andalso else ast.Orelse
/- HOL4: from_ast_ast_locs NoLocs = cv$Num 0 ∧
  ∀v0 v1. from_ast_ast_locs (Locs v0 v1) = cv$Pair (from_pair from_int from_int v0) (from_pair from_int from_int v1) -/
def from_ast_ast_locs : locs → cv
  | .NoLocs => cv.Num 0
  | .Locs v0 v1 => cv.Pair (from_pair from_int from_int v0) (from_pair from_int from_int v1)
/- HOL4: ∀v. to_ast_locs v =
      if v = cv$Num 0 then NoLocs else Locs (to_pair to_int to_int (cv_fst v)) (to_pair to_int to_int (cv_snd v)) -/
def to_ast_locs (v : cv) : locs :=
  if v = (cv.Num 0) then ast.NoLocs else ast.Locs (to_pair to_int to_int (cv_fst v)) (to_pair to_int to_int (cv_snd v))
/- HOL4: (∀v0. from_ast_ast_lit (IntLit v0) = cv$Pair (cv$Num 0) (from_int v0)) ∧
  (∀v0. from_ast_ast_lit (Char v0) = cv$Pair (cv$Num 1) (from_char v0)) ∧
  (∀v0. from_ast_ast_lit (StrLit v0) = cv$Pair (cv$Num 2) (from_mlstring_mlstring_mlstring v0)) ∧
  (∀v0. from_ast_ast_lit (Word8 v0) = cv$Pair (cv$Num 3) (from_word v0)) ∧
  (∀v0. from_ast_ast_lit (Word64 v0) = cv$Pair (cv$Num 4) (from_word v0)) ∧
  ∀v0. from_ast_ast_lit (Float64 v0) = cv$Pair (cv$Num 5) (from_word v0) -/
def from_ast_ast_lit : lit → cv
  | .IntLit v0 => cv.Pair (cv.Num 0) (from_int v0)
  | .Char v0 => cv.Pair (cv.Num 1) (from_char v0)
  | .StrLit v0 => cv.Pair (cv.Num 2) (from_mlstring_mlstring_mlstring v0)
  | .Word8 v0 => cv.Pair (cv.Num 3) (from_word v0)
  | .Word64 v0 => cv.Pair (cv.Num 4) (from_word v0)
  | .Float64 v0 => cv.Pair (cv.Num 5) (from_word v0)
/- HOL4: ∀v. to_ast_lit v =
      if cv_has_shape [SOME 0] v then IntLit (to_int (cv_snd v))
      else if cv_has_shape [SOME 1] v then Char (to_char (cv_snd v))
      else if cv_has_shape [SOME 2] v then StrLit (to_mlstring_mlstring (cv_snd v))
      else if cv_has_shape [SOME 3] v then Word8 (to_word (cv_snd v))
      else if cv_has_shape [SOME 4] v then Word64 (to_word (cv_snd v))
      else Float64 (to_word (cv_snd v)) -/
def to_ast_lit (v : cv) : lit :=
  if cv_has_shape [some 0] v then ast.IntLit (to_int (cv_snd v)) else if cv_has_shape [some 1] v then ast.Char (to_char (cv_snd v)) else if cv_has_shape [some 2] v then ast.StrLit (to_mlstring_mlstring (cv_snd v)) else if cv_has_shape [some 3] v then ast.Word8 (to_word (cv_snd v)) else if cv_has_shape [some 4] v then ast.Word64 (to_word (cv_snd v)) else ast.Float64 (to_word (cv_snd v))

/-! ### ast$ast_t -/

mutual
/- HOL4: from_ast_ast_ast_t (Atvar v0) = cv$Pair (cv$Num 0) (from_mlstring_mlstring_mlstring v0) ∧
  from_ast_ast_ast_t (Atfun v0 v1) = cv$Pair (cv$Num 1) (cv$Pair (from_ast_ast_ast_t v0) (from_ast_ast_ast_t v1)) ∧
  from_ast_ast_ast_t (Attup v0) = cv$Pair (cv$Num 2) (from_list from_ast_ast_ast_t v0) ∧
  from_ast_ast_ast_t (Atapp v0 v1) =
  cv$Pair (cv$Num 3)
    (cv$Pair (from_list from_ast_ast_ast_t v0)
       (from_namespace_namespace_id from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring v1)) -/
def from_ast_ast_ast_t : ast_t → cv
  | .Atvar v0 => cv.Pair (cv.Num 0) (from_mlstring_mlstring_mlstring v0)
  | .Atfun v0 v1 => cv.Pair (cv.Num 1) (cv.Pair (from_ast_ast_ast_t v0) (from_ast_ast_ast_t v1))
  | .Attup v0 => cv.Pair (cv.Num 2) (from_ast_ast_ast_t___1 v0)
  | .Atapp v0 v1 => cv.Pair (cv.Num 3) (cv.Pair (from_ast_ast_ast_t___1 v0) (from_namespace_namespace_id from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring v1))
/- HOL4: ∀x. from_ast_ast_ast_t___1 x = from_ast_ast_ast_t_UNION (INR x) -/
def from_ast_ast_ast_t___1 : List ast_t → cv
  | [] => cv.Num 0
  | v0 :: v1 => cv.Pair (from_ast_ast_ast_t v0) (from_ast_ast_ast_t___1 v1)
end
/- HOL4: ∀x. from_ast_ast_ast_t x = from_ast_ast_ast_t_UNION (INL x) -/
/- HOL4: ∀x. from_ast_ast_ast_t___1 x = from_ast_ast_ast_t_UNION (INR x) -/
def from_ast_ast_ast_t_UNION : ast_t ⊕ List ast_t → cv
  | .inl x => from_ast_ast_ast_t x
  | .inr x => from_ast_ast_ast_t___1 x
mutual
/- HOL4: to_ast_ast_t v =
  if cv_has_shape [SOME 1; NONE] v then Atfun (to_ast_ast_t (cv_fst (cv_snd v))) (to_ast_ast_t (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 2] v then Attup (to_list to_ast_ast_t (cv_snd v))
  else if cv_has_shape [SOME 3; NONE] v then
    Atapp (to_list to_ast_ast_t (cv_fst (cv_snd v)))
      (to_namespace_id to_mlstring_mlstring to_mlstring_mlstring (cv_snd (cv_snd v)))
  else Atvar (to_mlstring_mlstring (cv_snd v)) -/
def to_ast_ast_t (v : cv) : ast_t :=
  if _h : cv_has_shape [some 1, none] v then ast.Atfun (to_ast_ast_t (cv_fst (cv_snd v))) (to_ast_ast_t (cv_snd (cv_snd v))) else if _h : cv_has_shape [some 2] v then ast.Attup (to_ast_ast_t___1 (cv_snd v)) else if _h : cv_has_shape [some 3, none] v then ast.Atapp (to_ast_ast_t___1 (cv_fst (cv_snd v))) (to_namespace_id to_mlstring_mlstring to_mlstring_mlstring (cv_snd (cv_snd v))) else ast.Atvar (to_mlstring_mlstring (cv_snd v))
termination_by sizeOf v
decreasing_by all_goals cv_smaller
/- HOL4: ∀x. to_ast_ast_t___1 x = OUTR (to_ast_ast_t_UNION (INR x)) -/
def to_ast_ast_t___1 (v : cv) : List ast_t :=
  if _h : cv_has_shape [none] v then to_ast_ast_t (cv_fst v) :: to_ast_ast_t___1 (cv_snd v) else []
termination_by sizeOf v
decreasing_by all_goals cv_smaller
end
/- HOL4: ∀x. to_ast_ast_t x = OUTL (to_ast_ast_t_UNION (INL x)) -/
/- HOL4: ∀x. to_ast_ast_t___1 x = OUTR (to_ast_ast_t_UNION (INR x)) -/
def to_ast_ast_t_UNION : cv ⊕ cv → ast_t ⊕ List ast_t
  | .inl x => .inl (to_ast_ast_t x)
  | .inr x => .inr (to_ast_ast_t___1 x)

/-! ### ast$pat -/

mutual
/- HOL4: from_ast_ast_pat Pany = cv$Num 0 ∧
  from_ast_ast_pat (Pvar v0) = cv$Pair (cv$Num 1) (from_mlstring_mlstring_mlstring v0) ∧
  from_ast_ast_pat (Plit v0) = cv$Pair (cv$Num 2) (from_ast_ast_lit v0) ∧
  from_ast_ast_pat (Pcon v0 v1) =
  cv$Pair (cv$Num 3)
    (cv$Pair
       (from_option (from_namespace_namespace_id from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring) v0)
       (from_list from_ast_ast_pat v1)) ∧ from_ast_ast_pat (Pref v0) = cv$Pair (cv$Num 4) (from_ast_ast_pat v0) ∧
  from_ast_ast_pat (Pas v0 v1) = cv$Pair (cv$Num 5) (cv$Pair (from_ast_ast_pat v0) (from_mlstring_mlstring_mlstring v1)) ∧
  from_ast_ast_pat (Ptannot v0 v1) = cv$Pair (cv$Num 6) (cv$Pair (from_ast_ast_pat v0) (from_ast_ast_ast_t v1)) -/
def from_ast_ast_pat : pat → cv
  | .Pany => cv.Num 0
  | .Pvar v0 => cv.Pair (cv.Num 1) (from_mlstring_mlstring_mlstring v0)
  | .Plit v0 => cv.Pair (cv.Num 2) (from_ast_ast_lit v0)
  | .Pcon v0 v1 => cv.Pair (cv.Num 3) (cv.Pair (from_option (from_namespace_namespace_id from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring) v0) (from_ast_ast_pat___1 v1))
  | .Pref v0 => cv.Pair (cv.Num 4) (from_ast_ast_pat v0)
  | .Pas v0 v1 => cv.Pair (cv.Num 5) (cv.Pair (from_ast_ast_pat v0) (from_mlstring_mlstring_mlstring v1))
  | .Ptannot v0 v1 => cv.Pair (cv.Num 6) (cv.Pair (from_ast_ast_pat v0) (from_ast_ast_ast_t v1))
/- HOL4: ∀x. from_ast_ast_pat___1 x = from_ast_ast_pat_UNION (INR x) -/
def from_ast_ast_pat___1 : List pat → cv
  | [] => cv.Num 0
  | v0 :: v1 => cv.Pair (from_ast_ast_pat v0) (from_ast_ast_pat___1 v1)
end
/- HOL4: ∀x. from_ast_ast_pat x = from_ast_ast_pat_UNION (INL x) -/
/- HOL4: ∀x. from_ast_ast_pat___1 x = from_ast_ast_pat_UNION (INR x) -/
def from_ast_ast_pat_UNION : pat ⊕ List pat → cv
  | .inl x => from_ast_ast_pat x
  | .inr x => from_ast_ast_pat___1 x
mutual
/- HOL4: to_ast_pat v =
  if cv_has_shape [SOME 3; NONE] v then
    Pcon (to_option (to_namespace_id to_mlstring_mlstring to_mlstring_mlstring) (cv_fst (cv_snd v)))
      (to_list to_ast_pat (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 4] v then Pref (to_ast_pat (cv_snd v))
  else if cv_has_shape [SOME 5; NONE] v then
    Pas (to_ast_pat (cv_fst (cv_snd v))) (to_mlstring_mlstring (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 6; NONE] v then Ptannot (to_ast_pat (cv_fst (cv_snd v))) (to_ast_ast_t (cv_snd (cv_snd v)))
  else if v = cv$Num 0 then Pany
  else if cv_has_shape [SOME 1] v then Pvar (to_mlstring_mlstring (cv_snd v))
  else Plit (to_ast_lit (cv_snd v)) -/
def to_ast_pat (v : cv) : pat :=
  if _h : cv_has_shape [some 3, none] v then ast.Pcon (to_option (to_namespace_id to_mlstring_mlstring to_mlstring_mlstring) (cv_fst (cv_snd v))) (to_ast_pat___1 (cv_snd (cv_snd v))) else if _h : cv_has_shape [some 4] v then ast.Pref (to_ast_pat (cv_snd v)) else if _h : cv_has_shape [some 5, none] v then ast.Pas (to_ast_pat (cv_fst (cv_snd v))) (to_mlstring_mlstring (cv_snd (cv_snd v))) else if _h : cv_has_shape [some 6, none] v then ast.Ptannot (to_ast_pat (cv_fst (cv_snd v))) (to_ast_ast_t (cv_snd (cv_snd v))) else if _h : v = (cv.Num 0) then ast.Pany else if _h : cv_has_shape [some 1] v then ast.Pvar (to_mlstring_mlstring (cv_snd v)) else ast.Plit (to_ast_lit (cv_snd v))
termination_by sizeOf v
decreasing_by all_goals cv_smaller
/- HOL4: ∀x. to_ast_pat___1 x = OUTR (to_ast_pat_UNION (INR x)) -/
def to_ast_pat___1 (v : cv) : List pat :=
  if _h : cv_has_shape [none] v then to_ast_pat (cv_fst v) :: to_ast_pat___1 (cv_snd v) else []
termination_by sizeOf v
decreasing_by all_goals cv_smaller
end
/- HOL4: ∀x. to_ast_pat x = OUTL (to_ast_pat_UNION (INL x)) -/
/- HOL4: ∀x. to_ast_pat___1 x = OUTR (to_ast_pat_UNION (INR x)) -/
def to_ast_pat_UNION : cv ⊕ cv → pat ⊕ List pat
  | .inl x => .inl (to_ast_pat x)
  | .inr x => .inr (to_ast_pat___1 x)

/-! ### ast$shape_assert -/

mutual
/- HOL4: from_ast_ast_shape_assert AnyA = cv$Num 0 ∧
  from_ast_ast_shape_assert (PrimA v0) = cv$Pair (cv$Num 1) (from_ast_ast_prim_type v0) ∧
  from_ast_ast_shape_assert (ConsA v0) =
  cv$Pair (cv$Num 2) (from_namespace_namespace_id from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring v0) ∧
  from_ast_ast_shape_assert (TupleA v0) = cv$Pair (cv$Num 3) (from_list from_ast_ast_shape_assert v0) ∧
  from_ast_ast_shape_assert (ListA v0) = cv$Pair (cv$Num 4) (from_ast_ast_shape_assert v0) -/
def from_ast_ast_shape_assert : shape_assert → cv
  | .AnyA => cv.Num 0
  | .PrimA v0 => cv.Pair (cv.Num 1) (from_ast_ast_prim_type v0)
  | .ConsA v0 => cv.Pair (cv.Num 2) (from_namespace_namespace_id from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring v0)
  | .TupleA v0 => cv.Pair (cv.Num 3) (from_ast_ast_shape_assert___1 v0)
  | .ListA v0 => cv.Pair (cv.Num 4) (from_ast_ast_shape_assert v0)
/- HOL4: ∀x. from_ast_ast_shape_assert___1 x = from_ast_ast_shape_assert_UNION (INR x) -/
def from_ast_ast_shape_assert___1 : List shape_assert → cv
  | [] => cv.Num 0
  | v0 :: v1 => cv.Pair (from_ast_ast_shape_assert v0) (from_ast_ast_shape_assert___1 v1)
end
/- HOL4: ∀x. from_ast_ast_shape_assert x = from_ast_ast_shape_assert_UNION (INL x) -/
/- HOL4: ∀x. from_ast_ast_shape_assert___1 x = from_ast_ast_shape_assert_UNION (INR x) -/
def from_ast_ast_shape_assert_UNION : shape_assert ⊕ List shape_assert → cv
  | .inl x => from_ast_ast_shape_assert x
  | .inr x => from_ast_ast_shape_assert___1 x
mutual
/- HOL4: to_ast_shape_assert v =
  if cv_has_shape [SOME 3] v then TupleA (to_list to_ast_shape_assert (cv_snd v))
  else if cv_has_shape [SOME 4] v then ListA (to_ast_shape_assert (cv_snd v))
  else if v = cv$Num 0 then AnyA
  else if cv_has_shape [SOME 1] v then PrimA (to_ast_prim_type (cv_snd v))
  else ConsA (to_namespace_id to_mlstring_mlstring to_mlstring_mlstring (cv_snd v)) -/
def to_ast_shape_assert (v : cv) : shape_assert :=
  if _h : cv_has_shape [some 3] v then ast.TupleA (to_ast_shape_assert___1 (cv_snd v)) else if _h : cv_has_shape [some 4] v then ast.ListA (to_ast_shape_assert (cv_snd v)) else if _h : v = (cv.Num 0) then ast.AnyA else if _h : cv_has_shape [some 1] v then ast.PrimA (to_ast_prim_type (cv_snd v)) else ast.ConsA (to_namespace_id to_mlstring_mlstring to_mlstring_mlstring (cv_snd v))
termination_by sizeOf v
decreasing_by all_goals cv_smaller
/- HOL4: ∀x. to_ast_shape_assert___1 x = OUTR (to_ast_shape_assert_UNION (INR x)) -/
def to_ast_shape_assert___1 (v : cv) : List shape_assert :=
  if _h : cv_has_shape [none] v then to_ast_shape_assert (cv_fst v) :: to_ast_shape_assert___1 (cv_snd v) else []
termination_by sizeOf v
decreasing_by all_goals cv_smaller
end
/- HOL4: ∀x. to_ast_shape_assert x = OUTL (to_ast_shape_assert_UNION (INL x)) -/
/- HOL4: ∀x. to_ast_shape_assert___1 x = OUTR (to_ast_shape_assert_UNION (INR x)) -/
def to_ast_shape_assert_UNION : cv ⊕ cv → shape_assert ⊕ List shape_assert
  | .inl x => .inl (to_ast_shape_assert x)
  | .inr x => .inr (to_ast_shape_assert___1 x)

/-! ### ast$exp -/

mutual
/- HOL4: from_ast_ast_exp (Raise v0) = cv$Pair (cv$Num 0) (from_ast_ast_exp v0) ∧
  from_ast_ast_exp (Handle v0 v1) =
  cv$Pair (cv$Num 1) (cv$Pair (from_ast_ast_exp v0) (from_list (from_pair from_ast_ast_pat from_ast_ast_exp) v1)) ∧
  from_ast_ast_exp (Lit v0) = cv$Pair (cv$Num 2) (from_ast_ast_lit v0) ∧
  from_ast_ast_exp (Con v0 v1) =
  cv$Pair (cv$Num 3)
    (cv$Pair
       (from_option (from_namespace_namespace_id from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring) v0)
       (from_list from_ast_ast_exp v1)) ∧
  from_ast_ast_exp (Var v0) =
  cv$Pair (cv$Num 4) (from_namespace_namespace_id from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring v0) ∧
  from_ast_ast_exp (Fun v0 v1) = cv$Pair (cv$Num 5) (cv$Pair (from_mlstring_mlstring_mlstring v0) (from_ast_ast_exp v1)) ∧
  from_ast_ast_exp (App v0 v1) = cv$Pair (cv$Num 6) (cv$Pair (from_ast_ast_op v0) (from_list from_ast_ast_exp v1)) ∧
  from_ast_ast_exp (Log v0 v1 v2) =
  cv$Pair (cv$Num 7) (cv$Pair (from_ast_ast_lop v0) (cv$Pair (from_ast_ast_exp v1) (from_ast_ast_exp v2))) ∧
  from_ast_ast_exp (If v0 v1 v2) =
  cv$Pair (cv$Num 8) (cv$Pair (from_ast_ast_exp v0) (cv$Pair (from_ast_ast_exp v1) (from_ast_ast_exp v2))) ∧
  from_ast_ast_exp (Mat v0 v1) =
  cv$Pair (cv$Num 9) (cv$Pair (from_ast_ast_exp v0) (from_list (from_pair from_ast_ast_pat from_ast_ast_exp) v1)) ∧
  from_ast_ast_exp (Let v0 v1 v2) =
  cv$Pair (cv$Num 10)
    (cv$Pair (from_option from_mlstring_mlstring_mlstring v0) (cv$Pair (from_ast_ast_exp v1) (from_ast_ast_exp v2))) ∧
  from_ast_ast_exp (Letrec v0 v1) =
  cv$Pair (cv$Num 11)
    (cv$Pair
       (from_list
          (from_pair from_mlstring_mlstring_mlstring (from_pair from_mlstring_mlstring_mlstring from_ast_ast_exp)) v0)
       (from_ast_ast_exp v1)) ∧
  from_ast_ast_exp (Tannot v0 v1) = cv$Pair (cv$Num 12) (cv$Pair (from_ast_ast_exp v0) (from_ast_ast_ast_t v1)) ∧
  from_ast_ast_exp (Lannot v0 v1) = cv$Pair (cv$Num 13) (cv$Pair (from_ast_ast_exp v0) (from_ast_ast_locs v1)) ∧
  from_ast_ast_exp (Open v0 v1) =
  cv$Pair (cv$Num 14) (cv$Pair (from_list from_mlstring_mlstring_mlstring v0) (from_ast_ast_exp v1)) ∧
  from_ast_ast_exp (Assert v0 v1) = cv$Pair (cv$Num 15) (cv$Pair (from_ast_ast_exp v0) (from_ast_ast_shape_assert v1)) -/
def from_ast_ast_exp : exp → cv
  | .Raise v0 => cv.Pair (cv.Num 0) (from_ast_ast_exp v0)
  | .Handle v0 v1 => cv.Pair (cv.Num 1) (cv.Pair (from_ast_ast_exp v0) (from_ast_ast_exp___1 v1))
  | .Lit v0 => cv.Pair (cv.Num 2) (from_ast_ast_lit v0)
  | .Con v0 v1 => cv.Pair (cv.Num 3) (cv.Pair (from_option (from_namespace_namespace_id from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring) v0) (from_ast_ast_exp___3 v1))
  | .Ident v0 => cv.Pair (cv.Num 4) (from_namespace_namespace_id from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring v0)
  | .Fun v0 v1 => cv.Pair (cv.Num 5) (cv.Pair (from_mlstring_mlstring_mlstring v0) (from_ast_ast_exp v1))
  | .App v0 v1 => cv.Pair (cv.Num 6) (cv.Pair (from_ast_ast_op v0) (from_ast_ast_exp___3 v1))
  | .Log v0 v1 v2 => cv.Pair (cv.Num 7) (cv.Pair (from_ast_ast_lop v0) (cv.Pair (from_ast_ast_exp v1) (from_ast_ast_exp v2)))
  | .If v0 v1 v2 => cv.Pair (cv.Num 8) (cv.Pair (from_ast_ast_exp v0) (cv.Pair (from_ast_ast_exp v1) (from_ast_ast_exp v2)))
  | .Mat v0 v1 => cv.Pair (cv.Num 9) (cv.Pair (from_ast_ast_exp v0) (from_ast_ast_exp___1 v1))
  | .Let v0 v1 v2 => cv.Pair (cv.Num 10) (cv.Pair (from_option from_mlstring_mlstring_mlstring v0) (cv.Pair (from_ast_ast_exp v1) (from_ast_ast_exp v2)))
  | .Letrec v0 v1 => cv.Pair (cv.Num 11) (cv.Pair (from_ast_ast_exp___4 v0) (from_ast_ast_exp v1))
  | .Tannot v0 v1 => cv.Pair (cv.Num 12) (cv.Pair (from_ast_ast_exp v0) (from_ast_ast_ast_t v1))
  | .Lannot v0 v1 => cv.Pair (cv.Num 13) (cv.Pair (from_ast_ast_exp v0) (from_ast_ast_locs v1))
  | .Open v0 v1 => cv.Pair (cv.Num 14) (cv.Pair (from_list from_mlstring_mlstring_mlstring v0) (from_ast_ast_exp v1))
  | .Assert v0 v1 => cv.Pair (cv.Num 15) (cv.Pair (from_ast_ast_exp v0) (from_ast_ast_shape_assert v1))
/- HOL4: ∀x. from_ast_ast_exp___1 x = from_ast_ast_exp_UNION (INR (INL x)) -/
def from_ast_ast_exp___1 : List (pat × exp) → cv
  | [] => cv.Num 0
  | v0 :: v1 => cv.Pair (from_ast_ast_exp___2 v0) (from_ast_ast_exp___1 v1)
/- HOL4: ∀x. from_ast_ast_exp___2 x = from_ast_ast_exp_UNION (INR (INR (INL x))) -/
def from_ast_ast_exp___2 : pat × exp → cv
  | (v0, v1) => cv.Pair (from_ast_ast_pat v0) (from_ast_ast_exp v1)
/- HOL4: ∀x. from_ast_ast_exp___3 x = from_ast_ast_exp_UNION (INR (INR (INR (INL x)))) -/
def from_ast_ast_exp___3 : List exp → cv
  | [] => cv.Num 0
  | v0 :: v1 => cv.Pair (from_ast_ast_exp v0) (from_ast_ast_exp___3 v1)
/- HOL4: ∀x. from_ast_ast_exp___4 x = from_ast_ast_exp_UNION (INR (INR (INR (INR (INL x))))) -/
def from_ast_ast_exp___4 : List (mlstring × mlstring × exp) → cv
  | [] => cv.Num 0
  | v0 :: v1 => cv.Pair (from_ast_ast_exp___5 v0) (from_ast_ast_exp___4 v1)
/- HOL4: ∀x. from_ast_ast_exp___5 x = from_ast_ast_exp_UNION (INR (INR (INR (INR (INR (INL x)))))) -/
def from_ast_ast_exp___5 : mlstring × mlstring × exp → cv
  | (v0, v1) => cv.Pair (from_mlstring_mlstring_mlstring v0) (from_ast_ast_exp___6 v1)
/- HOL4: ∀x. from_ast_ast_exp___6 x = from_ast_ast_exp_UNION (INR (INR (INR (INR (INR (INR x)))))) -/
def from_ast_ast_exp___6 : mlstring × exp → cv
  | (v0, v1) => cv.Pair (from_mlstring_mlstring_mlstring v0) (from_ast_ast_exp v1)
end
/- HOL4: ∀x. from_ast_ast_exp x = from_ast_ast_exp_UNION (INL x) -/
/- HOL4: ∀x. from_ast_ast_exp___1 x = from_ast_ast_exp_UNION (INR (INL x)) -/
/- HOL4: ∀x. from_ast_ast_exp___2 x = from_ast_ast_exp_UNION (INR (INR (INL x))) -/
/- HOL4: ∀x. from_ast_ast_exp___3 x = from_ast_ast_exp_UNION (INR (INR (INR (INL x)))) -/
/- HOL4: ∀x. from_ast_ast_exp___4 x = from_ast_ast_exp_UNION (INR (INR (INR (INR (INL x))))) -/
/- HOL4: ∀x. from_ast_ast_exp___5 x = from_ast_ast_exp_UNION (INR (INR (INR (INR (INR (INL x)))))) -/
/- HOL4: ∀x. from_ast_ast_exp___6 x = from_ast_ast_exp_UNION (INR (INR (INR (INR (INR (INR x)))))) -/
def from_ast_ast_exp_UNION :
    exp ⊕ List (pat × exp) ⊕ (pat × exp) ⊕ List exp ⊕ List (mlstring × mlstring × exp) ⊕
      (mlstring × mlstring × exp) ⊕ (mlstring × exp) → cv
  | .inl x => from_ast_ast_exp x
  | .inr (.inl x) => from_ast_ast_exp___1 x
  | .inr (.inr (.inl x)) => from_ast_ast_exp___2 x
  | .inr (.inr (.inr (.inl x))) => from_ast_ast_exp___3 x
  | .inr (.inr (.inr (.inr (.inl x)))) => from_ast_ast_exp___4 x
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => from_ast_ast_exp___5 x
  | .inr (.inr (.inr (.inr (.inr (.inr x))))) => from_ast_ast_exp___6 x
mutual
/- HOL4: to_ast_exp v =
  if cv_has_shape [SOME 0] v then Raise (to_ast_exp (cv_snd v))
  else if cv_has_shape [SOME 1; NONE] v then
    Handle (to_ast_exp (cv_fst (cv_snd v))) (to_list (to_pair to_ast_pat to_ast_exp) (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 3; NONE] v then
    Con (to_option (to_namespace_id to_mlstring_mlstring to_mlstring_mlstring) (cv_fst (cv_snd v)))
      (to_list to_ast_exp (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 5; NONE] v then
    Fun (to_mlstring_mlstring (cv_fst (cv_snd v))) (to_ast_exp (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 6; NONE] v then
    App (to_ast_op (cv_fst (cv_snd v))) (to_list to_ast_exp (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 7; NONE; NONE] v then
    Log (to_ast_lop (cv_fst (cv_snd v))) (to_ast_exp (cv_fst (cv_snd (cv_snd v))))
      (to_ast_exp (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 8; NONE; NONE] v then
    If (to_ast_exp (cv_fst (cv_snd v))) (to_ast_exp (cv_fst (cv_snd (cv_snd v))))
      (to_ast_exp (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 9; NONE] v then
    Mat (to_ast_exp (cv_fst (cv_snd v))) (to_list (to_pair to_ast_pat to_ast_exp) (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 10; NONE; NONE] v then
    Let (to_option to_mlstring_mlstring (cv_fst (cv_snd v))) (to_ast_exp (cv_fst (cv_snd (cv_snd v))))
      (to_ast_exp (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 11; NONE] v then
    Letrec (to_list (to_pair to_mlstring_mlstring (to_pair to_mlstring_mlstring to_ast_exp)) (cv_fst (cv_snd v)))
      (to_ast_exp (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 12; NONE] v then Tannot (to_ast_exp (cv_fst (cv_snd v))) (to_ast_ast_t (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 13; NONE] v then Lannot (to_ast_exp (cv_fst (cv_snd v))) (to_ast_locs (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 14; NONE] v then
    Open (to_list to_mlstring_mlstring (cv_fst (cv_snd v))) (to_ast_exp (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 15; NONE] v then
    Assert (to_ast_exp (cv_fst (cv_snd v))) (to_ast_shape_assert (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 2] v then Lit (to_ast_lit (cv_snd v))
  else Var (to_namespace_id to_mlstring_mlstring to_mlstring_mlstring (cv_snd v)) -/
def to_ast_exp (v : cv) : exp :=
  if _h : cv_has_shape [some 0] v then ast.Raise (to_ast_exp (cv_snd v)) else if _h : cv_has_shape [some 1, none] v then ast.Handle (to_ast_exp (cv_fst (cv_snd v))) (to_ast_exp___1 (cv_snd (cv_snd v))) else if _h : cv_has_shape [some 3, none] v then ast.Con (to_option (to_namespace_id to_mlstring_mlstring to_mlstring_mlstring) (cv_fst (cv_snd v))) (to_ast_exp___3 (cv_snd (cv_snd v))) else if _h : cv_has_shape [some 5, none] v then ast.Fun (to_mlstring_mlstring (cv_fst (cv_snd v))) (to_ast_exp (cv_snd (cv_snd v))) else if _h : cv_has_shape [some 6, none] v then ast.App (to_ast_op (cv_fst (cv_snd v))) (to_ast_exp___3 (cv_snd (cv_snd v))) else if _h : cv_has_shape [some 7, none, none] v then ast.Log (to_ast_lop (cv_fst (cv_snd v))) (to_ast_exp (cv_fst (cv_snd (cv_snd v)))) (to_ast_exp (cv_snd (cv_snd (cv_snd v)))) else if _h : cv_has_shape [some 8, none, none] v then ast.If (to_ast_exp (cv_fst (cv_snd v))) (to_ast_exp (cv_fst (cv_snd (cv_snd v)))) (to_ast_exp (cv_snd (cv_snd (cv_snd v)))) else if _h : cv_has_shape [some 9, none] v then ast.Mat (to_ast_exp (cv_fst (cv_snd v))) (to_ast_exp___1 (cv_snd (cv_snd v))) else if _h : cv_has_shape [some 10, none, none] v then ast.Let (to_option to_mlstring_mlstring (cv_fst (cv_snd v))) (to_ast_exp (cv_fst (cv_snd (cv_snd v)))) (to_ast_exp (cv_snd (cv_snd (cv_snd v)))) else if _h : cv_has_shape [some 11, none] v then ast.Letrec (to_ast_exp___4 (cv_fst (cv_snd v))) (to_ast_exp (cv_snd (cv_snd v))) else if _h : cv_has_shape [some 12, none] v then ast.Tannot (to_ast_exp (cv_fst (cv_snd v))) (to_ast_ast_t (cv_snd (cv_snd v))) else if _h : cv_has_shape [some 13, none] v then ast.Lannot (to_ast_exp (cv_fst (cv_snd v))) (to_ast_locs (cv_snd (cv_snd v))) else if _h : cv_has_shape [some 14, none] v then ast.Open (to_list to_mlstring_mlstring (cv_fst (cv_snd v))) (to_ast_exp (cv_snd (cv_snd v))) else if _h : cv_has_shape [some 15, none] v then ast.Assert (to_ast_exp (cv_fst (cv_snd v))) (to_ast_shape_assert (cv_snd (cv_snd v))) else if _h : cv_has_shape [some 2] v then ast.Lit (to_ast_lit (cv_snd v)) else ast.Var (to_namespace_id to_mlstring_mlstring to_mlstring_mlstring (cv_snd v))
termination_by sizeOf v
decreasing_by all_goals cv_smaller
/- HOL4: ∀x. to_ast_exp___1 x = OUTL (OUTR (to_ast_exp_UNION (INR (INL x)))) -/
def to_ast_exp___1 (v : cv) : List (pat × exp) :=
  if _h : cv_has_shape [none] v then to_ast_exp___2 (cv_fst v) :: to_ast_exp___1 (cv_snd v) else []
termination_by sizeOf v
decreasing_by all_goals cv_smaller
/- HOL4: ∀x. to_ast_exp___2 x = OUTL (OUTR (OUTR (to_ast_exp_UNION (INR (INR (INL x)))))) -/
def to_ast_exp___2 (v : cv) : pat × exp :=
  if _h : cv_has_shape [none] v then (to_ast_pat (cv_fst v), to_ast_exp (cv_snd v)) else ARB
termination_by sizeOf v
decreasing_by all_goals cv_smaller
/- HOL4: ∀x. to_ast_exp___3 x = OUTL (OUTR (OUTR (OUTR (to_ast_exp_UNION (INR (INR (INR (INL x)))))))) -/
def to_ast_exp___3 (v : cv) : List exp :=
  if _h : cv_has_shape [none] v then to_ast_exp (cv_fst v) :: to_ast_exp___3 (cv_snd v) else []
termination_by sizeOf v
decreasing_by all_goals cv_smaller
/- HOL4: ∀x. to_ast_exp___4 x = OUTL (OUTR (OUTR (OUTR (OUTR (to_ast_exp_UNION (INR (INR (INR (INR (INL x)))))))))) -/
def to_ast_exp___4 (v : cv) : List (mlstring × mlstring × exp) :=
  if _h : cv_has_shape [none] v then to_ast_exp___5 (cv_fst v) :: to_ast_exp___4 (cv_snd v) else []
termination_by sizeOf v
decreasing_by all_goals cv_smaller
/- HOL4: ∀x. to_ast_exp___5 x =
      OUTL (OUTR (OUTR (OUTR (OUTR (OUTR (to_ast_exp_UNION (INR (INR (INR (INR (INR (INL x)))))))))))) -/
def to_ast_exp___5 (v : cv) : mlstring × mlstring × exp :=
  if _h : cv_has_shape [none] v then (to_mlstring_mlstring (cv_fst v), to_ast_exp___6 (cv_snd v)) else ARB
termination_by sizeOf v
decreasing_by all_goals cv_smaller
/- HOL4: ∀x. to_ast_exp___6 x =
      OUTR (OUTR (OUTR (OUTR (OUTR (OUTR (to_ast_exp_UNION (INR (INR (INR (INR (INR (INR x)))))))))))) -/
def to_ast_exp___6 (v : cv) : mlstring × exp :=
  if _h : cv_has_shape [none] v then (to_mlstring_mlstring (cv_fst v), to_ast_exp (cv_snd v)) else ARB
termination_by sizeOf v
decreasing_by all_goals cv_smaller
end
/- HOL4: ∀x. to_ast_exp x = OUTL (to_ast_exp_UNION (INL x)) -/
/- HOL4: ∀x. to_ast_exp___1 x = OUTL (OUTR (to_ast_exp_UNION (INR (INL x)))) -/
/- HOL4: ∀x. to_ast_exp___2 x = OUTL (OUTR (OUTR (to_ast_exp_UNION (INR (INR (INL x)))))) -/
/- HOL4: ∀x. to_ast_exp___3 x = OUTL (OUTR (OUTR (OUTR (to_ast_exp_UNION (INR (INR (INR (INL x)))))))) -/
/- HOL4: ∀x. to_ast_exp___4 x = OUTL (OUTR (OUTR (OUTR (OUTR (to_ast_exp_UNION (INR (INR (INR (INR (INL x)))))))))) -/
/- HOL4: ∀x. to_ast_exp___5 x =
      OUTL (OUTR (OUTR (OUTR (OUTR (OUTR (to_ast_exp_UNION (INR (INR (INR (INR (INR (INL x)))))))))))) -/
/- HOL4: ∀x. to_ast_exp___6 x =
      OUTR (OUTR (OUTR (OUTR (OUTR (OUTR (to_ast_exp_UNION (INR (INR (INR (INR (INR (INR x)))))))))))) -/
def to_ast_exp_UNION : cv ⊕ cv ⊕ cv ⊕ cv ⊕ cv ⊕ cv ⊕ cv →
    exp ⊕ List (pat × exp) ⊕ (pat × exp) ⊕ List exp ⊕ List (mlstring × mlstring × exp) ⊕
      (mlstring × mlstring × exp) ⊕ (mlstring × exp)
  | .inl x => .inl (to_ast_exp x)
  | .inr (.inl x) => .inr (.inl (to_ast_exp___1 x))
  | .inr (.inr (.inl x)) => .inr (.inr (.inl (to_ast_exp___2 x)))
  | .inr (.inr (.inr (.inl x))) => .inr (.inr (.inr (.inl (to_ast_exp___3 x))))
  | .inr (.inr (.inr (.inr (.inl x)))) => .inr (.inr (.inr (.inr (.inl (to_ast_exp___4 x)))))
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => .inr (.inr (.inr (.inr (.inr (.inl (to_ast_exp___5 x))))))
  | .inr (.inr (.inr (.inr (.inr (.inr x))))) => .inr (.inr (.inr (.inr (.inr (.inr (to_ast_exp___6 x))))))

/-! ### ast$dec -/

mutual
/- HOL4: from_ast_ast_dec (Dlet v0 v1 v2) =
  cv$Pair (cv$Num 0) (cv$Pair (from_ast_ast_locs v0) (cv$Pair (from_ast_ast_pat v1) (from_ast_ast_exp v2))) ∧
  from_ast_ast_dec (Dletrec v0 v1) =
  cv$Pair (cv$Num 1)
    (cv$Pair (from_ast_ast_locs v0)
       (from_list
          (from_pair from_mlstring_mlstring_mlstring (from_pair from_mlstring_mlstring_mlstring from_ast_ast_exp)) v1)) ∧
  from_ast_ast_dec (Dtype v0 v1) =
  cv$Pair (cv$Num 2)
    (cv$Pair (from_ast_ast_locs v0)
       (from_list
          (from_pair (from_list from_mlstring_mlstring_mlstring)
             (from_pair from_mlstring_mlstring_mlstring
                (from_list (from_pair from_mlstring_mlstring_mlstring (from_list from_ast_ast_ast_t))))) v1)) ∧
  from_ast_ast_dec (Dtabbrev v0 v1 v2 v3) =
  cv$Pair (cv$Num 3)
    (cv$Pair (from_ast_ast_locs v0)
       (cv$Pair (from_list from_mlstring_mlstring_mlstring v1)
          (cv$Pair (from_mlstring_mlstring_mlstring v2) (from_ast_ast_ast_t v3)))) ∧
  from_ast_ast_dec (Dexn v0 v1 v2) =
  cv$Pair (cv$Num 4)
    (cv$Pair (from_ast_ast_locs v0) (cv$Pair (from_mlstring_mlstring_mlstring v1) (from_list from_ast_ast_ast_t v2))) ∧
  from_ast_ast_dec (Dmod v0 v1) =
  cv$Pair (cv$Num 5) (cv$Pair (from_mlstring_mlstring_mlstring v0) (from_list from_ast_ast_dec v1)) ∧
  from_ast_ast_dec (Dlocal v0 v1) =
  cv$Pair (cv$Num 6) (cv$Pair (from_list from_ast_ast_dec v0) (from_list from_ast_ast_dec v1)) ∧
  from_ast_ast_dec (Denv v0) = cv$Pair (cv$Num 7) (from_mlstring_mlstring_mlstring v0) ∧
  from_ast_ast_dec (Dopen v0 v1) =
  cv$Pair (cv$Num 8) (cv$Pair (from_ast_ast_locs v0) (from_list from_mlstring_mlstring_mlstring v1)) -/
def from_ast_ast_dec : dec → cv
  | .Dlet v0 v1 v2 => cv.Pair (cv.Num 0) (cv.Pair (from_ast_ast_locs v0) (cv.Pair (from_ast_ast_pat v1) (from_ast_ast_exp v2)))
  | .Dletrec v0 v1 => cv.Pair (cv.Num 1) (cv.Pair (from_ast_ast_locs v0) (from_list (from_pair from_mlstring_mlstring_mlstring (from_pair from_mlstring_mlstring_mlstring from_ast_ast_exp)) v1))
  | .Dtype v0 v1 => cv.Pair (cv.Num 2) (cv.Pair (from_ast_ast_locs v0) (from_list (from_pair (from_list from_mlstring_mlstring_mlstring) (from_pair from_mlstring_mlstring_mlstring (from_list (from_pair from_mlstring_mlstring_mlstring (from_list from_ast_ast_ast_t))))) v1))
  | .Dtabbrev v0 v1 v2 v3 => cv.Pair (cv.Num 3) (cv.Pair (from_ast_ast_locs v0) (cv.Pair (from_list from_mlstring_mlstring_mlstring v1) (cv.Pair (from_mlstring_mlstring_mlstring v2) (from_ast_ast_ast_t v3))))
  | .Dexn v0 v1 v2 => cv.Pair (cv.Num 4) (cv.Pair (from_ast_ast_locs v0) (cv.Pair (from_mlstring_mlstring_mlstring v1) (from_list from_ast_ast_ast_t v2)))
  | .Dmod v0 v1 => cv.Pair (cv.Num 5) (cv.Pair (from_mlstring_mlstring_mlstring v0) (from_ast_ast_dec___1 v1))
  | .Dlocal v0 v1 => cv.Pair (cv.Num 6) (cv.Pair (from_ast_ast_dec___1 v0) (from_ast_ast_dec___1 v1))
  | .Denv v0 => cv.Pair (cv.Num 7) (from_mlstring_mlstring_mlstring v0)
  | .Dopen v0 v1 => cv.Pair (cv.Num 8) (cv.Pair (from_ast_ast_locs v0) (from_list from_mlstring_mlstring_mlstring v1))
/- HOL4: ∀x. from_ast_ast_dec___1 x = from_ast_ast_dec_UNION (INR x) -/
def from_ast_ast_dec___1 : List dec → cv
  | [] => cv.Num 0
  | v0 :: v1 => cv.Pair (from_ast_ast_dec v0) (from_ast_ast_dec___1 v1)
end
/- HOL4: ∀x. from_ast_ast_dec x = from_ast_ast_dec_UNION (INL x) -/
/- HOL4: ∀x. from_ast_ast_dec___1 x = from_ast_ast_dec_UNION (INR x) -/
def from_ast_ast_dec_UNION : dec ⊕ List dec → cv
  | .inl x => from_ast_ast_dec x
  | .inr x => from_ast_ast_dec___1 x
mutual
/- HOL4: to_ast_dec v =
  if cv_has_shape [SOME 5; NONE] v then
    Dmod (to_mlstring_mlstring (cv_fst (cv_snd v))) (to_list to_ast_dec (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 6; NONE] v then
    Dlocal (to_list to_ast_dec (cv_fst (cv_snd v))) (to_list to_ast_dec (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 0; NONE; NONE] v then
    Dlet (to_ast_locs (cv_fst (cv_snd v))) (to_ast_pat (cv_fst (cv_snd (cv_snd v))))
      (to_ast_exp (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 1; NONE] v then
    Dletrec (to_ast_locs (cv_fst (cv_snd v)))
      (to_list (to_pair to_mlstring_mlstring (to_pair to_mlstring_mlstring to_ast_exp)) (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 2; NONE] v then
    Dtype (to_ast_locs (cv_fst (cv_snd v)))
      (to_list
         (to_pair (to_list to_mlstring_mlstring)
            (to_pair to_mlstring_mlstring (to_list (to_pair to_mlstring_mlstring (to_list to_ast_ast_t)))))
         (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 3; NONE; NONE; NONE] v then
    Dtabbrev (to_ast_locs (cv_fst (cv_snd v))) (to_list to_mlstring_mlstring (cv_fst (cv_snd (cv_snd v))))
      (to_mlstring_mlstring (cv_fst (cv_snd (cv_snd (cv_snd v))))) (to_ast_ast_t (cv_snd (cv_snd (cv_snd (cv_snd v)))))
  else if cv_has_shape [SOME 4; NONE; NONE] v then
    Dexn (to_ast_locs (cv_fst (cv_snd v))) (to_mlstring_mlstring (cv_fst (cv_snd (cv_snd v))))
      (to_list to_ast_ast_t (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 7] v then Denv (to_mlstring_mlstring (cv_snd v))
  else Dopen (to_ast_locs (cv_fst (cv_snd v))) (to_list to_mlstring_mlstring (cv_snd (cv_snd v))) -/
def to_ast_dec (v : cv) : dec :=
  if _h : cv_has_shape [some 5, none] v then ast.Dmod (to_mlstring_mlstring (cv_fst (cv_snd v))) (to_ast_dec___1 (cv_snd (cv_snd v))) else if _h : cv_has_shape [some 6, none] v then ast.Dlocal (to_ast_dec___1 (cv_fst (cv_snd v))) (to_ast_dec___1 (cv_snd (cv_snd v))) else if _h : cv_has_shape [some 0, none, none] v then ast.Dlet (to_ast_locs (cv_fst (cv_snd v))) (to_ast_pat (cv_fst (cv_snd (cv_snd v)))) (to_ast_exp (cv_snd (cv_snd (cv_snd v)))) else if _h : cv_has_shape [some 1, none] v then ast.Dletrec (to_ast_locs (cv_fst (cv_snd v))) (to_list (to_pair to_mlstring_mlstring (to_pair to_mlstring_mlstring to_ast_exp)) (cv_snd (cv_snd v))) else if _h : cv_has_shape [some 2, none] v then ast.Dtype (to_ast_locs (cv_fst (cv_snd v))) (to_list (to_pair (to_list to_mlstring_mlstring) (to_pair to_mlstring_mlstring (to_list (to_pair to_mlstring_mlstring (to_list to_ast_ast_t))))) (cv_snd (cv_snd v))) else if _h : cv_has_shape [some 3, none, none, none] v then ast.Dtabbrev (to_ast_locs (cv_fst (cv_snd v))) (to_list to_mlstring_mlstring (cv_fst (cv_snd (cv_snd v)))) (to_mlstring_mlstring (cv_fst (cv_snd (cv_snd (cv_snd v))))) (to_ast_ast_t (cv_snd (cv_snd (cv_snd (cv_snd v))))) else if _h : cv_has_shape [some 4, none, none] v then ast.Dexn (to_ast_locs (cv_fst (cv_snd v))) (to_mlstring_mlstring (cv_fst (cv_snd (cv_snd v)))) (to_list to_ast_ast_t (cv_snd (cv_snd (cv_snd v)))) else if _h : cv_has_shape [some 7] v then ast.Denv (to_mlstring_mlstring (cv_snd v)) else ast.Dopen (to_ast_locs (cv_fst (cv_snd v))) (to_list to_mlstring_mlstring (cv_snd (cv_snd v)))
termination_by sizeOf v
decreasing_by all_goals cv_smaller
/- HOL4: ∀x. to_ast_dec___1 x = OUTR (to_ast_dec_UNION (INR x)) -/
def to_ast_dec___1 (v : cv) : List dec :=
  if _h : cv_has_shape [none] v then to_ast_dec (cv_fst v) :: to_ast_dec___1 (cv_snd v) else []
termination_by sizeOf v
decreasing_by all_goals cv_smaller
end
/- HOL4: ∀x. to_ast_dec x = OUTL (to_ast_dec_UNION (INL x)) -/
/- HOL4: ∀x. to_ast_dec___1 x = OUTR (to_ast_dec_UNION (INR x)) -/
def to_ast_dec_UNION : cv ⊕ cv → dec ⊕ List dec
  | .inl x => .inl (to_ast_dec x)
  | .inr x => .inr (to_ast_dec___1 x)

end source_cv

