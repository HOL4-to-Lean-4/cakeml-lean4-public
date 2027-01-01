import CakeML.Prelude.M23Library
import CakeML.Compiler.Dafny.ResultMonadDefs
import CakeML.Compiler.Dafny.DafnyAst
import CakeML.Basis.Pure.Mlint
import CakeML.Basis.Pure.Mlsexp
import CakeML.Basis.Pure.Mlstring

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace sexp_to_dafny
open HOL
open dafny_ast (bin_op exp lhs_exp member_decl program rhs_exp statement type un_op)
open mlint (fromString num_to_str)
open mlsexp (Atom Expr sexp)
open mlstring (concat implode mlstring strcat)
open result_monad (bind extend_path prefix_error result_mmap)

/- HOL4: to_mlstring (Atom s) = INR s ∧ to_mlstring (Expr v1) = INL «to_mlstring: Was not Atom» -/
def to_mlstring : sexp → mlstring ⊕ mlstring
  | Atom s => Sum.inr s
  | Expr v1 => Sum.inl (implode (lit "to_mlstring: Was not Atom"))

/- HOL4: to_bool (Atom s) = (if s = «True» then INR T else if s = «False» then INR F else INL «to_bool: Not a bool») ∧
  to_bool (Expr v1) = INL «to_bool: Was not Atom» -/
def to_bool : sexp → mlstring ⊕ Prop
  | Atom s =>
    if s = implode (lit "True") then Sum.inr True
    else if s = implode (lit "False") then Sum.inr False else Sum.inl (implode (lit "to_bool: Not a bool"))
  | Expr v1 => Sum.inl (implode (lit "to_bool: Was not Atom"))

/- HOL4: to_int (Atom s) = (case fromString s of NONE => INL «to_int: fromString failed» | SOME i => INR i) ∧
  to_int (Expr v1) = INL «to_int: Was not Atom» -/
def to_int : sexp → mlstring ⊕ Int
  | Atom s =>
    match fromString s with
    | none => Sum.inl (implode (lit "to_int: fromString failed"))
    | some i => Sum.inr i
  | Expr v1 => Sum.inl (implode (lit "to_int: Was not Atom"))

/- HOL4: dest_expr (Expr ses) = INR ses ∧ dest_expr (Atom v) = INL «dest_expr: Was not Expr» -/
def dest_expr : sexp → mlstring ⊕ List sexp
  | Expr ses => Sum.inr ses
  | Atom v => Sum.inl (implode (lit "dest_expr: Was not Expr"))

/- HOL4: split (Expr (Atom s::rest)) = INR (s,rest) ∧ split (Atom v) = INL «split: Did not match pattern» ∧
  split (Expr []) = INL «split: Did not match pattern» ∧ split (Expr (Expr v9::v5)) = INL «split: Did not match pattern» -/
def split : sexp → mlstring ⊕ mlstring × List sexp
  | Expr (Atom s :: rest) => Sum.inr (s, rest)
  | Atom v => Sum.inl (implode (lit "split: Did not match pattern"))
  | Expr [] => Sum.inl (implode (lit "split: Did not match pattern"))
  | Expr (Expr v9 :: v5) => Sum.inl (implode (lit "split: Did not match pattern"))

/- HOL4: ∀expect xs.
    dest_fail expect xs =
    (let
       expect_len = toString expect;
       receive_len = toString (LENGTH xs)
     in
       INL (concat [«dest»; expect_len; «: Expected length »; expect_len; «, received length »; receive_len])) -/
def dest_fail {α β : Type} (expect : Nat) (xs : List β) : mlstring ⊕ α :=
  let expect_len := num_to_str expect;
  let receive_len := num_to_str (LENGTH xs);
  Sum.inl
    (concat
      [implode (lit "dest"), expect_len, implode (lit ": Expected length "), expect_len,
        implode (lit ", received length "), receive_len])

/- HOL4: dest0 [] = INR () ∧ dest0 (v::v1) = dest_fail 0 (v::v1) -/
def dest0 {α : Type} : List α → mlstring ⊕ Unit
  | [] => Sum.inr ()
  | v :: v1 => dest_fail 0 (v :: v1)

/- HOL4: dest1 [x] = INR x ∧ dest1 [] = dest_fail 1 [] ∧ dest1 (v::v4::v5) = dest_fail 1 (v::v4::v5) -/
def dest1 {α : Type} : List α → mlstring ⊕ α
  | [x] => Sum.inr x
  | [] => dest_fail 1 ([] : List α)
  | v :: v4 :: v5 => dest_fail 1 (v :: v4 :: v5)

/- HOL4: dest2 [x₁; x₂] = INR (x₁,x₂) ∧ dest2 [] = dest_fail 2 [] ∧ dest2 [v] = dest_fail 2 [v] ∧
  dest2 (v::v4::v8::v9) = dest_fail 2 (v::v4::v8::v9) -/
def dest2 {α : Type} : List α → mlstring ⊕ α × α
  | [x₁, x₂] => Sum.inr (x₁, x₂)
  | [] => dest_fail 2 ([] : List α)
  | [v] => dest_fail 2 [v]
  | v :: v4 :: v8 :: v9 => dest_fail 2 (v :: v4 :: v8 :: v9)

/- HOL4: dest3 [x₁; x₂; x₃] = INR (x₁,x₂,x₃) ∧ dest3 [] = dest_fail 3 [] ∧ dest3 [v] = dest_fail 3 [v] ∧
  dest3 [v; v4] = dest_fail 3 [v; v4] ∧ dest3 (v::v4::v8::v12::v13) = dest_fail 3 (v::v4::v8::v12::v13) -/
def dest3 {α : Type} : List α → mlstring ⊕ α × α × α
  | [x₁, x₂, x₃] => Sum.inr (x₁, x₂, x₃)
  | [] => dest_fail 3 ([] : List α)
  | [v] => dest_fail 3 [v]
  | [v, v4] => dest_fail 3 [v, v4]
  | v :: v4 :: v8 :: v12 :: v13 => dest_fail 3 (v :: v4 :: v8 :: v12 :: v13)

/- HOL4: dest5 [x₁; x₂; x₃; x₄; x₅] = INR (x₁,x₂,x₃,x₄,x₅) ∧ dest5 [] = dest_fail 5 [] ∧ dest5 [v] = dest_fail 5 [v] ∧
  dest5 [v; v4] = dest_fail 5 [v; v4] ∧ dest5 [v; v4; v8] = dest_fail 5 [v; v4; v8] ∧
  dest5 [v; v4; v8; v12] = dest_fail 5 [v; v4; v8; v12] ∧
  dest5 (v::v4::v8::v12::v16::v20::v21) = dest_fail 5 (v::v4::v8::v12::v16::v20::v21) -/
def dest5 {α : Type} : List α → mlstring ⊕ α × α × α × α × α
  | [x₁, x₂, x₃, x₄, x₅] => Sum.inr (x₁, x₂, x₃, x₄, x₅)
  | [] => dest_fail 5 ([] : List α)
  | [v] => dest_fail 5 [v]
  | [v, v4] => dest_fail 5 [v, v4]
  | [v, v4, v8] => dest_fail 5 [v, v4, v8]
  | [v, v4, v8, v12] => dest_fail 5 [v, v4, v8, v12]
  | v :: v4 :: v8 :: v12 :: v16 :: v20 :: v21 => dest_fail 5 (v :: v4 :: v8 :: v12 :: v16 :: v20 :: v21)

/- HOL4: dest7 [x₁; x₂; x₃; x₄; x₅; x₆; x₇] = INR (x₁,x₂,x₃,x₄,x₅,x₆,x₇) ∧ dest7 [] = dest_fail 7 [] ∧
  dest7 [v] = dest_fail 7 [v] ∧ dest7 [v; v4] = dest_fail 7 [v; v4] ∧ dest7 [v; v4; v8] = dest_fail 7 [v; v4; v8] ∧
  dest7 [v; v4; v8; v12] = dest_fail 7 [v; v4; v8; v12] ∧
  dest7 [v; v4; v8; v12; v16] = dest_fail 7 [v; v4; v8; v12; v16] ∧
  dest7 [v; v4; v8; v12; v16; v20] = dest_fail 7 [v; v4; v8; v12; v16; v20] ∧
  dest7 (v::v4::v8::v12::v16::v20::v24::v28::v29) = dest_fail 7 (v::v4::v8::v12::v16::v20::v24::v28::v29) -/
def dest7 {α : Type} : List α → mlstring ⊕ α × α × α × α × α × α × α
  | [x₁, x₂, x₃, x₄, x₅, x₆, x₇] => Sum.inr (x₁, x₂, x₃, x₄, x₅, x₆, x₇)
  | [] => dest_fail 7 ([] : List α)
  | [v] => dest_fail 7 [v]
  | [v, v4] => dest_fail 7 [v, v4]
  | [v, v4, v8] => dest_fail 7 [v, v4, v8]
  | [v, v4, v8, v12] => dest_fail 7 [v, v4, v8, v12]
  | [v, v4, v8, v12, v16] => dest_fail 7 [v, v4, v8, v12, v16]
  | [v, v4, v8, v12, v16, v20] => dest_fail 7 [v, v4, v8, v12, v16, v20]
  | v :: v4 :: v8 :: v12 :: v16 :: v20 :: v24 :: v28 :: v29 =>
    dest_fail 7 (v :: v4 :: v8 :: v12 :: v16 :: v20 :: v24 :: v28 :: v29)

/- HOL4: dest9 [x₁; x₂; x₃; x₄; x₅; x₆; x₇; x₈; x₉] = INR (x₁,x₂,x₃,x₄,x₅,x₆,x₇,x₈,x₉) ∧ dest9 [] = dest_fail 9 [] ∧
  dest9 [v] = dest_fail 9 [v] ∧ dest9 [v; v4] = dest_fail 9 [v; v4] ∧ dest9 [v; v4; v8] = dest_fail 9 [v; v4; v8] ∧
  dest9 [v; v4; v8; v12] = dest_fail 9 [v; v4; v8; v12] ∧
  dest9 [v; v4; v8; v12; v16] = dest_fail 9 [v; v4; v8; v12; v16] ∧
  dest9 [v; v4; v8; v12; v16; v20] = dest_fail 9 [v; v4; v8; v12; v16; v20] ∧
  dest9 [v; v4; v8; v12; v16; v20; v24] = dest_fail 9 [v; v4; v8; v12; v16; v20; v24] ∧
  dest9 [v; v4; v8; v12; v16; v20; v24; v28] = dest_fail 9 [v; v4; v8; v12; v16; v20; v24; v28] ∧
  dest9 (v::v4::v8::v12::v16::v20::v24::v28::v32::v36::v37) =
  dest_fail 9 (v::v4::v8::v12::v16::v20::v24::v28::v32::v36::v37) -/
def dest9 {α : Type} : List α → mlstring ⊕ α × α × α × α × α × α × α × α × α
  | [x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉] => Sum.inr (x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉)
  | [] => dest_fail 9 ([] : List α)
  | [v] => dest_fail 9 [v]
  | [v, v4] => dest_fail 9 [v, v4]
  | [v, v4, v8] => dest_fail 9 [v, v4, v8]
  | [v, v4, v8, v12] => dest_fail 9 [v, v4, v8, v12]
  | [v, v4, v8, v12, v16] => dest_fail 9 [v, v4, v8, v12, v16]
  | [v, v4, v8, v12, v16, v20] => dest_fail 9 [v, v4, v8, v12, v16, v20]
  | [v, v4, v8, v12, v16, v20, v24] => dest_fail 9 [v, v4, v8, v12, v16, v20, v24]
  | [v, v4, v8, v12, v16, v20, v24, v28] => dest_fail 9 [v, v4, v8, v12, v16, v20, v24, v28]
  | v :: v4 :: v8 :: v12 :: v16 :: v20 :: v24 :: v28 :: v32 :: v36 :: v37 =>
    dest_fail 9 (v :: v4 :: v8 :: v12 :: v16 :: v20 :: v24 :: v28 :: v32 :: v36 :: v37)

/- HOL4: ∀here. bad_con here = INL (here ^ « Unexpected constructor») -/
def bad_con {α : Type} (here : mlstring) : mlstring ⊕ α :=
  Sum.inl (strcat here (implode (lit " Unexpected constructor")))

/- HOL4: ∀se.
    to_type se =
    (let
       here = extend_path «» «to_type»
     in
       case split se of
         INL err => INL (here ^ err)
       | INR (cns,args) =>
         (let
            here' = extend_path here cns
          in
            if cns = «BoolT» then do _0 <- prefix_error here' (dest0 args); INR BoolT od
            else if cns = «IntT» then do _1 <- prefix_error here' (dest0 args); INR IntT od
            else if cns = «StrT» then do _2 <- prefix_error here' (dest0 args); INR StrT od
            else if cns = «ArrT» then
              case dest1 args of INL err => INL (here' ^ err) | INR t => do t <- to_type t; INR (ArrT t) od
            else bad_con here')) -/
@[wf_preprocess] theorem Aux.sm_split {γ : Type} (x : mlstring ⊕ mlstring × List sexp) (f : mlstring → γ) (g : mlstring × List sexp → γ) :
    (match x with | .inl a => f a | .inr b => g b) = (match h : x with | .inl a => f a | .inr b => g b) := by
  cases x <;> rfl
@[wf_preprocess] theorem Aux.sm_one {γ : Type} (x : mlstring ⊕ sexp) (f : mlstring → γ) (g : sexp → γ) :
    (match x with | .inl a => f a | .inr b => g b) = (match h : x with | .inl a => f a | .inr b => g b) := by
  cases x <;> rfl
@[wf_preprocess] theorem Aux.pm_split {γ : Type} (v : mlstring × List sexp) (f : mlstring → List sexp → γ) : (match v with | (a, b) => f a b) = f v.1 v.2 := rfl
theorem Aux.psz {α β : Type} [SizeOf α] [SizeOf β] (p : α × β) : sizeOf p = 1 + sizeOf p.1 + sizeOf p.2 := by cases p; rfl
theorem Aux.split_lt {se : sexp} {b : mlstring × List sexp} (h : split se = Sum.inr b) : sizeOf b.2 < sizeOf se := by
  unfold split at h; split at h <;> cases h; simp; omega
theorem Aux.dest1_lt {l : List sexp} {v : sexp} (h : dest1 l = Sum.inr v) : sizeOf v < sizeOf l := by
  unfold dest1 at h; split at h <;> first | (cases h; simp; omega) | (simp [dest_fail] at h)
def to_type : sexp → mlstring ⊕ type
  | se =>
    let here := extend_path (implode []) (implode (lit "to_type"));
    match split se with
    | .inl err => Sum.inl (strcat here err)
    | .inr v1 =>
      match v1 with
      | (cns, args) =>
        let here' := extend_path here cns;
        if cns = implode (lit "BoolT") then
          result_monad.bind (prefix_error here' (dest0 args)) fun _0 => Sum.inr type.BoolT
        else
          if cns = implode (lit "IntT") then
            result_monad.bind (prefix_error here' (dest0 args)) fun _1 => Sum.inr type.IntT
          else
            if cns = implode (lit "StrT") then
              result_monad.bind (prefix_error here' (dest0 args)) fun _2 => Sum.inr type.StrT
            else
              if cns = implode (lit "ArrT") then
                match dest1 args with
                | .inl err => Sum.inl (strcat here' err)
                | .inr t => result_monad.bind (to_type t) fun t => Sum.inr (type.ArrT t)
              else bad_con here'
  termination_by se => sizeOf se
  decreasing_by
    all_goals
      try dsimp +zetaDelta only at *
      try have := Aux.split_lt (by assumption)
      try have := Aux.dest1_lt (by assumption)
      try simp only [Aux.psz, List.cons.sizeOf_spec] at *
      omega

/- HOL4: ∀se.
    to_mlstring_type_tup se =
    (let
       here = extend_path «» «to_mlstring_type_tup»
     in
       do
         tup <- prefix_error here (dest_expr se);
         (s,t) <- prefix_error here (dest2 tup);
         s <- prefix_error here (to_mlstring s);
         t <- prefix_error here (to_type t);
         INR (s,t)
       od) -/
def to_mlstring_type_tup (se : sexp) : mlstring ⊕ mlstring × type :=
  let here := extend_path (implode []) (implode (lit "to_mlstring_type_tup"));
  result_monad.bind (prefix_error here (dest_expr se)) fun tup =>
    result_monad.bind (prefix_error here (dest2 tup)) fun (s, t) =>
      result_monad.bind (prefix_error here (to_mlstring s)) fun s =>
        result_monad.bind (prefix_error here (to_type t)) fun t => Sum.inr (s, t)

/- HOL4: ∀se.
    to_mlstring_type_tup_lst se =
    (let
       here = extend_path «» «to_mlstring_type_tup_lst»
     in
       do lst <- prefix_error here (dest_expr se); prefix_error here (result_mmap to_mlstring_type_tup lst) od) -/
def to_mlstring_type_tup_lst (se : sexp) : mlstring ⊕ List (mlstring × type) :=
  let here := extend_path (implode []) (implode (lit "to_mlstring_type_tup_lst"));
  result_monad.bind (prefix_error here (dest_expr se)) fun lst =>
    prefix_error here (result_mmap to_mlstring_type_tup lst)

/- HOL4: ∀se.
    to_un_op se =
    (let
       here = extend_path «» «to_un_op»
     in
       do
         (cns,args) <- prefix_error here (split se);
         here <<- extend_path here cns;
         if cns = «Not» then do _0 <- prefix_error here (dest0 args); INR Not od else bad_con here
       od) -/
def to_un_op (se : sexp) : mlstring ⊕ un_op :=
  let here := extend_path (implode []) (implode (lit "to_un_op"));
  result_monad.bind (prefix_error here (split se)) fun (cns, args) =>
    let here := extend_path here cns;
    if cns = implode (lit "Not") then result_monad.bind (prefix_error here (dest0 args)) fun _0 => Sum.inr un_op.Not
    else bad_con here

/- HOL4: ∀se.
    to_bin_op se =
    (let
       here = extend_path «» «to_bin_op»
     in
       do
         (cns,args) <- prefix_error here (split se);
         here <<- extend_path here cns;
         if cns = «Lt» then do _0 <- prefix_error here (dest0 args); INR Lt od
         else if cns = «Le» then do _1 <- prefix_error here (dest0 args); INR Le od
         else if cns = «Ge» then do _2 <- prefix_error here (dest0 args); INR Ge od
         else if cns = «Eq» then do _3 <- prefix_error here (dest0 args); INR Eq od
         else if cns = «Neq» then do _4 <- prefix_error here (dest0 args); INR Neq od
         else if cns = «Sub» then do _5 <- prefix_error here (dest0 args); INR Sub od
         else if cns = «Add» then do _6 <- prefix_error here (dest0 args); INR Add od
         else if cns = «Mul» then do _7 <- prefix_error here (dest0 args); INR Mul od
         else if cns = «And» then do _8 <- prefix_error here (dest0 args); INR And od
         else if cns = «Or» then do _9 <- prefix_error here (dest0 args); INR Or od
         else if cns = «Imp» then do _10 <- prefix_error here (dest0 args); INR Imp od
         else if cns = «Div» then do _11 <- prefix_error here (dest0 args); INR Div od
         else if cns = «Mod» then do _12 <- prefix_error here (dest0 args); INR Mod od
         else bad_con here
       od) -/
def to_bin_op (se : sexp) : mlstring ⊕ bin_op :=
  let here := extend_path (implode []) (implode (lit "to_bin_op"));
  result_monad.bind (prefix_error here (split se)) fun (cns, args) =>
    let here := extend_path here cns;
    if cns = implode (lit "Lt") then result_monad.bind (prefix_error here (dest0 args)) fun _0 => Sum.inr bin_op.Lt
    else
      if cns = implode (lit "Le") then result_monad.bind (prefix_error here (dest0 args)) fun _1 => Sum.inr bin_op.Le
      else
        if cns = implode (lit "Ge") then result_monad.bind (prefix_error here (dest0 args)) fun _2 => Sum.inr bin_op.Ge
        else
          if cns = implode (lit "Eq") then
            result_monad.bind (prefix_error here (dest0 args)) fun _3 => Sum.inr bin_op.Eq
          else
            if cns = implode (lit "Neq") then
              result_monad.bind (prefix_error here (dest0 args)) fun _4 => Sum.inr bin_op.Neq
            else
              if cns = implode (lit "Sub") then
                result_monad.bind (prefix_error here (dest0 args)) fun _5 => Sum.inr bin_op.Sub
              else
                if cns = implode (lit "Add") then
                  result_monad.bind (prefix_error here (dest0 args)) fun _6 => Sum.inr bin_op.Add
                else
                  if cns = implode (lit "Mul") then
                    result_monad.bind (prefix_error here (dest0 args)) fun _7 => Sum.inr bin_op.Mul
                  else
                    if cns = implode (lit "And") then
                      result_monad.bind (prefix_error here (dest0 args)) fun _8 => Sum.inr bin_op.And
                    else
                      if cns = implode (lit "Or") then
                        result_monad.bind (prefix_error here (dest0 args)) fun _9 => Sum.inr bin_op.Or
                      else
                        if cns = implode (lit "Imp") then
                          result_monad.bind (prefix_error here (dest0 args)) fun _10 => Sum.inr bin_op.Imp
                        else
                          if cns = implode (lit "Div") then
                            result_monad.bind (prefix_error here (dest0 args)) fun _11 => Sum.inr bin_op.Div
                          else
                            if cns = implode (lit "Mod") then
                              result_monad.bind (prefix_error here (dest0 args)) fun _12 => Sum.inr bin_op.Mod
                            else bad_con here

/- HOL4: ∀se.
    to_lit se =
    (let
       here = extend_path «» «to_lit»
     in
       do
         (cns,args) <- prefix_error here (split se);
         here <<- extend_path here cns;
         if cns = «BoolL» then
           do b <- prefix_error here (dest1 args); b <- prefix_error here (to_bool b); INR (BoolL b) od
         else if cns = «IntL» then
           do i <- prefix_error here (dest1 args); i <- prefix_error here (to_int i); INR (IntL i) od
         else if cns = «StrL» then
           do s <- prefix_error here (dest1 args); s <- prefix_error here (to_mlstring s); INR (StrL s) od
         else bad_con here
       od) -/
def to_lit (se : sexp) : mlstring ⊕ dafny_ast.lit :=
  let here := extend_path (implode []) (implode (lit "to_lit"));
  result_monad.bind (prefix_error here (split se)) fun (cns, args) =>
    let here := extend_path here cns;
    if cns = implode (lit "BoolL") then
      result_monad.bind (prefix_error here (dest1 args)) fun b =>
        result_monad.bind (prefix_error here (to_bool b)) fun b => Sum.inr (dafny_ast.lit.BoolL b)
    else
      if cns = implode (lit "IntL") then
        result_monad.bind (prefix_error here (dest1 args)) fun i =>
          result_monad.bind (prefix_error here (to_int i)) fun i => Sum.inr (dafny_ast.lit.IntL i)
      else
        if cns = implode (lit "StrL") then
          result_monad.bind (prefix_error here (dest1 args)) fun s =>
            result_monad.bind (prefix_error here (to_mlstring s)) fun s => Sum.inr (dafny_ast.lit.StrL s)
        else bad_con here

/- HOL4: (∀se.
     to_exp se =
     (let
        here = extend_path «» «to_exp»
      in
        case split se of
          INL err => INL (here ^ err)
        | INR (cns,args) =>
          (let
             here' = extend_path here cns
           in
             if cns = «Lit» then
               do l <- prefix_error here' (dest1 args); l <- prefix_error here' (to_lit l); INR (Lit l) od
             else if cns = «Var» then
               do s <- prefix_error here' (dest1 args); s <- prefix_error here' (to_mlstring s); INR (Var s) od
             else if cns = «Exp_If» then
               case dest3 args of
                 INL err => INL (here' ^ err)
               | INR (tst,thn,els) =>
                 do
                   tst <- prefix_error here' (to_exp tst);
                   thn <- prefix_error here' (to_exp thn);
                   els <- prefix_error here' (to_exp els);
                   INR (If tst thn els)
                 od
             else if cns = «UnOp» then
               case dest2 args of
                 INL err => INL (here' ^ err)
               | INR (uop,e) =>
                 do uop <- prefix_error here' (to_un_op uop); e <- prefix_error here' (to_exp e); INR (UnOp uop e) od
             else if cns = «BinOp» then
               case dest3 args of
                 INL err => INL (here' ^ err)
               | INR (bop,e₀,e₁) =>
                 do
                   e₀ <- prefix_error here' (to_exp e₀);
                   e₁ <- prefix_error here' (to_exp e₁);
                   bop <- prefix_error here' (to_bin_op bop);
                   INR (BinOp bop e₀ e₁)
                 od
             else if cns = «ArrLen» then
               case dest1 args of
                 INL err => INL (here' ^ err)
               | INR e => do e <- prefix_error here' (to_exp e); INR (ArrLen e) od
             else if cns = «ArrSel» then
               case dest2 args of
                 INL err => INL (here' ^ err)
               | INR (arr,idx) =>
                 do
                   arr <- prefix_error here' (to_exp arr);
                   idx <- prefix_error here' (to_exp idx);
                   INR (ArrSel arr idx)
                 od
             else if cns = «FunCall» then
               case dest2 args of
                 INL err => INL (here' ^ err)
               | INR (s,es) =>
                 case dest_expr es of
                   INL err => INL (here' ^ err)
                 | INR es' =>
                   do
                     es <- prefix_error here' (map_to_exp es');
                     s <- prefix_error here' (to_mlstring s);
                     INR (FunCall s es)
                   od
             else if cns = «Forall» then
               case dest2 args of
                 INL err => INL (here' ^ err)
               | INR (bound_var,term) =>
                 do
                   bound_var <- prefix_error here' (to_mlstring_type_tup bound_var);
                   term <- prefix_error here' (to_exp term);
                   INR (Forall bound_var term)
                 od
             else if cns = «OldHeap» then
               case dest1 args of
                 INL err => INL (here' ^ err)
               | INR old_e => do old_e <- prefix_error here' (to_exp old_e); INR (OldHeap old_e) od
             else bad_con here'))) ∧ map_to_exp [] = INR [] ∧
  ∀es e. map_to_exp (e::es) = do e' <- to_exp e; es <- map_to_exp es; INR (e'::es) od -/
@[wf_preprocess] theorem Aux.sm_two {γ : Type} (x : mlstring ⊕ (sexp × sexp)) (f : mlstring → γ) (g : (sexp × sexp) → γ) :
    (match x with | .inl a => f a | .inr b => g b) = (match h : x with | .inl a => f a | .inr b => g b) := by
  cases x <;> rfl
@[wf_preprocess] theorem Aux.sm_three {γ : Type} (x : mlstring ⊕ (sexp × sexp × sexp)) (f : mlstring → γ) (g : (sexp × sexp × sexp) → γ) :
    (match x with | .inl a => f a | .inr b => g b) = (match h : x with | .inl a => f a | .inr b => g b) := by
  cases x <;> rfl
@[wf_preprocess] theorem Aux.sm_list {γ : Type} (x : mlstring ⊕ List sexp) (f : mlstring → γ) (g : List sexp → γ) :
    (match x with | .inl a => f a | .inr b => g b) = (match h : x with | .inl a => f a | .inr b => g b) := by
  cases x <;> rfl
@[wf_preprocess] theorem Aux.pm_two {γ : Type} (v : sexp × sexp) (f : sexp → sexp → γ) : (match v with | (a, b) => f a b) = f v.1 v.2 := rfl
@[wf_preprocess] theorem Aux.pm_three {γ : Type} (v : sexp × (sexp × sexp)) (f : sexp → (sexp × sexp) → γ) : (match v with | (a, b) => f a b) = f v.1 v.2 := rfl
theorem Aux.dest2_lt {l : List sexp} {v : sexp × sexp} (h : dest2 l = Sum.inr v) : sizeOf v < sizeOf l := by
  unfold dest2 at h; split at h <;> first | (cases h; simp; omega) | (simp [dest_fail] at h)
theorem Aux.dest3_lt {l : List sexp} {v : sexp × sexp × sexp} (h : dest3 l = Sum.inr v) : sizeOf v < sizeOf l := by
  unfold dest3 at h; split at h <;> first | (cases h; simp; omega) | (simp [dest_fail] at h)
theorem Aux.dest_expr_lt {s : sexp} {l : List sexp} (h : dest_expr s = Sum.inr l) : sizeOf l < sizeOf s := by
  unfold dest_expr at h; split at h <;> cases h; simp
mutual
def to_exp : sexp → mlstring ⊕ exp
  | se =>
    let here := extend_path (implode []) (implode (lit "to_exp"));
    match split se with
    | .inl err => Sum.inl (strcat here err)
    | .inr v2 =>
      match v2 with
      | (cns, args) =>
        let here' := extend_path here cns;
        if cns = implode (lit "Lit") then
          result_monad.bind (prefix_error here' (dest1 args)) fun l =>
            result_monad.bind (prefix_error here' (to_lit l)) fun l => Sum.inr (exp.Lit l)
        else
          if cns = implode (lit "Var") then
            result_monad.bind (prefix_error here' (dest1 args)) fun s =>
              result_monad.bind (prefix_error here' (to_mlstring s)) fun s => Sum.inr (exp.Var s)
          else
            if cns = implode (lit "Exp_If") then
              match dest3 args with
              | .inl err => Sum.inl (strcat here' err)
              | .inr v1 =>
                match v1 with
                | (tst, v3) =>
                  match v3 with
                  | (thn, els) =>
                    result_monad.bind (prefix_error here' (to_exp tst)) fun tst =>
                      result_monad.bind (prefix_error here' (to_exp thn)) fun thn =>
                        result_monad.bind (prefix_error here' (to_exp els)) fun els => Sum.inr (exp.Exp_If tst thn els)
            else
              if cns = implode (lit "UnOp") then
                match dest2 args with
                | .inl err => Sum.inl (strcat here' err)
                | .inr v1 =>
                  match v1 with
                  | (uop, e) =>
                    result_monad.bind (prefix_error here' (to_un_op uop)) fun uop =>
                      result_monad.bind (prefix_error here' (to_exp e)) fun e => Sum.inr (exp.UnOp uop e)
              else
                if cns = implode (lit "BinOp") then
                  match dest3 args with
                  | .inl err => Sum.inl (strcat here' err)
                  | .inr v1 =>
                    match v1 with
                    | (bop, v3) =>
                      match v3 with
                      | (e₀, e₁) =>
                        result_monad.bind (prefix_error here' (to_exp e₀)) fun e₀ =>
                          result_monad.bind (prefix_error here' (to_exp e₁)) fun e₁ =>
                            result_monad.bind (prefix_error here' (to_bin_op bop)) fun bop =>
                              Sum.inr (exp.BinOp bop e₀ e₁)
                else
                  if cns = implode (lit "ArrLen") then
                    match dest1 args with
                    | .inl err => Sum.inl (strcat here' err)
                    | .inr e => result_monad.bind (prefix_error here' (to_exp e)) fun e => Sum.inr (exp.ArrLen e)
                  else
                    if cns = implode (lit "ArrSel") then
                      match dest2 args with
                      | .inl err => Sum.inl (strcat here' err)
                      | .inr v1 =>
                        match v1 with
                        | (arr, idx) =>
                          result_monad.bind (prefix_error here' (to_exp arr)) fun arr =>
                            result_monad.bind (prefix_error here' (to_exp idx)) fun idx => Sum.inr (exp.ArrSel arr idx)
                    else
                      if cns = implode (lit "FunCall") then
                        match dest2 args with
                        | .inl err => Sum.inl (strcat here' err)
                        | .inr v1 =>
                          match v1 with
                          | (s, es) =>
                            match dest_expr es with
                            | .inl err => Sum.inl (strcat here' err)
                            | .inr es' =>
                              result_monad.bind (prefix_error here' (map_to_exp es')) fun es =>
                                result_monad.bind (prefix_error here' (to_mlstring s)) fun s => Sum.inr (exp.FunCall s es)
                      else
                        if cns = implode (lit "Forall") then
                          match dest2 args with
                          | .inl err => Sum.inl (strcat here' err)
                          | .inr v1 =>
                            match v1 with
                            | (bound_var, term) =>
                              result_monad.bind (prefix_error here' (to_mlstring_type_tup bound_var)) fun bound_var =>
                                result_monad.bind (prefix_error here' (to_exp term)) fun term =>
                                  Sum.inr (exp.Forall bound_var term)
                        else
                          if cns = implode (lit "OldHeap") then
                            match dest1 args with
                            | .inl err => Sum.inl (strcat here' err)
                            | .inr old_e =>
                              result_monad.bind (prefix_error here' (to_exp old_e)) fun old_e =>
                                Sum.inr (exp.OldHeap old_e)
                          else bad_con here'
  termination_by se => sizeOf se
  decreasing_by
    all_goals
      try dsimp +zetaDelta only at *
      try have := Aux.split_lt (by assumption)
      try have := Aux.dest1_lt (by assumption)
      try have := Aux.dest2_lt (by assumption)
      try have := Aux.dest3_lt (by assumption)
      try have := Aux.dest_expr_lt (by assumption)
      try simp only [Aux.psz, List.cons.sizeOf_spec] at *
      omega
def map_to_exp : List sexp → mlstring ⊕ List exp
  | [] => Sum.inr []
  | e :: es =>
    result_monad.bind (to_exp e) fun e' => result_monad.bind (map_to_exp es) fun es => Sum.inr (e' :: es)
  termination_by xs => sizeOf xs
  decreasing_by all_goals (simp_wf; omega)
end

/- HOL4: ∀se.
    to_exp_list se =
    (let
       here = extend_path «» «to_exp_list»
     in
       do es <- prefix_error here (dest_expr se); prefix_error here (map_to_exp es) od) -/
def to_exp_list (se : sexp) : mlstring ⊕ List exp :=
  let here := extend_path (implode []) (implode (lit "to_exp_list"));
  result_monad.bind (prefix_error here (dest_expr se)) fun es => prefix_error here (map_to_exp es)

/- HOL4: ∀se.
    to_exp_type_tup se =
    (let
       here = extend_path «» «to_exp_type_tup»
     in
       do
         tup <- prefix_error here (dest_expr se);
         (s,t) <- prefix_error here (dest2 tup);
         s <- prefix_error here (to_exp s);
         t <- prefix_error here (to_type t);
         INR (s,t)
       od) -/
def to_exp_type_tup (se : sexp) : mlstring ⊕ exp × type :=
  let here := extend_path (implode []) (implode (lit "to_exp_type_tup"));
  result_monad.bind (prefix_error here (dest_expr se)) fun tup =>
    result_monad.bind (prefix_error here (dest2 tup)) fun (s, t) =>
      result_monad.bind (prefix_error here (to_exp s)) fun s =>
        result_monad.bind (prefix_error here (to_type t)) fun t => Sum.inr (s, t)

/- HOL4: ∀se.
    to_exp_type_tup_lst se =
    (let
       here = extend_path «» «to_exp_type_tup_lst»
     in
       do lst <- prefix_error here (dest_expr se); prefix_error here (result_mmap to_exp_type_tup lst) od) -/
def to_exp_type_tup_lst (se : sexp) : mlstring ⊕ List (exp × type) :=
  let here := extend_path (implode []) (implode (lit "to_exp_type_tup_lst"));
  result_monad.bind (prefix_error here (dest_expr se)) fun lst => prefix_error here (result_mmap to_exp_type_tup lst)

/- HOL4: ∀se.
    to_lhs_exp se =
    (let
       here = extend_path «» «to_lhs_exp»
     in
       do
         (cns,args) <- prefix_error here (split se);
         here <<- extend_path here cns;
         if cns = «VarLhs» then
           do s <- prefix_error here (dest1 args); s <- prefix_error here (to_mlstring s); INR (VarLhs s) od
         else if cns = «ArrSelLhs» then
           do
             (arr,idx) <- prefix_error here (dest2 args);
             arr <- prefix_error here (to_exp arr);
             idx <- prefix_error here (to_exp idx);
             INR (ArrSelLhs arr idx)
           od
         else bad_con here
       od) -/
def to_lhs_exp (se : sexp) : mlstring ⊕ lhs_exp :=
  let here := extend_path (implode []) (implode (lit "to_lhs_exp"));
  result_monad.bind (prefix_error here (split se)) fun (cns, args) =>
    let here := extend_path here cns;
    if cns = implode (lit "VarLhs") then
      result_monad.bind (prefix_error here (dest1 args)) fun s =>
        result_monad.bind (prefix_error here (to_mlstring s)) fun s => Sum.inr (lhs_exp.VarLhs s)
    else
      if cns = implode (lit "ArrSelLhs") then
        result_monad.bind (prefix_error here (dest2 args)) fun (arr, idx) =>
          result_monad.bind (prefix_error here (to_exp arr)) fun arr =>
            result_monad.bind (prefix_error here (to_exp idx)) fun idx => Sum.inr (lhs_exp.ArrSelLhs arr idx)
      else bad_con here

/- HOL4: ∀se.
    to_lhs_exp_list se =
    (let
       here = extend_path «» «to_lhs_exp_list»
     in
       do es <- prefix_error here (dest_expr se); prefix_error here (result_mmap to_lhs_exp es) od) -/
def to_lhs_exp_list (se : sexp) : mlstring ⊕ List lhs_exp :=
  let here := extend_path (implode []) (implode (lit "to_lhs_exp_list"));
  result_monad.bind (prefix_error here (dest_expr se)) fun es => prefix_error here (result_mmap to_lhs_exp es)

/- HOL4: ∀se.
    to_rhs_exp se =
    (let
       here = extend_path «» «to_rhs_exp»
     in
       do
         (cns,args) <- prefix_error here (split se);
         here <<- extend_path here cns;
         if cns = «ExpRhs» then
           do e <- prefix_error here (dest1 args); e <- prefix_error here (to_exp e); INR (ExpRhs e) od
         else if cns = «ArrAlloc» then
           do
             (len,init,ty) <- prefix_error here (dest3 args);
             len <- prefix_error here (to_exp len);
             init <- prefix_error here (to_exp init);
             ty <- prefix_error here (to_type ty);
             INR (ArrAlloc len init ty)
           od
         else bad_con here
       od) -/
def to_rhs_exp (se : sexp) : mlstring ⊕ rhs_exp :=
  let here := extend_path (implode []) (implode (lit "to_rhs_exp"));
  result_monad.bind (prefix_error here (split se)) fun (cns, args) =>
    let here := extend_path here cns;
    if cns = implode (lit "ExpRhs") then
      result_monad.bind (prefix_error here (dest1 args)) fun e =>
        result_monad.bind (prefix_error here (to_exp e)) fun e => Sum.inr (rhs_exp.ExpRhs e)
    else
      if cns = implode (lit "ArrAlloc") then
        result_monad.bind (prefix_error here (dest3 args)) fun (len, (init, ty)) =>
          result_monad.bind (prefix_error here (to_exp len)) fun len =>
            result_monad.bind (prefix_error here (to_exp init)) fun init =>
              result_monad.bind (prefix_error here (to_type ty)) fun ty => Sum.inr (rhs_exp.ArrAlloc len init ty)
      else bad_con here

/- HOL4: ∀se.
    to_lhs_rhs_exp_tup se =
    (let
       here = extend_path «» «to_lhs_rhs_exp_tup»
     in
       do
         tup <- prefix_error here (dest_expr se);
         (lhs,rhs) <- prefix_error here (dest2 tup);
         lhs <- prefix_error here (to_lhs_exp lhs);
         rhs <- prefix_error here (to_rhs_exp rhs);
         INR (lhs,rhs)
       od) -/
def to_lhs_rhs_exp_tup (se : sexp) : mlstring ⊕ lhs_exp × rhs_exp :=
  let here := extend_path (implode []) (implode (lit "to_lhs_rhs_exp_tup"));
  result_monad.bind (prefix_error here (dest_expr se)) fun tup =>
    result_monad.bind (prefix_error here (dest2 tup)) fun (lhs, rhs) =>
      result_monad.bind (prefix_error here (to_lhs_exp lhs)) fun lhs =>
        result_monad.bind (prefix_error here (to_rhs_exp rhs)) fun rhs => Sum.inr (lhs, rhs)

/- HOL4: ∀se.
    to_lhs_rhs_exp_tup_list se =
    (let
       here = extend_path «» «to_lhs_rhs_exp_tup_list»
     in
       do lst <- prefix_error here (dest_expr se); prefix_error here (result_mmap to_lhs_rhs_exp_tup lst) od) -/
def to_lhs_rhs_exp_tup_list (se : sexp) : mlstring ⊕ List (lhs_exp × rhs_exp) :=
  let here := extend_path (implode []) (implode (lit "to_lhs_rhs_exp_tup_list"));
  result_monad.bind (prefix_error here (dest_expr se)) fun lst => prefix_error here (result_mmap to_lhs_rhs_exp_tup lst)

/- HOL4: ∀se.
    to_statement se =
    (let
       here = extend_path «» «to_statement»
     in
       case split se of
         INL err => INL (here ^ err)
       | INR (cns,args) =>
         (let
            here' = extend_path here cns
          in
            if cns = «Skip» then do _0 <- prefix_error here' (dest0 args); INR Skip od
            else if cns = «Assert» then
              do e <- prefix_error here' (dest1 args); e <- prefix_error here' (to_exp e); INR (Assert e) od
            else if cns = «Then» then
              case dest2 args of
                INL err => INL (here' ^ err)
              | INR (stmt₁,stmt₂) =>
                do
                  stmt₁ <- prefix_error here' (to_statement stmt₁);
                  stmt₂ <- prefix_error here' (to_statement stmt₂);
                  INR (Then stmt₁ stmt₂)
                od
            else if cns = «If» then
              case dest3 args of
                INL err => INL (here' ^ err)
              | INR (grd,thn,els) =>
                do
                  grd <- prefix_error here' (to_exp grd);
                  thn <- prefix_error here' (to_statement thn);
                  els <- prefix_error here' (to_statement els);
                  INR (If grd thn els)
                od
            else if cns = «Dec» then
              case dest2 args of
                INL err => INL (here' ^ err)
              | INR (local,scope) =>
                do
                  local <- prefix_error here' (to_mlstring_type_tup local);
                  scope <- prefix_error here' (to_statement scope);
                  INR (Dec local scope)
                od
            else if cns = «Assign» then
              do
                ass <- prefix_error here' (dest1 args);
                ass <- prefix_error here' (to_lhs_rhs_exp_tup_list ass);
                INR (Assign ass)
              od
            else if cns = «While» then
              case dest5 args of
                INL err => INL (here' ^ err)
              | INR (grd,invs,decrs,mods,bdy) =>
                do
                  grd <- prefix_error here' (to_exp grd);
                  invs <- prefix_error here' (to_exp_list invs);
                  decrs <- prefix_error here' (to_exp_list decrs);
                  mods <- prefix_error here' (to_exp_list mods);
                  bdy <- prefix_error here' (to_statement bdy);
                  INR (While grd invs decrs mods bdy)
                od
            else if cns = «Print» then
              do
                (e,ty) <- prefix_error here' (dest2 args);
                e <- prefix_error here' (to_exp e);
                ty <- prefix_error here' (to_type ty);
                INR (Print e ty)
              od
            else if cns = «MetCall» then
              do
                (lhss,name,met_args) <- prefix_error here' (dest3 args);
                lhss <- prefix_error here' (to_lhs_exp_list lhss);
                name <- prefix_error here' (to_mlstring name);
                met_args <- prefix_error here' (to_exp_list met_args);
                INR (MetCall lhss name met_args)
              od
            else if cns = «Return» then do _1 <- prefix_error here' (dest0 args); INR Return od
            else bad_con here')) -/
@[wf_preprocess] theorem Aux.sm_five {γ : Type} (x : mlstring ⊕ (sexp × sexp × sexp × sexp × sexp)) (f : mlstring → γ) (g : (sexp × sexp × sexp × sexp × sexp) → γ) :
    (match x with | .inl a => f a | .inr b => g b) = (match h : x with | .inl a => f a | .inr b => g b) := by
  cases x <;> rfl
@[wf_preprocess] theorem Aux.pm_five1 {γ : Type} (v : sexp × (sexp × sexp × sexp × sexp)) (f : sexp → (sexp × sexp × sexp × sexp) → γ) : (match v with | (a, b) => f a b) = f v.1 v.2 := rfl
@[wf_preprocess] theorem Aux.pm_five2 {γ : Type} (v : sexp × (sexp × sexp × sexp)) (f : sexp → (sexp × sexp × sexp) → γ) : (match v with | (a, b) => f a b) = f v.1 v.2 := rfl
theorem Aux.dest5_lt {l : List sexp} {v : sexp × sexp × sexp × sexp × sexp} (h : dest5 l = Sum.inr v) : sizeOf v < sizeOf l := by
  unfold dest5 at h; split at h <;> first | (cases h; simp; omega) | (simp [dest_fail] at h)
def to_statement : sexp → mlstring ⊕ statement
  | se =>
    let here := extend_path (implode []) (implode (lit "to_statement"));
    match split se with
    | .inl err => Sum.inl (strcat here err)
    | .inr v2 =>
      match v2 with
      | (cns, args) =>
        let here' := extend_path here cns;
        if cns = implode (lit "Skip") then
          result_monad.bind (prefix_error here' (dest0 args)) fun _0 => Sum.inr statement.Skip
        else
          if cns = implode (lit "Assert") then
            result_monad.bind (prefix_error here' (dest1 args)) fun e =>
              result_monad.bind (prefix_error here' (to_exp e)) fun e => Sum.inr (statement.Assert e)
          else
            if cns = implode (lit "Then") then
              match dest2 args with
              | .inl err => Sum.inl (strcat here' err)
              | .inr v1 =>
                match v1 with
                | (stmt₁, stmt₂) =>
                  result_monad.bind (prefix_error here' (to_statement stmt₁)) fun stmt₁ =>
                    result_monad.bind (prefix_error here' (to_statement stmt₂)) fun stmt₂ =>
                      Sum.inr (statement.Then stmt₁ stmt₂)
            else
              if cns = implode (lit "If") then
                match dest3 args with
                | .inl err => Sum.inl (strcat here' err)
                | .inr v1 =>
                  match v1 with
                  | (grd, v3) =>
                    match v3 with
                    | (thn, els) =>
                      result_monad.bind (prefix_error here' (to_exp grd)) fun grd =>
                        result_monad.bind (prefix_error here' (to_statement thn)) fun thn =>
                          result_monad.bind (prefix_error here' (to_statement els)) fun els =>
                            Sum.inr (statement.If grd thn els)
              else
                if cns = implode (lit "Dec") then
                  match dest2 args with
                  | .inl err => Sum.inl (strcat here' err)
                  | .inr v1 =>
                    match v1 with
                    | («local», scope) =>
                      result_monad.bind (prefix_error here' (to_mlstring_type_tup «local»)) fun «local» =>
                        result_monad.bind (prefix_error here' (to_statement scope)) fun scope =>
                          Sum.inr (statement.Dec «local» scope)
                else
                  if cns = implode (lit "Assign") then
                    result_monad.bind (prefix_error here' (dest1 args)) fun ass =>
                      result_monad.bind (prefix_error here' (to_lhs_rhs_exp_tup_list ass)) fun ass =>
                        Sum.inr (statement.Assign ass)
                  else
                    if cns = implode (lit "While") then
                      match dest5 args with
                      | .inl err => Sum.inl (strcat here' err)
                      | .inr v1 =>
                        match v1 with
                        | (grd, v3) =>
                          match v3 with
                          | (invs, v5) =>
                            match v5 with
                            | (decrs, v7) =>
                              match v7 with
                              | (mods, bdy) =>
                                result_monad.bind (prefix_error here' (to_exp grd)) fun grd =>
                                  result_monad.bind (prefix_error here' (to_exp_list invs)) fun invs =>
                                    result_monad.bind (prefix_error here' (to_exp_list decrs)) fun decrs =>
                                      result_monad.bind (prefix_error here' (to_exp_list mods)) fun mods =>
                                        result_monad.bind (prefix_error here' (to_statement bdy)) fun bdy =>
                                          Sum.inr (statement.While grd invs decrs mods bdy)
                    else
                      if cns = implode (lit "Print") then
                        result_monad.bind (prefix_error here' (dest2 args)) fun (e, ty) =>
                          result_monad.bind (prefix_error here' (to_exp e)) fun e =>
                            result_monad.bind (prefix_error here' (to_type ty)) fun ty => Sum.inr (statement.Print e ty)
                      else
                        if cns = implode (lit "MetCall") then
                          result_monad.bind (prefix_error here' (dest3 args)) fun (lhss, (name, met_args)) =>
                            result_monad.bind (prefix_error here' (to_lhs_exp_list lhss)) fun lhss =>
                              result_monad.bind (prefix_error here' (to_mlstring name)) fun name =>
                                result_monad.bind (prefix_error here' (to_exp_list met_args)) fun met_args =>
                                  Sum.inr (statement.MetCall lhss name met_args)
                        else
                          if cns = implode (lit "Return") then
                            result_monad.bind (prefix_error here' (dest0 args)) fun _1 => Sum.inr statement.Return
                          else bad_con here'
  termination_by se => sizeOf se
  decreasing_by
    all_goals
      try dsimp +zetaDelta only at *
      try have := Aux.split_lt (by assumption)
      try have := Aux.dest1_lt (by assumption)
      try have := Aux.dest2_lt (by assumption)
      try have := Aux.dest3_lt (by assumption)
      try have := Aux.dest5_lt (by assumption)
      try simp only [Aux.psz, List.cons.sizeOf_spec] at *
      omega

/- HOL4: ∀se.
    to_member_decl se =
    (let
       here = extend_path «» «to_member_decl»
     in
       do
         (cns,args) <- prefix_error here (split se);
         here <<- extend_path here cns;
         if cns = «Method» then
           do
             (name,ins,reqs,ens,reads,decrs,outs,mods,body) <- prefix_error here (dest9 args);
             name <- prefix_error here (to_mlstring name);
             ins <- prefix_error here (to_mlstring_type_tup_lst ins);
             reqs <- prefix_error here (to_exp_list reqs);
             ens <- prefix_error here (to_exp_list ens);
             reads <- prefix_error here (to_exp_list reads);
             decrs <- prefix_error here (to_exp_list decrs);
             outs <- prefix_error here (to_mlstring_type_tup_lst outs);
             mods <- prefix_error here (to_exp_list mods);
             body <- prefix_error here (to_statement body);
             INR (Method name ins reqs ens reads decrs outs mods body)
           od
         else if cns = «Function» then
           do
             (name,ins,res_t,reqs,reads,decrs,body) <- prefix_error here (dest7 args);
             name <- prefix_error here (to_mlstring name);
             ins <- prefix_error here (to_mlstring_type_tup_lst ins);
             res_t <- prefix_error here (to_type res_t);
             reqs <- prefix_error here (to_exp_list reqs);
             reads <- prefix_error here (to_exp_list reads);
             decrs <- prefix_error here (to_exp_list decrs);
             body <- prefix_error here (to_exp body);
             INR (Function name ins res_t reqs reads decrs body)
           od
         else bad_con here
       od) -/
def to_member_decl (se : sexp) : mlstring ⊕ member_decl :=
  let here := extend_path (implode []) (implode (lit "to_member_decl"));
  result_monad.bind (prefix_error here (split se)) fun (cns, args) =>
    let here := extend_path here cns;
    if cns = implode (lit "Method") then
      result_monad.bind (prefix_error here (dest9 args))
        fun (name, (ins, (reqs, (ens, (reads, (decrs, (outs, (mods, body)))))))) =>
        result_monad.bind (prefix_error here (to_mlstring name)) fun name =>
          result_monad.bind (prefix_error here (to_mlstring_type_tup_lst ins)) fun ins =>
            result_monad.bind (prefix_error here (to_exp_list reqs)) fun reqs =>
              result_monad.bind (prefix_error here (to_exp_list ens)) fun ens =>
                result_monad.bind (prefix_error here (to_exp_list reads)) fun reads =>
                  result_monad.bind (prefix_error here (to_exp_list decrs)) fun decrs =>
                    result_monad.bind (prefix_error here (to_mlstring_type_tup_lst outs)) fun outs =>
                      result_monad.bind (prefix_error here (to_exp_list mods)) fun mods =>
                        result_monad.bind (prefix_error here (to_statement body)) fun body =>
                          Sum.inr (member_decl.Method name ins reqs ens reads decrs outs mods body)
    else
      if cns = implode (lit "Function") then
        result_monad.bind (prefix_error here (dest7 args)) fun (name, (ins, (res_t, (reqs, (reads, (decrs, body)))))) =>
          result_monad.bind (prefix_error here (to_mlstring name)) fun name =>
            result_monad.bind (prefix_error here (to_mlstring_type_tup_lst ins)) fun ins =>
              result_monad.bind (prefix_error here (to_type res_t)) fun res_t =>
                result_monad.bind (prefix_error here (to_exp_list reqs)) fun reqs =>
                  result_monad.bind (prefix_error here (to_exp_list reads)) fun reads =>
                    result_monad.bind (prefix_error here (to_exp_list decrs)) fun decrs =>
                      result_monad.bind (prefix_error here (to_exp body)) fun body =>
                        Sum.inr (member_decl.Function name ins res_t reqs reads decrs body)
      else bad_con here

/- HOL4: ∀se.
    to_program se =
    (let
       here = extend_path «» «to_program»
     in
       do
         (cns,args) <- prefix_error here (split se);
         here <<- extend_path here cns;
         if cns = «Program» then
           do
             members <- prefix_error here (dest1 args);
             members <- prefix_error here (dest_expr members);
             decls <- prefix_error here (result_mmap to_member_decl members);
             INR (Program decls)
           od
         else bad_con here
       od) -/
def to_program (se : sexp) : mlstring ⊕ program :=
  let here := extend_path (implode []) (implode (lit "to_program"));
  result_monad.bind (prefix_error here (split se)) fun (cns, args) =>
    let here := extend_path here cns;
    if cns = implode (lit "Program") then
      result_monad.bind (prefix_error here (dest1 args)) fun members =>
        result_monad.bind (prefix_error here (dest_expr members)) fun members =>
          result_monad.bind (prefix_error here (result_mmap to_member_decl members)) fun decls =>
            Sum.inr (program.Program decls)
    else bad_con here

end sexp_to_dafny
