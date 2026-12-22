import CakeML.Compiler.Backend.FlatLang
import CakeML.Semantics.Proofs.SemanticPrimitivesProps
import CakeML.Semantics.FpSem
import CakeML.Semantics.Evaluate
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Prelude.PrefixLub
import CakeML.Prelude.PrimitiveEliminators

open Classical
noncomputable section
namespace flatSem
open HOL mlstring misc ffi fpSem backend_common flatLang
open ast hiding op exp pat Lit Raise Handle Con App Fun If Mat Let Letrec Pany Pvar Plit Pcon Pas Pref
open semanticPrimitives (store store_v store_lookup store_assign store_alloc Refv Varray W8array
  result error_result Rval Rerr Rraise Rabort Rtype_error Rtimeout_error Rffi_error
  match_result Match No_match Match_type_error lit_same_type find_recfun cmp_result compare_lit
  compare_int Cmp_val Cmp_type_error eq_result Eq_val Eq_type_error do_arith do_conversion
  index_in_bounds copy_array ws_to_chars chars_to_ws xor_bytes)

/- HOL4: (* 'v *) environment = <|
    v : (varN, 'v) alist
  |> -/
structure environment (α : Type) where
  v : List (varN × α)
  deriving Inhabited

/- HOL4: v =
    | Litv lit
    | Conv ((ctor_id # type_id) option) (v list)
    | Closure (v environment) varN exp
    | Recclosure (v environment) ((varN # varN # exp) list) varN
    | Loc bool num
    | Vectorv (v list) -/
inductive v where
  | Litv : ast.lit → v
  | Conv : Option (ctor_id × type_id) → List v → v
  | Closure : environment v → varN → exp → v
  | Recclosure : environment v → List (varN × varN × exp) → varN → v
  | Loc : Prop → Nat → v
  | Vectorv : List v → v
  deriving Inhabited
export v (Litv Conv Closure Recclosure Loc Vectorv)

/- HOL4: (∀a0 f f0 f1 f2 f3 f4. v_CASE (Litv a0) f f0 f1 f2 f3 f4 = f a0) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4. v_CASE (Conv a0 a1) f f0 f1 f2 f3 f4 = f0 a0 a1) ∧
  (∀a0 a1 a2 f f0 f1 f2 f3 f4. v_CASE (Closure a0 a1 a2) f f0 f1 f2 f3 f4 = f1 a0 a1 a2) ∧
  (∀a0 a1 a2 f f0 f1 f2 f3 f4. v_CASE (Recclosure a0 a1 a2) f f0 f1 f2 f3 f4 = f2 a0 a1 a2) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4. v_CASE (Loc a0 a1) f f0 f1 f2 f3 f4 = f3 a0 a1) ∧
  ∀a0 f f0 f1 f2 f3 f4. v_CASE (Vectorv a0) f f0 f1 f2 f3 f4 = f4 a0 -/
def v_CASE {α : Type} (x : v) (f : ast.lit → α)
    (c : Option (ctor_id × type_id) → List v → α) (cl : environment v → varN → exp → α)
    (rc : environment v → List (varN × varN × exp) → varN → α)
    (l : Prop → Nat → α) (a : List v → α) : α :=
  match x with
  | Litv y => f y
  | Conv d ys => c d ys
  | Closure env n e => cl env n e
  | Recclosure env fs n => rc env fs n
  | Loc b i => l b i
  | Vectorv ys => a ys

/- HOL4: install_config =
   <| compile : 'c -> flatLang$exp list -> (mlstring # word64 list # 'c) option
    ; compile_oracle : num -> 'c # flatLang$exp list
    |> -/
structure install_config (κ : Type) where
  compile : κ → List exp → Option (mlstring × List word64 × κ)
  compile_oracle : Nat → κ × List exp
  deriving Inhabited

/- HOL4: state = <|
    clock   : num;
    refs    : v store;
    ffi     : 'ffi ffi_state;
    globals : (v option) list;
    (* eval or install mode *)
    eval_config : 'c install_config;
    (* oracle deciding whether a structurally-equal PtrEq answers T, indexed
       first by install epoch and then by position within that epoch *)
    ptr_eq_oracle : num -> num -> bool
  |> -/
structure state (κ φ : Type) where
  clock : Nat
  refs : store v
  ffi : ffi_state φ
  globals : List (Option v)
  eval_config : install_config κ
  ptr_eq_oracle : Nat → Nat → Prop

/- HOL4: list_id = 1n -/
def list_id : Nat := 1

/- HOL4: Boolv b = Conv (SOME (if b then true_tag else false_tag, SOME bool_id)) [] -/
def Boolv (b : Prop) := Conv (some ((if b then true_tag else false_tag), some bool_id)) []

/- HOL4: Unitv = Conv NONE [] -/
def Unitv := Conv none []

/- HOL4: bind_exn_v = Conv (SOME (bind_tag, NONE)) [] -/
def bind_exn_v := Conv (some (bind_tag, none)) []

/- HOL4: chr_exn_v = Conv (SOME (chr_tag, NONE)) [] -/
def chr_exn_v := Conv (some (chr_tag, none)) []

/- HOL4: div_exn_v = Conv (SOME (div_tag, NONE)) [] -/
def div_exn_v := Conv (some (div_tag, none)) []

/- HOL4: subscript_exn_v = Conv (SOME (subscript_tag, NONE)) [] -/
def subscript_exn_v := Conv (some (subscript_tag, none)) []

/- HOL4: build_rec_env funs cl_env add_to_env =
    FOLDR (λ(f,x,e) env'. (f, Recclosure cl_env funs f) :: env')
      add_to_env funs -/
def build_rec_env (funs : List (varN × varN × exp)) (cl_env : environment v)
    (add_to_env : List (varN × v)) :=
  FOLDR (fun p env' => (p.1, Recclosure cl_env funs p.1) :: env') add_to_env funs

/- HOL4: (ctor_same_type (SOME (_,t)) (SOME (_,t')) ⇔ t = t') ∧
  (ctor_same_type NONE NONE ⇔ T) ∧
  (ctor_same_type _ _ ⇔ F) -/
def ctor_same_type {α β γ : Type} : Option (α × γ) → Option (β × γ) → Prop
  | some (_, t), some (_, t') => t = t'
  | none, none => True
  | _, _ => False

/- HOL4: do_cmp (Litv l1) (Litv l2) = compare_lit l1 l2 ∧
  do_cmp (Loc b1 l1) (Loc b2 l2) =
    (if b1 ∧ b2 then Cmp_val (if l1 = l2 then 0 else 1) else Cmp_type_error) ∧
  do_cmp (Conv cn1 vs1) (Conv cn2 vs2) =
    (if ¬ctor_same_type cn1 cn2 then Cmp_type_error
     else if cn1 = cn2 ∧ LENGTH vs1 = LENGTH vs2 then do_cmp_list vs1 vs2
     else if ctor_same_type cn1 (SOME (0,NONE)) then Cmp_val 1
     else if cn1 = cn2 then Cmp_val (compare_int (&LENGTH vs1) (&LENGTH vs2))
     else if NULL vs1 ∧ ¬NULL vs2 then Cmp_val (-1)
     else if ¬NULL vs1 ∧ NULL vs2 then Cmp_val 1
     else case (cn1,cn2) of
       (SOME (tag1,_), SOME (tag2,_)) =>
         Cmp_val (compare_int (&tag1) (&tag2))
     | _ => Cmp_type_error) ∧
  do_cmp (Vectorv vs1) (Vectorv vs2) =
    (if LENGTH vs1 = LENGTH vs2 then do_cmp_list vs1 vs2
     else Cmp_val (compare_int (&LENGTH vs1) (&LENGTH vs2))) ∧
  do_cmp (Closure _ _ _) (Closure _ _ _) = Cmp_val 0 ∧
  do_cmp (Closure _ _ _) (Recclosure _ _ _) = Cmp_val 0 ∧
  do_cmp (Recclosure _ _ _) (Closure _ _ _) = Cmp_val 0 ∧
  do_cmp (Recclosure _ _ _) (Recclosure _ _ _) = Cmp_val 0 ∧
  do_cmp _ _ = Cmp_type_error ∧
  do_cmp_list [] [] = Cmp_val 0 ∧
  do_cmp_list [] (_::ys) = Cmp_val (-1) ∧
  do_cmp_list (_::xs) [] = Cmp_val 1 ∧
  do_cmp_list (x::xs) (y::ys) =
    (case do_cmp x y of
       Cmp_type_error => Cmp_type_error
     | Cmp_val n => if n = 0 then do_cmp_list xs ys else Cmp_val n) -/
mutual
def do_cmp : v → v → cmp_result
  | Litv l, Litv r => compare_lit l r
  | Loc b i, Loc c j => if b ∧ c then Cmp_val (if i = j then 0 else 1) else Cmp_type_error
  | Conv a xs, Conv b ys =>
    if ¬ctor_same_type a b then Cmp_type_error
    else if a = b ∧ LENGTH xs = LENGTH ys then do_cmp_list xs ys
    else if ctor_same_type a (some ((0 : Nat), none)) then Cmp_val 1
    else if a = b then Cmp_val (compare_int (LENGTH xs) (LENGTH ys))
    else if NULL xs ∧ ¬NULL ys then Cmp_val (-1)
    else if ¬NULL xs ∧ NULL ys then Cmp_val 1
    else match a, b with
      | some (i, _), some (j, _) => Cmp_val (compare_int i j)
      | _, _ => Cmp_type_error
  | Vectorv xs, Vectorv ys =>
    if LENGTH xs = LENGTH ys then do_cmp_list xs ys
    else Cmp_val (compare_int (LENGTH xs) (LENGTH ys))
  | Closure .., Closure .. | Closure .., Recclosure ..
  | Recclosure .., Closure .. | Recclosure .., Recclosure .. => Cmp_val 0
  | _, _ => Cmp_type_error

/- HOL4: do_cmp_list [] [] = Cmp_val 0 ∧
  do_cmp_list [] (_::ys) = Cmp_val (-1) ∧
  do_cmp_list (_::xs) [] = Cmp_val 1 ∧
  do_cmp_list (x::xs) (y::ys) =
    (case do_cmp x y of
       Cmp_type_error => Cmp_type_error
     | Cmp_val n => if n = 0 then do_cmp_list xs ys else Cmp_val n) -/
def do_cmp_list : List v → List v → cmp_result
  | [], [] => Cmp_val 0
  | [], _ :: _ => Cmp_val (-1)
  | _ :: _, [] => Cmp_val 1
  | x :: xs, y :: ys =>
    match do_cmp x y with
    | Cmp_type_error => Cmp_type_error
    | Cmp_val n => if n = 0 then do_cmp_list xs ys else Cmp_val n
end

/- HOL4: do_opapp vs =
  case vs of
    | [Closure env n e; v] =>
      SOME (env with v updated_by (\env. (n,v) :: env), e)
    | [Recclosure env funs n; v] =>
      if ALL_DISTINCT (MAP FST funs) then
        (case find_recfun n funs of
         | SOME (n,e) => SOME (env with v :=
             (n,v) :: build_rec_env funs env env.v, e)
         | NONE => NONE)
      else NONE
    | _ => NONE -/
def do_opapp : List v → Option (environment v × exp)
  | [Closure env n e, x] => some (⟨(n, x) :: env.v⟩, e)
  | [Recclosure env funs n, x] =>
    if ALL_DISTINCT (MAP Prod.fst funs) then
      match find_recfun n funs with
      | some (m, e) => some (⟨(m, x) :: build_rec_env funs env env.v⟩, e)
      | none => none
    else none
  | _ => none

/- HOL4: (v_to_list (Conv (SOME (cid, tid)) []) =
   if cid = nil_tag ∧ tid = SOME list_id then
     SOME []
   else NONE)
  ∧
  (v_to_list (Conv (SOME (cid, tid)) [v1;v2]) =
   if cid = cons_tag ∧ tid = SOME list_id then
     (case v_to_list v2 of
      | SOME vs => SOME (v1::vs)
      | NONE => NONE)
   else NONE)
  ∧
  (v_to_list _ = NONE) -/
def v_to_list : v → Option (List v)
  | Conv (some (c, t)) [] => if c = nil_tag ∧ t = some list_id then some [] else none
  | Conv (some (c, t)) [x, y] =>
    if c = cons_tag ∧ t = some list_id then OPTION_MAP (List.cons x) (v_to_list y) else none
  | _ => none

/- HOL4: (list_to_v [] = Conv (SOME (nil_tag, SOME list_id)) []) ∧
  (list_to_v (x::xs) =
    Conv (SOME (cons_tag, SOME list_id)) [x; list_to_v xs]) -/
def list_to_v : List v → v
  | [] => Conv (some (nil_tag, some list_id)) []
  | x :: xs => Conv (some (cons_tag, some list_id)) [x, list_to_v xs]

/- HOL4: (v_to_char_list (Conv (SOME (cid, tid)) []) =
  if cid = nil_tag ∧ tid = SOME list_id then
    SOME []
  else NONE)
 ∧
 (v_to_char_list (Conv (SOME (cid, tid)) [Litv (Char c);v]) =
  if cid = cons_tag ∧ tid = SOME list_id then
    (case v_to_char_list v of
     | SOME cs => SOME (c::cs)
     | NONE => NONE)
  else NONE)
 ∧
 (v_to_char_list _ = NONE) -/
def v_to_char_list : v → Option string
  | Conv (some (c, t)) [] => if c = nil_tag ∧ t = some list_id then some [] else none
  | Conv (some (c, t)) [Litv (.Char a), y] =>
    if c = cons_tag ∧ t = some list_id then OPTION_MAP (List.cons a) (v_to_char_list y) else none
  | _ => none

/- HOL4: (vs_to_string [] = SOME «») ∧
  (vs_to_string (Litv(StrLit s1)::vs) =
   case vs_to_string vs of
   | SOME s2 => SOME (s1 ^ s2)
   | _ => NONE) ∧
  (vs_to_string _ = NONE) -/
def vs_to_string : List v → Option mlstring
  | [] => some (mlit "")
  | Litv (StrLit s1) :: vs =>
    match vs_to_string vs with
    | none => none
    | some s2 => some (strcat s1 s2)
  | _ :: _ => none

/- HOL4: v_to_mlstring lv =
    case lv of
    | Litv (StrLit s) => SOME s
    | _ => NONE -/
def v_to_mlstring : v → Option mlstring
  | Litv (StrLit s) => some s
  | _ => none

/- HOL4: v_to_words lv = some ns. v_to_list lv = SOME (MAP (Litv o Word64) ns) -/
def v_to_words (lv : v) : Option (List word64) :=
  option_some (fun ns => v_to_list lv = some (MAP (Litv ∘ Word64) ns))

/- HOL4: check_type BoolT v = (v = Boolv T ∨ v = Boolv F) ∧
  check_type IntT v = (∃i. v = Litv (IntLit i)) ∧
  check_type CharT v = (∃c. v = Litv (Char c)) ∧
  check_type StrT v = (∃s. v = Litv (StrLit s)) ∧
  check_type (WordT W8) v = (∃w. v = Litv (Word8 w)) ∧
  check_type (WordT W64) v = (∃w. v = Litv (Word64 w)) ∧
  check_type Float64T v = (∃w. v = Litv (Float64 w)) -/
def check_type : prim_type → v → Prop
  | BoolT, x => x = Boolv True ∨ x = Boolv False
  | IntT, x => ∃ i, x = Litv (IntLit i)
  | CharT, x => ∃ c, x = Litv (.Char c)
  | StrT, x => ∃ s, x = Litv (StrLit s)
  | WordT W8, x => ∃ w, x = Litv (Word8 w)
  | WordT W64, x => ∃ w, x = Litv (Word64 w)
  | Float64T, x => ∃ w, x = Litv (.Float64 w)

/- HOL4: dest_Litv (Litv v) = SOME v ∧
  dest_Litv _ = NONE -/
def dest_Litv : v → Option lit
  | Litv l => some l
  | _ => none

/- HOL4: the_Litv_Float64 (Litv (Float64 w)) = w -/
def the_Litv_Float64 : v → word64
  | Litv (.Float64 w) => w
  | _ => ARB

/- HOL4: do_test Equal ty v1 v2 =
    (if check_type ty v1 ∧ check_type ty v2 then
       (if ty = Float64T
        then Eq_val (fp64_equal (the_Litv_Float64 v1) (the_Litv_Float64 v2))
        else case do_cmp v1 v2 of
          Cmp_type_error => Eq_type_error
        | Cmp_val n => Eq_val (n = 0))
     else Eq_type_error) ∧
  do_test (Compare cmp) ty v1 v2 =
    (case (ty, dest_Litv v1, dest_Litv v2) of
     | (IntT,     SOME (IntLit i),  SOME (IntLit j))  => Eq_val (int_cmp cmp i j)
     | (CharT,    SOME (Char c),    SOME (Char d))    => Eq_val (num_cmp cmp (ORD c) (ORD d))
     | (WordT W8, SOME (Word8 w),   SOME (Word8 v))   => Eq_val (num_cmp cmp (w2n w) (w2n v))
     | (Float64T, SOME (Float64 w), SOME (Float64 v)) => Eq_val (fp_cmp cmp w v)
     | (StrT,     SOME (StrLit s),  SOME (StrLit t))  => Eq_val (str_cmp F cmp s t)
     | _ => Eq_type_error) ∧
  do_test (AltCompare cmp) ty v1 v2 =
    (case (ty, dest_Litv v1, dest_Litv v2) of
     | (StrT,     SOME (StrLit s),  SOME (StrLit t))  => Eq_val (str_cmp T cmp s t)
     | _ => Eq_type_error) -/
def do_test : test → prim_type → v → v → eq_result
  | .Equal, ty, v1, v2 =>
    if check_type ty v1 ∧ check_type ty v2 then
      (if ty = Float64T then Eq_val (fp64_equal (the_Litv_Float64 v1) (the_Litv_Float64 v2))
       else match do_cmp v1 v2 with
         | Cmp_type_error => Eq_type_error
         | Cmp_val n => Eq_val (n = 0))
    else Eq_type_error
  | Compare cmp, ty, v1, v2 =>
    match ty, dest_Litv v1, dest_Litv v2 with
    | IntT, some (IntLit i), some (IntLit j) => Eq_val (semanticPrimitives.int_cmp cmp i j)
    | CharT, some (.Char c), some (.Char d) => Eq_val (semanticPrimitives.num_cmp cmp (ORD c) (ORD d))
    | WordT W8, some (Word8 w), some (Word8 x) => Eq_val (semanticPrimitives.num_cmp cmp (w2n w) (w2n x))
    | Float64T, some (.Float64 w), some (.Float64 x) => Eq_val (fp_cmp cmp w x)
    | StrT, some (StrLit s), some (StrLit t) => Eq_val (semanticPrimitives.str_cmp False cmp s t)
    | _, _, _ => Eq_type_error
  | AltCompare cmp, ty, v1, v2 =>
    match ty, dest_Litv v1, dest_Litv v2 with
    | StrT, some (StrLit s), some (StrLit t) => Eq_val (semanticPrimitives.str_cmp True cmp s t)
    | _, _, _ => Eq_type_error

/- HOL4: v_to_flat (semanticPrimitives$Litv v) = flatSem$Litv v ∧
  v_to_flat (Conv x y) =
    (if Conv x y = Boolv T then Boolv T else
     if Conv x y = Boolv F then Boolv F else Vectorv []) ∧
  v_to_flat _ = Vectorv [] -/
def v_to_flat (x : semanticPrimitives.v) : v :=
  match x with
  | .Litv l => Litv l
  | .Conv .. =>
    if x = semanticPrimitives.Boolv True then Boolv True
    else if x = semanticPrimitives.Boolv False then Boolv False else Vectorv []
  | _ => Vectorv []

/- HOL4: flat_to_v (flatSem$Litv v) = semanticPrimitives$Litv v ∧
  flat_to_v (Conv x y) =
    (if Conv x y = Boolv T then Boolv T else
     if Conv x y = Boolv F then Boolv F else Vectorv []) ∧
  flat_to_v _ = Vectorv [] -/
def flat_to_v (x : v) : semanticPrimitives.v :=
  match x with
  | .Litv l => .Litv l
  | .Conv .. =>
    if x = Boolv True then semanticPrimitives.Boolv True
    else if x = Boolv False then semanticPrimitives.Boolv False else .Vectorv []
  | _ => .Vectorv []

/- HOL4: dest_thunk_ret
    = BadRef
    | NotThunk
    | IsThunk thunk_mode v -/
inductive dest_thunk_ret where
  | BadRef | NotThunk | IsThunk : thunk_mode → v → dest_thunk_ret
  deriving Inhabited
export dest_thunk_ret (BadRef NotThunk IsThunk)

/- HOL4: dest_thunk [Loc b n] st =
    (case store_lookup n st of
     | NONE => BadRef
     | SOME (Thunk Evaluated v) =>
         if b then BadRef else IsThunk Evaluated v
     | SOME (Thunk NotEvaluated v) =>
         if b then BadRef else IsThunk NotEvaluated v
     | SOME _ => NotThunk) ∧
  dest_thunk vs st = NotThunk -/
def dest_thunk : List v → List (store_v v) → dest_thunk_ret
  | [Loc b n], st =>
    match store_lookup n st with
    | none => BadRef
    | some (.Thunk Evaluated x) => if b then BadRef else IsThunk Evaluated x
    | some (.Thunk NotEvaluated x) => if b then BadRef else IsThunk NotEvaluated x
    | some _ => NotThunk
  | _, _ => NotThunk

/- HOL4: update_thunk [Loc F n] st [v] =
    (case dest_thunk [v] st of
     | NotThunk => store_assign n (Thunk Evaluated v) st
     | _ => NONE) ∧
  update_thunk _ st _ = NONE -/
def update_thunk : List v → List (store_v v) → List v → Option (List (store_v v))
  | [Loc b n], st, [x] =>
    if b then none
    else
      match dest_thunk [x] st with
      | NotThunk => store_assign n (.Thunk Evaluated x) st
      | _ => none
  | _, _, _ => none

/- HOL4: bad_thunk_update m v refs ⇔
    m = Evaluated ∧ dest_thunk [v] refs ≠ NotThunk -/
def bad_thunk_update (m : thunk_mode) (x : v) (st : List (store_v v)) : Prop :=
  m = Evaluated ∧ dest_thunk [x] st ≠ NotThunk

/- HOL4: index_witness_length refs (Vectorv vs) = SOME (256 * LENGTH vs) /\
  index_witness_length refs (Litv (StrLit str)) = SOME (32 * strlen str) /\
  index_witness_length refs (Loc _ n) =
    (case store_lookup n refs of
       SOME (Varray vs) => SOME (256 * LENGTH vs)
     | SOME (W8array ws) => SOME (32 * LENGTH ws)
     | _ => NONE) /\
  index_witness_length refs v = NONE -/
def index_witness_length {α : Type} (s : List (store_v α)) : v → Option Nat
  | Vectorv vs => some (256 * LENGTH vs)
  | Litv (StrLit str) => some (32 * strlen str)
  | Loc _ n =>
    match store_lookup n s with
    | some (Varray vs) => some (256 * LENGTH vs)
    | some (W8array ws) => some (32 * LENGTH ws)
    | _ => none
  | _ => none

variable {κ φ : Type}

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
/- HOL4: do_app s op (vs:flatSem$v list) =
  case (op, vs) of
  | (Src Equality, [v1; v2]) =>
    (case do_cmp v1 v2 of
     | Cmp_type_error => NONE
     | Cmp_val n => SOME (s, Rval (Boolv (n = 0))))
  | (Src PolyCompare, [v1; v2]) =>
    (case do_cmp v1 v2 of
     | Cmp_type_error => NONE
     | Cmp_val n => SOME (s, Rval (Litv (IntLit n))))
  | (Src PtrEq, [v1; v2]) =>
    (case do_cmp v1 v2 of
     | Cmp_type_error => NONE
     | Cmp_val n =>
         SOME (s with ptr_eq_oracle :=
                 (0 =+ shift_seq 1 (s.ptr_eq_oracle 0)) s.ptr_eq_oracle,
               Rval (Boolv (n = 0 ∧ s.ptr_eq_oracle 0 0))))
  | (Src (Test test test_ty), [v1; v2]) =>
    (case do_test test test_ty v1 v2 of
     | Eq_type_error => NONE
     | Eq_val b => SOME (s, Rval (Boolv b)))
  | (Src (Arith a ty), vs) =>
    (let vs = MAP flat_to_v vs in
       if EVERY (check_type ty) vs then
         (case do_arith a ty vs of
          | SOME (INR res) => SOME (s, Rval (v_to_flat res))
          | SOME (INL exn) => SOME (s, Rerr (Rraise div_exn_v))
          | NONE           => NONE)
       else NONE)
  | (Src (UnsafeIndexArith a), vs) =>
    (case vs of
       Litv (IntLit i1) :: Litv (IntLit i2) :: witnesses =>
         (case backendProps$unsafe_index_bound
                 (index_witness_length s.refs) witnesses of
            NONE => NONE
          | SOME bound =>
              if index_in_bounds bound i1 /\ index_in_bounds bound i2 then
                (case do_arith a IntT
                        [semanticPrimitives$Litv (IntLit i1);
                         semanticPrimitives$Litv (IntLit i2)] of
                   SOME (INR (semanticPrimitives$Litv (IntLit result))) =>
                     if index_in_bounds bound result then
                       SOME (s, Rval (Litv (IntLit result))) else NONE
                 | SOME (INL exn) => SOME (s, Rerr (Rraise div_exn_v))
                 | _ => NONE)
              else NONE)
     | _ => NONE)
  | (Src (UnsafeIndexTest test), vs) =>
    (case vs of
       Litv (IntLit i1) :: Litv (IntLit i2) :: witnesses =>
         (case backendProps$unsafe_index_bound
                 (index_witness_length s.refs) witnesses of
            NONE => NONE
          | SOME bound =>
              if index_in_bounds bound i1 /\ index_in_bounds bound i2 then
                (case do_test test IntT
                        (semanticPrimitives$Litv (IntLit i1))
                        (semanticPrimitives$Litv (IntLit i2)) of
                   Eq_val result => SOME (s, Rval (Boolv result))
                 | Eq_type_error => NONE)
              else NONE)
     | _ => NONE)
  | (Src (FromTo ty1 ty2), [v]) =>
    (let v = flat_to_v v in
       if check_type ty1 v then
         (case do_conversion v ty1 ty2 of
          | SOME (INR res) => SOME (s, Rval (v_to_flat res))
          | SOME (INL exn) => SOME (s, Rerr (Rraise chr_exn_v))
          | NONE           => NONE)
       else NONE)
  | (Src Opassign, [Loc _ lnum; v]) =>
    (case store_assign lnum (Refv v) s.refs of
     | SOME s' => SOME (s with refs := s', Rval Unitv)
     | NONE => NONE)
  | (Src Opref, [v]) =>
    let (s',n) = (store_alloc (Refv v) s.refs) in
      SOME (s with refs := s', Rval (Loc T n))
  | (Src Aw8alloc, [Litv (IntLit n); Litv (Word8 w)]) =>
    if n < 0 then
      SOME (s, Rerr (Rraise subscript_exn_v))
    else
      let (s',lnum) =
        store_alloc (W8array (REPLICATE (Num (ABS n)) w)) s.refs
      in
        SOME (s with refs := s', Rval (Loc T lnum))
  | (Src Aw8sub, [Loc _ lnum; Litv (IntLit i)]) =>
    (case store_lookup lnum s.refs of
     | SOME (W8array ws) =>
       if i < 0 then
         SOME (s, Rerr (Rraise subscript_exn_v))
       else
         let n = (Num (ABS i)) in
           if n >= LENGTH ws then
             SOME (s, Rerr (Rraise subscript_exn_v))
           else
             SOME (s, Rval (Litv (Word8 (EL n ws))))
     | _ => NONE)
  | (Src Aw8sub_unsafe, [Loc _ lnum; Litv (IntLit i)]) =>
    (case store_lookup lnum s.refs of
     | SOME (W8array ws) =>
       if i < 0 then
         NONE
       else
         let n = (Num (ABS i)) in
           if n >= LENGTH ws then
             NONE
           else
             SOME (s, Rval (Litv (Word8 (EL n ws))))
     | _ => NONE)
  | (Src Aw8ScanEq, [Litv (IntLit start); Litv (IntLit end); Litv (Word8 w); Loc _ lnum]) =>
        (case store_lookup lnum s.refs of
            SOME (W8array ws) =>
              if 0 ≤ start ∧ start ≤ &LENGTH ws ∧ 0 ≤ end ∧ end ≤ &LENGTH ws then
                SOME (s, Rval (Litv (IntLit
                  (&(if Num end ≤ Num start then Num end else Num start +
                    LENGTH (FST (SPLITP (\x. x = w)
                      (DROP (Num start) (TAKE (Num end) ws)))))))))
              else SOME (s, Rerr (Rraise subscript_exn_v))
          | _ => NONE
        )
  | (Src Aw8ScanNeq, [Litv (IntLit start); Litv (IntLit end); Litv (Word8 w); Loc _ lnum]) =>
        (case store_lookup lnum s.refs of
            SOME (W8array ws) =>
              if 0 ≤ start ∧ start ≤ &LENGTH ws ∧ 0 ≤ end ∧ end ≤ &LENGTH ws then
                SOME (s, Rval (Litv (IntLit
                  (&(if Num end ≤ Num start then Num end else Num start +
                    LENGTH (FST (SPLITP (\x. x ≠ w)
                      (DROP (Num start) (TAKE (Num end) ws)))))))))
              else SOME (s, Rerr (Rraise subscript_exn_v))
          | _ => NONE
        )
  | (Src Aw8length, [Loc _ n]) =>
    (case store_lookup n s.refs of
     | SOME (W8array ws) =>
       SOME (s,Rval (Litv(IntLit(int_of_num(LENGTH ws)))))
     | _ => NONE)
  | (Src Aw8update, [Loc _ lnum; Litv(IntLit i); Litv(Word8 w)]) =>
    (case store_lookup lnum s.refs of
     | SOME (W8array ws) =>
       if i < 0 then
         SOME (s, Rerr (Rraise subscript_exn_v))
       else
         let n = (Num (ABS i)) in
           if n >= LENGTH ws then
             SOME (s, Rerr (Rraise subscript_exn_v))
           else
             (case store_assign lnum (W8array (LUPDATE w n ws)) s.refs of
              | NONE => NONE
              | SOME s' => SOME (s with refs := s', Rval Unitv))
     | _ => NONE)
  | (Src Aw8update_unsafe, [Loc _ lnum; Litv(IntLit i); Litv(Word8 w)]) =>
    (case store_lookup lnum s.refs of
     | SOME (W8array ws) =>
       if i < 0 then
         NONE
       else
         let n = (Num (ABS i)) in
           if n >= LENGTH ws then
             NONE
           else
             (case store_assign lnum (W8array (LUPDATE w n ws)) s.refs of
              | NONE => NONE
              | SOME s' => SOME (s with refs := s', Rval Unitv))
     | _ => NONE)
  | (Src Aw8subBit, [Loc _ lnum; Litv (IntLit i)]) =>
    (case store_lookup lnum s.refs of
     | SOME (W8array ws) =>
       if 0 ≤ i ∧ i < 8 * &LENGTH ws then
         SOME (s, Rval (Boolv ((EL (Num i DIV 8) ws) ' (Num i MOD 8))))
       else SOME (s, Rerr (Rraise subscript_exn_v))
     | _ => NONE)
  | (Src Aw8updateBit, [Loc _ lnum; Litv (IntLit i); v]) =>
    (case store_lookup lnum s.refs of
     | SOME (W8array ws) =>
       if ¬(v = Boolv T ∨ v = Boolv F) then NONE else
       if 0 ≤ i ∧ i < 8 * &LENGTH ws then
         (case store_assign lnum
                 (W8array (LUPDATE (((Num i MOD 8) :+ (v = Boolv T))
                                    (EL (Num i DIV 8) ws))
                                   (Num i DIV 8) ws)) s.refs of
          | NONE => NONE
          | SOME s' => SOME (s with refs := s', Rval Unitv))
       else SOME (s, Rerr (Rraise subscript_exn_v))
     | _ => NONE)
  | (Src Aw8subBit_unsafe, [Loc _ lnum; Litv (IntLit i)]) =>
    (case store_lookup lnum s.refs of
     | SOME (W8array ws) =>
       if 0 ≤ i ∧ i < 8 * &LENGTH ws then
         SOME (s, Rval (Boolv ((EL (Num i DIV 8) ws) ' (Num i MOD 8))))
       else NONE
     | _ => NONE)
  | (Src Aw8updateBit_unsafe, [Loc _ lnum; Litv (IntLit i); v]) =>
    (case store_lookup lnum s.refs of
     | SOME (W8array ws) =>
       if 0 ≤ i ∧ i < 8 * &LENGTH ws ∧ (v = Boolv T ∨ v = Boolv F) then
         (case store_assign lnum
                 (W8array (LUPDATE (((Num i MOD 8) :+ (v = Boolv T))
                                    (EL (Num i DIV 8) ws))
                                   (Num i DIV 8) ws)) s.refs of
          | NONE => NONE
          | SOME s' => SOME (s with refs := s', Rval Unitv))
       else NONE
     | _ => NONE)
  | (Src CopyStrStr, [Litv(StrLit str);Litv(IntLit off);Litv(IntLit len)]) =>
      SOME (s,
      (case copy_array (explode str,off) len NONE of
        NONE => Rerr (Rraise subscript_exn_v)
      | SOME cs => Rval (Litv(StrLit(implode cs)))))
  | (Src CopyStrAw8, [Litv(StrLit str);Litv(IntLit off);Litv(IntLit len);
                  Loc _ dst;Litv(IntLit dstoff)]) =>
      (case store_lookup dst s.refs of
        SOME (W8array ws) =>
          (case copy_array (explode str,off) len (SOME(ws_to_chars ws,dstoff)) of
            NONE => SOME (s, Rerr (Rraise subscript_exn_v))
          | SOME cs =>
            (case store_assign dst (W8array (chars_to_ws cs)) s.refs of
              SOME s' =>  SOME (s with refs := s', Rval Unitv)
            | _ => NONE))
      | _ => NONE)
  | (Src CopyAw8Str, [Loc _ src;Litv(IntLit off);Litv(IntLit len)]) =>
    (case store_lookup src s.refs of
      SOME (W8array ws) =>
      SOME (s,
        (case copy_array (ws,off) len NONE of
          NONE => Rerr (Rraise subscript_exn_v)
        | SOME ws => Rval (Litv(StrLit(implode (ws_to_chars ws))))))
    | _ => NONE)
  | (Src CopyAw8Aw8, [Loc _ src;Litv(IntLit off);Litv(IntLit len);
                  Loc _ dst;Litv(IntLit dstoff)]) =>
    (case (store_lookup src s.refs, store_lookup dst s.refs) of
      (SOME (W8array ws), SOME (W8array ds)) =>
        (case copy_array (ws,off) len (SOME(ds,dstoff)) of
          NONE => SOME (s, Rerr (Rraise subscript_exn_v))
        | SOME ws =>
            (case store_assign dst (W8array ws) s.refs of
              SOME s' => SOME (s with refs := s', Rval Unitv)
            | _ => NONE))
    | _ => NONE)
  | (Src CopyVecVec, [Vectorv vs;Litv(IntLit off);Litv(IntLit len)]) =>
      SOME (s,
      (case copy_array (vs,off) len NONE of
        NONE => Rerr (Rraise subscript_exn_v)
      | SOME cs => Rval (Vectorv cs)))
  | (Src CopyVecArr, [Vectorv vs;Litv(IntLit off);Litv(IntLit len);
                  Loc _ dst;Litv(IntLit dstoff)]) =>
      (case store_lookup dst s.refs of
        SOME (Varray ws) =>
          (case copy_array (vs,off) len (SOME(ws,dstoff)) of
            NONE => SOME (s, Rerr (Rraise subscript_exn_v))
          | SOME cs =>
            (case store_assign dst (Varray cs) s.refs of
              SOME s' =>  SOME (s with refs := s', Rval Unitv)
            | _ => NONE))
      | _ => NONE)
  | (Src CopyArrVec, [Loc _ src;Litv(IntLit off);Litv(IntLit len)]) =>
    (case store_lookup src s.refs of
      SOME (Varray ws) =>
      SOME (s,
        (case copy_array (ws,off) len NONE of
          NONE => Rerr (Rraise subscript_exn_v)
        | SOME ws => Rval (Vectorv ws)))
    | _ => NONE)
  | (Src CopyArrArr, [Loc _ src;Litv(IntLit off);Litv(IntLit len);
                  Loc _ dst;Litv(IntLit dstoff)]) =>
    (case (store_lookup src s.refs, store_lookup dst s.refs) of
      (SOME (Varray ws), SOME (Varray ds)) =>
        (case copy_array (ws,off) len (SOME(ds,dstoff)) of
          NONE => SOME (s, Rerr (Rraise subscript_exn_v))
        | SOME ws =>
            (case store_assign dst (Varray ws) s.refs of
              SOME s' => SOME (s with refs := s', Rval Unitv)
            | _ => NONE))
    | _ => NONE)
  | (Src XorAw8Str_unsafe, [Loc _ dst; Litv (StrLit str_arg)]) =>
    (case store_lookup dst s.refs of
     | SOME (W8array ds) =>
         (case xor_bytes (MAP (n2w o ORD) (explode str_arg)) ds of
          | NONE => NONE
          | SOME new_bs =>
              (case store_assign dst (W8array new_bs) s.refs of
               | NONE => NONE
               | SOME s' => SOME (s with refs := s', Rval Unitv)))
     | _ => NONE)
  | (Src Implode, [v]) =>
    (case v_to_char_list v of
     | SOME ls =>
       SOME (s, Rval (Litv (StrLit (implode ls))))
     | NONE => NONE)
  | (Src Explode, [Litv (StrLit str)]) =>
    (SOME (s, Rval (list_to_v (MAP (\c. Litv (Char c)) (explode str)))))
  | (Src Strsub, [Litv (StrLit str); Litv (IntLit i)]) =>
    if i < 0 then
      SOME (s, Rerr (Rraise subscript_exn_v))
    else
      let n = (Num (ABS i)) in
        if n >= strlen str then
          SOME (s, Rerr (Rraise subscript_exn_v))
        else
          SOME (s, Rval (Litv (Char (strsub str n))))
  | (Src Strsub_unsafe, [Litv (StrLit str); Litv (IntLit i)]) =>
    if 0 ≤ i ∧ Num i < strlen str then
      SOME (s, Rval (Litv (Char (strsub str (Num i)))))
    else
      NONE
  | (Src StrScanEq, [Litv (IntLit start); Litv (IntLit end); Litv (Char c); Litv (StrLit str)]) =>
        if 0 ≤ start ∧ start ≤ &strlen str ∧ 0 ≤ end ∧ end ≤ &strlen str then
          SOME (s, Rval (Litv (IntLit (&scan_eq (Num start) (Num end) c str))))
        else SOME (s, Rerr (Rraise subscript_exn_v))
  | (Src StrScanNeq, [Litv (IntLit start); Litv (IntLit end); Litv (Char c); Litv (StrLit str)]) =>
        if 0 ≤ start ∧ start ≤ &strlen str ∧ 0 ≤ end ∧ end ≤ &strlen str then
          SOME (s, Rval (Litv (IntLit (&scan_neq (Num start) (Num end) c str))))
        else SOME (s, Rerr (Rraise subscript_exn_v))
  | (Src Strlen, [Litv (StrLit str)]) =>
    SOME (s, Rval (Litv(IntLit(int_of_num(strlen str)))))
  | (Src Strcat, [v]) =>
      (case v_to_list v of
        SOME vs =>
          (case vs_to_string vs of
            SOME str =>
              SOME (s, Rval (Litv(StrLit str)))
          | _ => NONE)
      | _ => NONE)
  | (Src VfromList, [v]) =>
    (case v_to_list v of
     | SOME vs =>
       SOME (s, Rval (Vectorv vs))
     | NONE => NONE)
  | (Src Vsub, [Vectorv vs; Litv (IntLit i)]) =>
    if i < 0 then
      SOME (s, Rerr (Rraise subscript_exn_v))
    else
      let n = (Num (ABS i)) in
        if n >= LENGTH vs then
          SOME (s, Rerr (Rraise subscript_exn_v))
        else
          SOME (s, Rval (EL n vs))
  | (Src Vsub_unsafe, [Vectorv vs; Litv (IntLit i)]) =>
    if 0 ≤ i ∧ Num i < LENGTH vs then
      SOME (s, Rval (EL (Num i) vs))
    else
      NONE
  | (Src Vlength, [Vectorv vs]) =>
    SOME (s, Rval (Litv (IntLit (int_of_num (LENGTH vs)))))
  | (Src Aalloc, [Litv (IntLit n); v]) =>
    if n < 0 then
      SOME (s, Rerr (Rraise subscript_exn_v))
    else
      let (s',lnum) =
        store_alloc (Varray (REPLICATE (Num (ABS n)) v)) s.refs
      in
        SOME (s with refs := s', Rval (Loc T lnum))
  | (Src AallocFixed, vs) =>
    let (s',lnum) =
      store_alloc (Varray vs) s.refs
    in
      SOME (s with refs := s', Rval (Loc T lnum))
  | (Src Asub, [Loc _ lnum; Litv (IntLit i)]) =>
    (case store_lookup lnum s.refs of
     | SOME (Varray vs) =>
     if i < 0 then
       SOME (s, Rerr (Rraise subscript_exn_v))
     else
       let n = (Num (ABS i)) in
         if n >= LENGTH vs then
           SOME (s, Rerr (Rraise subscript_exn_v))
         else
           SOME (s, Rval (EL n vs))
     | _ => NONE)
  | (Src Asub_unsafe, [Loc _ lnum; Litv (IntLit i)]) =>
    (case store_lookup lnum s.refs of
     | SOME (Varray vs) =>
     if i < 0 then
       NONE
     else
       let n = (Num (ABS i)) in
         if n >= LENGTH vs then
           NONE
         else
           SOME (s, Rval (EL n vs))
     | _ => NONE)
  | (Src Alength, [Loc _ n]) =>
      (case store_lookup n s.refs of
       | SOME (Varray ws) =>
         SOME (s,Rval (Litv (IntLit(int_of_num(LENGTH ws)))))
       | _ => NONE)
  | (Src Aupdate, [Loc _ lnum; Litv (IntLit i); v]) =>
    (case store_lookup lnum s.refs of
     | SOME (Varray vs) =>
     if i < 0 then
       SOME (s, Rerr (Rraise subscript_exn_v))
     else
       let n = (Num (ABS i)) in
         if n >= LENGTH vs then
           SOME (s, Rerr (Rraise subscript_exn_v))
         else
           (case store_assign lnum (Varray (LUPDATE v n vs)) s.refs of
            | NONE => NONE
            | SOME s' => SOME (s with refs := s', Rval Unitv))
     | _ => NONE)
  | (Src Aupdate_unsafe, [Loc _ lnum; Litv (IntLit i); v]) =>
    (case store_lookup lnum s.refs of
     | SOME (Varray vs) =>
     if i < 0 then
       NONE
     else
       let n = (Num (ABS i)) in
         if n >= LENGTH vs then
           NONE
         else
           (case store_assign lnum (Varray (LUPDATE v n vs)) s.refs of
            | NONE => NONE
            | SOME s' => SOME (s with refs := s', Rval Unitv))
     | _ => NONE)
  | (Src ListAppend, [x1; x2]) =>
    (case (v_to_list x1, v_to_list x2) of
     | (SOME xs, SOME ys) => SOME (s, Rval (list_to_v (xs ++ ys)))
     | _ => NONE)
  | (Src ConfigGC, [Litv (IntLit n1); Litv (IntLit n2)]) =>
       SOME (s, Rval Unitv)
  | (Src (FFI n), [Litv(StrLit conf); Loc _ lnum]) =>
    (case store_lookup lnum s.refs of
     | SOME (W8array ws) =>
       (case call_FFI s.ffi (ExtCall n) (MAP (λc. n2w(ORD c)) (explode conf)) ws of
        | FFI_final outcome => SOME(s, Rerr (Rabort (Rffi_error outcome)))
        | FFI_return t' ws' =>
          (case store_assign lnum (W8array ws') s.refs of
           | SOME s' => SOME (s with <| refs := s'; ffi := t'|>, Rval Unitv)
           | NONE => NONE))
     | _ => NONE)
  | (Src Opapp, _) => NONE (* handled specially in evaluate *)
  | (Src Eval, _) => NONE (* handled specially in evaluate *)
  | (Src (ThunkOp th_op), vs) =>
     (case (th_op,vs) of
      | (AllocThunk m, [v]) =>
          (if bad_thunk_update m v s.refs then NONE else
           let (r,n) = store_alloc (Thunk m v) s.refs in
             SOME (s with refs := r, Rval (Loc F n)))
      | (UpdateThunk m, [Loc F lnum; v]) =>
          (if bad_thunk_update m v s.refs then NONE else
           case store_assign lnum (Thunk m v) s.refs of
           | SOME r => SOME (s with refs := r, Rval (Conv NONE []))
           | NONE => NONE)
      | _ => NONE)
  | (Src _, _) => NONE (* remaining ast ops have no semantics in flatLang *)
  | (GlobalVarAlloc n, []) =>
    SOME (s with globals := s.globals ++ REPLICATE n NONE, Rval Unitv)
  | (GlobalVarInit n, [v]) =>
    if n < LENGTH s.globals ∧ IS_NONE (EL n s.globals) then
      SOME (s with globals := LUPDATE (SOME v) n s.globals, Rval Unitv)
    else
      NONE
  | (GlobalVarLookup n, []) =>
    if n < LENGTH s.globals ∧ IS_SOME (EL n s.globals) then
      SOME (s, Rval (THE (EL n s.globals)))
    else
      NONE
  | (TagLenEq n l, [Conv (SOME (tag,ty)) xs]) =>
    SOME (s, Rval (Boolv (encode_ctor_tag tag ty = n /\ LENGTH xs = l)))
  | (LenEq l, [Conv _ xs]) =>
    SOME (s, Rval (Boolv (LENGTH xs = l)))
  | (El n, [Conv _ vs]) =>
    (if n < LENGTH vs then SOME (s, Rval (EL n vs)) else NONE)
  | (El n, [Loc _ p]) =>
    (if n <> 0 then NONE else
       case store_lookup p s.refs of
       | SOME (Refv v) => SOME (s,Rval v)
       | _ => NONE)
  | (Id, [v1]) =>
    SOME (s, Rval v1)
  | _ => NONE -/
def do_app (s : state κ φ) (o : op) (vs : List v) : Option (state κ φ × result v v) :=
    match o, vs with
    | Src Equality, [x, y] =>
      match do_cmp x y with
      | Cmp_type_error => none
      | Cmp_val n => some (s, Rval (Boolv (n = 0)))
    | Src PolyCompare, [x, y] =>
      match do_cmp x y with
      | Cmp_type_error => none
      | Cmp_val n => some (s, Rval (Litv (IntLit n)))
    | Src PtrEq, [x, y] =>
      match do_cmp x y with
      | Cmp_type_error => none
      | Cmp_val n =>
        some ({ s with ptr_eq_oracle := UPDATE 0 (shift_seq 1 (s.ptr_eq_oracle 0)) s.ptr_eq_oracle },
              Rval (Boolv (n = 0 ∧ s.ptr_eq_oracle 0 0)))
    | Src (Test tst ty), [x, y] =>
      match do_test tst ty x y with
      | Eq_type_error => none
      | Eq_val b => some (s, Rval (Boolv b))
    | Src (Arith a ty), xs =>
      let ys := MAP flat_to_v xs
      if EVERY (semanticPrimitives.check_type ty) ys then
        match do_arith a ty ys with
        | some (.inr r) => some (s, Rval (v_to_flat r))
        | some (.inl _) => some (s, Rerr (Rraise div_exn_v))
        | none => none
      else none
    | Src (UnsafeIndexArith a), Litv (IntLit i) :: Litv (IntLit j) :: ws =>
      match backendProps.unsafe_index_bound (index_witness_length s.refs) ws with
      | none => none
      | some b =>
        if index_in_bounds b i ∧ index_in_bounds b j then
          match do_arith a IntT [.Litv (IntLit i), .Litv (IntLit j)] with
          | some (.inr (.Litv (IntLit n))) =>
            if index_in_bounds b n then some (s, Rval (Litv (IntLit n))) else none
          | some (.inl _) => some (s, Rerr (Rraise div_exn_v))
          | _ => none
        else none
    | Src (UnsafeIndexTest tst), Litv (IntLit i) :: Litv (IntLit j) :: ws =>
      match backendProps.unsafe_index_bound (index_witness_length s.refs) ws with
      | none => none
      | some b =>
        if index_in_bounds b i ∧ index_in_bounds b j then
          match semanticPrimitives.do_test tst IntT (.Litv (IntLit i)) (.Litv (IntLit j)) with
          | Eq_val r => some (s, Rval (Boolv r))
          | Eq_type_error => none
        else none
    | Src (FromTo ty1 ty2), [x] =>
      let y := flat_to_v x
      if semanticPrimitives.check_type ty1 y then
        match do_conversion y ty1 ty2 with
        | some (.inr r) => some (s, Rval (v_to_flat r))
        | some (.inl _) => some (s, Rerr (Rraise chr_exn_v))
        | none => none
      else none
    | Src ListAppend, [x1, x2] =>
      match v_to_list x1, v_to_list x2 with
      | some xs, some ys => some (s, Rval (list_to_v (xs ++ ys)))
      | _, _ => none
    | Src Opassign, [Loc _ lnum, x] =>
      match store_assign lnum (Refv x) s.refs with
      | some s' => some ({ s with refs := s' }, Rval Unitv)
      | none => none
    | Src Opref, [x] =>
      let (s', n) := store_alloc (Refv x) s.refs
      some ({ s with refs := s' }, Rval (Loc True n))
    | Src Aw8alloc, [Litv (IntLit n), Litv (Word8 w)] =>
      if n < (0 : Int) then some (s, Rerr (Rraise subscript_exn_v))
      else
        let (s', lnum) := store_alloc (W8array (REPLICATE (Num (ABS (I n))) w)) s.refs
        some ({ s with refs := s' }, Rval (Loc True lnum))
    | Src Aw8sub, [Loc _ lnum, Litv (IntLit i)] =>
      match store_lookup lnum s.refs with
      | some (W8array ws) =>
        if i < (0 : Int) then some (s, Rerr (Rraise subscript_exn_v))
        else
          let n := Num (ABS (I i))
          if n ≥ LENGTH ws then some (s, Rerr (Rraise subscript_exn_v))
          else some (s, Rval (Litv (Word8 (EL n ws))))
      | _ => none
    | Src Aw8sub_unsafe, [Loc _ lnum, Litv (IntLit i)] =>
      match store_lookup lnum s.refs with
      | some (W8array ws) =>
        if i < (0 : Int) then none
        else
          let n := Num (ABS (I i))
          if n ≥ LENGTH ws then none
          else some (s, Rval (Litv (Word8 (EL n ws))))
      | _ => none
    | Src Aw8ScanEq, [Litv (IntLit start), Litv (IntLit «end»), Litv (Word8 w), Loc _ lnum] =>
      match store_lookup lnum s.refs with
      | some (W8array ws) =>
        if 0 ≤ start ∧ start ≤ (LENGTH ws : Int) ∧ 0 ≤ «end» ∧ «end» ≤ (LENGTH ws : Int) then
          some (s, Rval (Litv (IntLit
            ((if Num «end» ≤ Num start then Num «end» else Num start +
              LENGTH (SPLITP (fun x => x = w) (DROP (Num start) (TAKE (Num «end») ws))).1 : Nat) : Int))))
        else some (s, Rerr (Rraise subscript_exn_v))
      | _ => none
    | Src Aw8ScanNeq, [Litv (IntLit start), Litv (IntLit «end»), Litv (Word8 w), Loc _ lnum] =>
      match store_lookup lnum s.refs with
      | some (W8array ws) =>
        if 0 ≤ start ∧ start ≤ (LENGTH ws : Int) ∧ 0 ≤ «end» ∧ «end» ≤ (LENGTH ws : Int) then
          some (s, Rval (Litv (IntLit
            ((if Num «end» ≤ Num start then Num «end» else Num start +
              LENGTH (SPLITP (fun x => x ≠ w) (DROP (Num start) (TAKE (Num «end») ws))).1 : Nat) : Int))))
        else some (s, Rerr (Rraise subscript_exn_v))
      | _ => none
    | Src Aw8length, [Loc _ n] =>
      match store_lookup n s.refs with
      | some (W8array ws) => some (s, Rval (Litv (IntLit (int_of_num (LENGTH ws)))))
      | _ => none
    | Src Aw8update, [Loc _ lnum, Litv (IntLit i), Litv (Word8 w)] =>
      match store_lookup lnum s.refs with
      | some (W8array ws) =>
        if i < (0 : Int) then some (s, Rerr (Rraise subscript_exn_v))
        else
          let n := Num (ABS (I i))
          if n ≥ LENGTH ws then some (s, Rerr (Rraise subscript_exn_v))
          else
            match store_assign lnum (W8array (LUPDATE w n ws)) s.refs with
            | none => none
            | some s' => some ({ s with refs := s' }, Rval Unitv)
      | _ => none
    | Src Aw8update_unsafe, [Loc _ lnum, Litv (IntLit i), Litv (Word8 w)] =>
      match store_lookup lnum s.refs with
      | some (W8array ws) =>
        if i < (0 : Int) then none
        else
          let n := Num (ABS (I i))
          if n ≥ LENGTH ws then none
          else
            match store_assign lnum (W8array (LUPDATE w n ws)) s.refs with
            | none => none
            | some s' => some ({ s with refs := s' }, Rval Unitv)
      | _ => none
    | Src Aw8subBit, [Loc _ lnum, Litv (IntLit i)] =>
      match store_lookup lnum s.refs with
      | some (W8array ws) =>
        if 0 ≤ i ∧ i < 8 * (LENGTH ws : Int) then
          some (s, Rval (Boolv (fcp_index (EL (Num i / 8) ws) (Num i % 8))))
        else some (s, Rerr (Rraise subscript_exn_v))
      | _ => none
    | Src Aw8updateBit, [Loc _ lnum, Litv (IntLit i), x] =>
      match store_lookup lnum s.refs with
      | some (W8array ws) =>
        if ¬ (x = Boolv True ∨ x = Boolv False) then none
        else if 0 ≤ i ∧ i < 8 * (LENGTH ws : Int) then
          match store_assign lnum
              (W8array (LUPDATE (FCP_UPDATE (Num i % 8) (x = Boolv True) (EL (Num i / 8) ws))
                (Num i / 8) ws)) s.refs with
          | none => none
          | some s' => some ({ s with refs := s' }, Rval Unitv)
        else some (s, Rerr (Rraise subscript_exn_v))
      | _ => none
    | Src Aw8subBit_unsafe, [Loc _ lnum, Litv (IntLit i)] =>
      match store_lookup lnum s.refs with
      | some (W8array ws) =>
        if 0 ≤ i ∧ i < 8 * (LENGTH ws : Int) then
          some (s, Rval (Boolv (fcp_index (EL (Num i / 8) ws) (Num i % 8))))
        else none
      | _ => none
    | Src Aw8updateBit_unsafe, [Loc _ lnum, Litv (IntLit i), x] =>
      match store_lookup lnum s.refs with
      | some (W8array ws) =>
        if 0 ≤ i ∧ i < 8 * (LENGTH ws : Int) ∧ (x = Boolv True ∨ x = Boolv False) then
          match store_assign lnum
              (W8array (LUPDATE (FCP_UPDATE (Num i % 8) (x = Boolv True) (EL (Num i / 8) ws))
                (Num i / 8) ws)) s.refs with
          | none => none
          | some s' => some ({ s with refs := s' }, Rval Unitv)
        else none
      | _ => none
    | Src CopyStrStr, [Litv (StrLit str), Litv (IntLit off), Litv (IntLit len)] =>
      some (s,
        match copy_array (explode str, off) len none with
        | none => Rerr (Rraise subscript_exn_v)
        | some cs => Rval (Litv (StrLit (implode cs))))
    | Src CopyStrAw8, [Litv (StrLit str), Litv (IntLit off), Litv (IntLit len), Loc _ dst, Litv (IntLit dstoff)] =>
      match store_lookup dst s.refs with
      | some (W8array ws) =>
        match copy_array (explode str, off) len (some (ws_to_chars ws, dstoff)) with
        | none => some (s, Rerr (Rraise subscript_exn_v))
        | some cs =>
          match store_assign dst (W8array (chars_to_ws cs)) s.refs with
          | some s' => some ({ s with refs := s' }, Rval Unitv)
          | _ => none
      | _ => none
    | Src CopyAw8Str, [Loc _ src, Litv (IntLit off), Litv (IntLit len)] =>
      match store_lookup src s.refs with
      | some (W8array ws) =>
        some (s,
          match copy_array (ws, off) len none with
          | none => Rerr (Rraise subscript_exn_v)
          | some ws => Rval (Litv (StrLit (implode (ws_to_chars ws)))))
      | _ => none
    | Src CopyAw8Aw8, [Loc _ src, Litv (IntLit off), Litv (IntLit len), Loc _ dst, Litv (IntLit dstoff)] =>
      match store_lookup src s.refs, store_lookup dst s.refs with
      | some (W8array ws), some (W8array ds) =>
        match copy_array (ws, off) len (some (ds, dstoff)) with
        | none => some (s, Rerr (Rraise subscript_exn_v))
        | some ws =>
          match store_assign dst (W8array ws) s.refs with
          | some s' => some ({ s with refs := s' }, Rval Unitv)
          | _ => none
      | _, _ => none
    | Src CopyVecVec, [Vectorv vs, Litv (IntLit off), Litv (IntLit len)] =>
      some (s,
        match copy_array (vs, off) len none with
        | none => Rerr (Rraise subscript_exn_v)
        | some cs => Rval (Vectorv cs))
    | Src CopyVecArr, [Vectorv vs, Litv (IntLit off), Litv (IntLit len), Loc _ dst, Litv (IntLit dstoff)] =>
      match store_lookup dst s.refs with
      | some (Varray ws) =>
        match copy_array (vs, off) len (some (ws, dstoff)) with
        | none => some (s, Rerr (Rraise subscript_exn_v))
        | some cs =>
          match store_assign dst (Varray cs) s.refs with
          | some s' => some ({ s with refs := s' }, Rval Unitv)
          | _ => none
      | _ => none
    | Src CopyArrVec, [Loc _ src, Litv (IntLit off), Litv (IntLit len)] =>
      match store_lookup src s.refs with
      | some (Varray ws) =>
        some (s,
          match copy_array (ws, off) len none with
          | none => Rerr (Rraise subscript_exn_v)
          | some ws => Rval (Vectorv ws))
      | _ => none
    | Src CopyArrArr, [Loc _ src, Litv (IntLit off), Litv (IntLit len), Loc _ dst, Litv (IntLit dstoff)] =>
      match store_lookup src s.refs, store_lookup dst s.refs with
      | some (Varray ws), some (Varray ds) =>
        match copy_array (ws, off) len (some (ds, dstoff)) with
        | none => some (s, Rerr (Rraise subscript_exn_v))
        | some ws =>
          match store_assign dst (Varray ws) s.refs with
          | some s' => some ({ s with refs := s' }, Rval Unitv)
          | _ => none
      | _, _ => none
    | Src XorAw8Str_unsafe, [Loc _ dst, Litv (StrLit str_arg)] =>
      match store_lookup dst s.refs with
      | some (W8array bs) =>
        match xor_bytes (MAP (n2w ∘ ORD) (explode str_arg)) bs with
        | none => none
        | some new_bs =>
          match store_assign dst (W8array new_bs) s.refs with
          | none => none
          | some s' => some ({ s with refs := s' }, Rval Unitv)
      | _ => none
    | Src Implode, [x] =>
      match v_to_char_list x with
      | some ls => some (s, Rval (Litv (StrLit (implode ls))))
      | none => none
    | Src Explode, [x] =>
      match x with
      | Litv (StrLit str) => some (s, Rval (list_to_v (MAP (fun c => Litv (.Char c)) (explode str))))
      | _ => none
    | Src Strsub, [Litv (StrLit str), Litv (IntLit i)] =>
      if i < (0 : Int) then some (s, Rerr (Rraise subscript_exn_v))
      else
        let n := Num (ABS (I i))
        if n ≥ strlen str then some (s, Rerr (Rraise subscript_exn_v))
        else some (s, Rval (Litv (.Char (strsub str n))))
    | Src Strsub_unsafe, [Litv (StrLit str), Litv (IntLit i)] =>
      if (0 : Int) ≤ i ∧ Num i < strlen str then
        some (s, Rval (Litv (.Char (strsub str (Num i)))))
      else none
    | Src StrScanEq, [Litv (IntLit start), Litv (IntLit «end»), Litv (.Char c), Litv (StrLit str)] =>
      if 0 ≤ start ∧ start ≤ (strlen str : Int) ∧ 0 ≤ «end» ∧ «end» ≤ (strlen str : Int) then
        some (s, Rval (Litv (IntLit (scan_eq (Num start) (Num «end») c str : Int))))
      else some (s, Rerr (Rraise subscript_exn_v))
    | Src StrScanNeq, [Litv (IntLit start), Litv (IntLit «end»), Litv (.Char c), Litv (StrLit str)] =>
      if 0 ≤ start ∧ start ≤ (strlen str : Int) ∧ 0 ≤ «end» ∧ «end» ≤ (strlen str : Int) then
        some (s, Rval (Litv (IntLit (scan_neq (Num start) (Num «end») c str : Int))))
      else some (s, Rerr (Rraise subscript_exn_v))
    | Src Strlen, [Litv (StrLit str)] => some (s, Rval (Litv (IntLit (int_of_num (strlen str)))))
    | Src Strcat, [x] =>
      match v_to_list x with
      | some vs =>
        match vs_to_string vs with
        | some str => some (s, Rval (Litv (StrLit str)))
        | _ => none
      | _ => none
    | Src VfromList, [x] =>
      match v_to_list x with
      | some vs => some (s, Rval (Vectorv vs))
      | none => none
    | Src Vsub_unsafe, [Vectorv vs, Litv (IntLit i)] =>
      if (0 : Int) ≤ i ∧ Num i < LENGTH vs then some (s, Rval (EL (Num i) vs))
      else none
    | Src Vsub, [Vectorv vs, Litv (IntLit i)] =>
      if i < (0 : Int) then some (s, Rerr (Rraise subscript_exn_v))
      else
        let n := Num (ABS (I i))
        if n ≥ LENGTH vs then some (s, Rerr (Rraise subscript_exn_v))
        else some (s, Rval (EL n vs))
    | Src Vlength, [Vectorv vs] => some (s, Rval (Litv (IntLit (int_of_num (LENGTH vs)))))
    | Src Aalloc, [Litv (IntLit n), x] =>
      if n < (0 : Int) then some (s, Rerr (Rraise subscript_exn_v))
      else
        let (s', lnum) := store_alloc (Varray (REPLICATE (Num (ABS (I n))) x)) s.refs
        some ({ s with refs := s' }, Rval (Loc True lnum))
    | Src AallocFixed, vs =>
      let (s', lnum) := store_alloc (Varray vs) s.refs
      some ({ s with refs := s' }, Rval (Loc True lnum))
    | Src Asub, [Loc _ lnum, Litv (IntLit i)] =>
      match store_lookup lnum s.refs with
      | some (Varray vs) =>
        if i < (0 : Int) then some (s, Rerr (Rraise subscript_exn_v))
        else
          let n := Num (ABS (I i))
          if n ≥ LENGTH vs then some (s, Rerr (Rraise subscript_exn_v))
          else some (s, Rval (EL n vs))
      | _ => none
    | Src Asub_unsafe, [Loc _ lnum, Litv (IntLit i)] =>
      match store_lookup lnum s.refs with
      | some (Varray vs) =>
        if i < (0 : Int) then none
        else
          let n := Num (ABS (I i))
          if n ≥ LENGTH vs then none
          else some (s, Rval (EL n vs))
      | _ => none
    | Src Alength, [Loc _ n] =>
      match store_lookup n s.refs with
      | some (Varray ws) => some (s, Rval (Litv (IntLit (int_of_num (LENGTH ws)))))
      | _ => none
    | Src Aupdate, [Loc _ lnum, Litv (IntLit i), x] =>
      match store_lookup lnum s.refs with
      | some (Varray vs) =>
        if i < (0 : Int) then some (s, Rerr (Rraise subscript_exn_v))
        else
          let n := Num (ABS (I i))
          if n ≥ LENGTH vs then some (s, Rerr (Rraise subscript_exn_v))
          else
            match store_assign lnum (Varray (LUPDATE x n vs)) s.refs with
            | none => none
            | some s' => some ({ s with refs := s' }, Rval Unitv)
      | _ => none
    | Src Aupdate_unsafe, [Loc _ lnum, Litv (IntLit i), x] =>
      match store_lookup lnum s.refs with
      | some (Varray vs) =>
        if i < (0 : Int) then none
        else
          let n := Num (ABS (I i))
          if n ≥ LENGTH vs then none
          else
            match store_assign lnum (Varray (LUPDATE x n vs)) s.refs with
            | none => none
            | some s' => some ({ s with refs := s' }, Rval Unitv)
      | _ => none
    | Src ConfigGC, [Litv (IntLit _), Litv (IntLit _)] => some (s, Rval Unitv)
    | Src (FFI n), [Litv (StrLit conf), Loc _ lnum] =>
      match store_lookup lnum s.refs with
      | some (W8array ws) =>
        match call_FFI s.ffi (ExtCall n) (MAP (n2w ∘ ORD) (explode conf)) ws with
        | FFI_return t' ws' =>
          match store_assign lnum (W8array ws') s.refs with
          | some s' => some ({ s with refs := s', ffi := t' }, Rval Unitv)
          | none => none
        | FFI_final outcome => some (s, Rerr (Rabort (Rffi_error outcome)))
      | _ => none
    | Src (ThunkOp (AllocThunk m)), [x] =>
      if bad_thunk_update m x s.refs then none else
        let (r, n) := store_alloc (.Thunk m x) s.refs
        some ({ s with refs := r }, Rval (Loc False n))
    | Src (ThunkOp (UpdateThunk m)), [Loc b n, x] =>
      if b ∨ bad_thunk_update m x s.refs then none else
        match store_assign n (.Thunk m x) s.refs with
        | some r => some ({ s with refs := r }, Rval (Conv none []))
        | none => none
    | GlobalVarAlloc n, [] =>
      some ({ s with globals := s.globals ++ REPLICATE n none }, Rval Unitv)
    | GlobalVarInit n, [x] =>
      if n < LENGTH s.globals ∧ IS_NONE (EL n s.globals) then
        some ({ s with globals := LUPDATE (some x) n s.globals }, Rval Unitv)
      else none
    | GlobalVarLookup n, [] =>
      if n < LENGTH s.globals ∧ IS_SOME (EL n s.globals) then
        some (s, Rval (THE (EL n s.globals)))
      else none
    | TagLenEq n l, [Conv (some (tag, ty)) xs] =>
      some (s, Rval (Boolv (encode_ctor_tag tag ty = n ∧ LENGTH xs = l)))
    | LenEq l, [Conv _ xs] => some (s, Rval (Boolv (LENGTH xs = l)))
    | El n, [Conv _ xs] => if n < LENGTH xs then some (s, Rval (EL n xs)) else none
    | El n, [Loc _ p] =>
      if n ≠ 0 then none else
        match store_lookup p s.refs with
        | some (Refv x) => some (s, Rval x)
        | _ => none
    | .Id, [x] => some (s, Rval x)
    | _, _ => none

/- HOL4: (do_if v e1 e2 =
  if v = Boolv T then
    SOME e1
  else if v = Boolv F then
    SOME e2
  else
      NONE) -/
def do_if {α : Type} (x : v) (e1 e2 : α) :=
  if x = Boolv True then some e1 else if x = Boolv False then some e2 else none

/- HOL4: do_if v e1 e2 = SOME e ⇒ e = e1 ∨ e = e2 -/
theorem do_if_either_or {α : Type} (x : v) (e1 e2 e : α) :
    do_if x e1 e2 = some e → e = e1 ∨ e = e2 := by
  unfold do_if
  intro h
  split at h
  · exact Or.inl (Option.some.inj h).symm
  · split at h
    · exact Or.inr (Option.some.inj h).symm
    · contradiction

/- HOL4: ( (* exception constructors *)
    pmatch_stamps_ok (SOME (cn, NONE)) (SOME (cn', NONE)) n_ps n_vs) ∧
  ( (* constructors *)
        ty_id = ty_id' ∧ MEM (cn, n_ps) ctor_set ∧ MEM (cn', n_vs) ctor_set
  ==> pmatch_stamps_ok (SOME (cn, (SOME (ty_id, ctor_set))))
    (SOME (cn', SOME ty_id')) n_ps n_vs) ∧
  ( (* tuples *)
    n_ps = n_vs
  ==> pmatch_stamps_ok NONE NONE n_ps n_vs) -/
inductive pmatch_stamps_ok {α β γ : Type} :
    Option (α × Option (β × List (α × γ))) → Option (α × Option β) → γ → γ → Prop where
  | exn {c d n m} : pmatch_stamps_ok (some (c, none)) (some (d, none)) n m
  | ctor {c d t u cs n m} : t = u → MEM (c, n) cs → MEM (d, m) cs →
      pmatch_stamps_ok (some (c, some (t, cs))) (some (d, some u)) n m
  | tuple {n m} : n = m → pmatch_stamps_ok none none n m

/- HOL4: (pmatch s (Pvar x) v' bindings =
    (Match ((x,v') :: bindings))) ∧
  (pmatch s flatLang$Pany v' bindings = Match bindings) ∧
  (pmatch s (Plit l) (Litv l') bindings =
    if l = l' then
      Match bindings
    else if lit_same_type l l' then
      No_match
    else
      Match_type_error) ∧
  (pmatch s (Pcon stmp ps) (Conv stmp' vs) bindings =
    if ~ pmatch_stamps_ok stmp stmp' (LENGTH ps) (LENGTH vs) then
      Match_type_error
    else if OPTION_MAP FST stmp = OPTION_MAP FST stmp' ∧
       LENGTH ps = LENGTH vs then
      pmatch_list s ps vs bindings
    else
      No_match) ∧
  (pmatch s (Pas p i) v bindings =
    pmatch s p v ((i,v)::bindings)) ∧
  (pmatch s (Pref p) (Loc _ lnum) bindings =
    case store_lookup lnum s.refs of
    | SOME (Refv v) => pmatch s p v bindings
    | _ => Match_type_error) ∧
  (pmatch _ _ _ bindings = Match_type_error) ∧
  (pmatch_list s [] [] bindings = Match bindings) ∧
  (pmatch_list s (p::ps) (v::vs) bindings =
    case pmatch s p v bindings of
    | Match_type_error => Match_type_error
    | Match bindings' => pmatch_list s ps vs bindings'
    | No_match =>
      case pmatch_list s ps vs bindings of
      | Match_type_error => Match_type_error
      | _ => No_match) ∧
  (pmatch_list s _ _ bindings = Match_type_error) -/
mutual
def pmatch (s : state κ φ) : pat → v → List (varN × v) → match_result (List (varN × v))
  | Pvar x, y, bs => Match ((x, y) :: bs)
  | Pany, _, bs => Match bs
  | Plit l, Litv r, bs =>
    if l = r then Match bs else if lit_same_type l r then No_match else Match_type_error
  | Pcon c ps, Conv d xs, bs =>
    if ¬pmatch_stamps_ok c d (LENGTH ps) (LENGTH xs) then Match_type_error
    else if OPTION_MAP Prod.fst c = OPTION_MAP Prod.fst d ∧ LENGTH ps = LENGTH xs then
      pmatch_list s ps xs bs
    else No_match
  | Pas p i, x, bs => pmatch s p x ((i, x) :: bs)
  | Pref p, Loc _ n, bs =>
    match store_lookup n s.refs with
    | some (Refv x) => pmatch s p x bs
    | _ => Match_type_error
  | _, _, _ => Match_type_error

/- HOL4: (pmatch_list s [] [] bindings = Match bindings) ∧
  (pmatch_list s (p::ps) (v::vs) bindings =
    case pmatch s p v bindings of
    | Match_type_error => Match_type_error
    | Match bindings' => pmatch_list s ps vs bindings'
    | No_match =>
      case pmatch_list s ps vs bindings of
      | Match_type_error => Match_type_error
      | _ => No_match) ∧
  (pmatch_list s _ _ bindings = Match_type_error) -/
def pmatch_list (s : state κ φ) : List pat → List v → List (varN × v) → match_result (List (varN × v))
  | [], [], bs => Match bs
  | p :: ps, x :: xs, bs =>
    match pmatch s p x bs with
    | Match_type_error => Match_type_error
    | Match bs' => pmatch_list s ps xs bs'
    | No_match =>
      match pmatch_list s ps xs bs with
      | Match_type_error => Match_type_error
      | _ => No_match
  | _, _, _ => Match_type_error
end

/- HOL4: pmatch_rows [] s v = No_match /\
  pmatch_rows ((p,e)::pes) s v =
    case pmatch s p v [] of
    | Match_type_error => Match_type_error
    | No_match => pmatch_rows pes s v
    | Match env =>
       case pmatch_rows pes s v of
       | Match_type_error => Match_type_error
       | _ => Match (env, p, e) -/
def pmatch_rows {α : Type} : List (pat × α) → state κ φ → v →
    match_result (List (varN × v) × pat × α)
  | [], _, _ => No_match
  | (p, e) :: pes, s, x =>
    match pmatch s p x [] with
    | Match_type_error => Match_type_error
    | No_match => pmatch_rows pes s x
    | Match env =>
      match pmatch_rows pes s x with
      | Match_type_error => Match_type_error
      | _ => Match (env, p, e)

/- HOL4: dec_clock s = s with clock := s.clock -1 -/
def dec_clock (s : state κ φ) := { s with clock := s.clock - 1 }

/- HOL4: fix_clock s (s1,res) = (s1 with clock := MIN s.clock s1.clock,res) -/
def fix_clock {κ' φ' α : Type} (s : state κ φ) (r : state κ' φ' × α) : state κ' φ' × α :=
  ({ r.1 with clock := min s.clock r.1.clock }, r.2)

/- HOL4: fix_clock s x = (s1,res) ==> s1.clock <= s.clock -/
theorem fix_clock_IMP {κ' φ' α : Type} (s : state κ φ) (x : state κ' φ' × α)
    (s1 : state κ' φ') (res : α) :
    fix_clock s x = (s1, res) → s1.clock ≤ s.clock := by
  intro h
  have he := congrArg (fun p => p.1.clock) h
  simp only [fix_clock] at he
  omega

/- HOL4: do_eval (vs :v list) eval_config =
  (case vs of
    | [v1; v2] =>
      (case (v_to_mlstring v1, v_to_words v2) of
       | (SOME bytes, SOME data) =>
         let (st,decs) = eval_config.compile_oracle 0 in
         let new_oracle = shift_seq 1 eval_config.compile_oracle in
         (case eval_config.compile st decs of
          | SOME (bytes',data',st') =>
            if bytes = bytes' ∧ data = data' ∧ decs <> [] ∧
                FST (new_oracle 0) = st' then
              SOME (decs, eval_config with compile_oracle := new_oracle, Unitv)
            else NONE
          | _ => NONE)
       | _ => NONE)
    | _ => NONE) -/
def do_eval (vs : List v) (ec : install_config κ) : Option (List exp × install_config κ × v) :=
  match vs with
  | [x, y] =>
    match v_to_mlstring x, v_to_words y with
    | some bytes, some data =>
      let (st, decs) := ec.compile_oracle 0
      let next := shift_seq 1 ec.compile_oracle
      match ec.compile st decs with
      | some (bytes', data', st') =>
        if bytes = bytes' ∧ data = data' ∧ decs ≠ [] ∧ (next 0).1 = st' then
          some (decs, { ec with compile_oracle := next }, Unitv)
        else none
      | _ => none
    | _, _ => none
  | _ => none

/- HOL4: AppUnit x = flatLang$App None (Src Opapp) [x; Con None NONE []] -/
def AppUnit (x : exp) := App .None (Src Opapp) [x, Con .None none []]

/- HOL4: exp_alt_size (Raise a0 a1) = 1 + (tra_size a0 + exp_alt_size a1) ∧
  exp_alt_size (Handle a0 a1 a2) =
  1 + (tra_size a0 + (exp_alt_size a1 + exp3_alt_size a2)) ∧
  exp_alt_size (Lit a0 a1) = 1 + (tra_size a0 + lit_size a1) ∧
  exp_alt_size (Con a0 a1 a2) =
  1 +
  (tra_size a0 +
   (option_size (pair_size (λx. x) (option_size (λx. x))) a1 +
    exp6_alt_size a2)) ∧
  exp_alt_size (Var_local a0 a1) = 1 + (tra_size a0 + mlstring_size a1) ∧
  exp_alt_size (Fun a0 a1 a2) =
  1 + (mlstring_size a0 + (mlstring_size a1 + exp_alt_size a2)) ∧
  exp_alt_size (App a0 a1 a2) =
  1 + (tra_size a0 + (op_size a1 + exp6_alt_size a2))
    + (if a1 = Src (ThunkOp ForceThunk) then 100 else 0) ∧
  exp_alt_size (If a0 a1 a2 a3) =
  1 + (tra_size a0 + (exp_alt_size a1 + (exp_alt_size a2 + exp_alt_size a3))) ∧
  exp_alt_size (Mat a0 a1 a2) =
  1 + (tra_size a0 + (exp_alt_size a1 + exp3_alt_size a2)) ∧
  exp_alt_size (Let a0 a1 a2 a3) =
  1 +
  (tra_size a0 +
   (option_size mlstring_size a1 + (exp_alt_size a2 + exp_alt_size a3))) ∧
  exp_alt_size (Letrec a0 a1 a2) =
  1 + (mlstring_size a0 + (exp1_alt_size a1 + exp_alt_size a2)) ∧
  exp_alt_size (Tick a0 a1) = 1 + (tra_size a0 + exp_alt_size a1) ∧
  exp1_alt_size [] = 0 ∧
  exp1_alt_size (a0::a1) = 1 + (exp2_alt_size a0 + exp1_alt_size a1) ∧
  exp2_alt_size (a0,a1) = 1 + (mlstring_size a0 + exp4_alt_size a1) ∧
  exp3_alt_size [] = 0 ∧
  exp3_alt_size (a0::a1) = 1 + (exp5_alt_size a0 + exp3_alt_size a1) ∧
  exp4_alt_size (a0,a1) = 1 + (mlstring_size a0 + exp_alt_size a1) ∧
  exp5_alt_size (a0,a1) = 1 + (pat_size a0 + exp_alt_size a1) ∧ exp6_alt_size [] = 0 ∧
  exp6_alt_size (a0::a1) = 1 + (exp_alt_size a0 + exp6_alt_size a1) -/
mutual
def exp_alt_size : exp → Nat
  | Raise t e | Tick t e => 1 + (tra_size t + exp_alt_size e)
  | Handle t e ps | Mat t e ps => 1 + (tra_size t + (exp_alt_size e + exp3_alt_size ps))
  | Lit t l => 1 + (tra_size t + ast.lit_size l)
  | Con t c es =>
      1 + (tra_size t + (option_size (pair_size id (option_size id)) c + exp6_alt_size es))
  | Var_local t x => 1 + (tra_size t + mlstring_size x)
  | Fun f n e => 1 + (mlstring_size f + (mlstring_size n + exp_alt_size e))
  | App t o es =>
      1 + (tra_size t + (flatLang.op_size o + exp6_alt_size es)) +
        (if o = Src (ThunkOp ForceThunk) then 100 else 0)
  | If t x y z => 1 + (tra_size t + (exp_alt_size x + (exp_alt_size y + exp_alt_size z)))
  | Let t n x y =>
      1 + (tra_size t + (option_size mlstring_size n + (exp_alt_size x + exp_alt_size y)))
  | Letrec f fs e => 1 + (mlstring_size f + (exp1_alt_size fs + exp_alt_size e))

/- HOL4: exp1_alt_size [] = 0 ∧
  exp1_alt_size (a0::a1) = 1 + (exp2_alt_size a0 + exp1_alt_size a1) -/
def exp1_alt_size : List (varN × varN × exp) → Nat
  | [] => 0
  | x :: xs => 1 + (exp2_alt_size x + exp1_alt_size xs)

/- HOL4: exp2_alt_size (a0,a1) = 1 + (mlstring_size a0 + exp4_alt_size a1) -/
def exp2_alt_size : varN × varN × exp → Nat
  | (x, p) => 1 + (mlstring_size x + exp4_alt_size p)

/- HOL4: exp3_alt_size [] = 0 ∧
  exp3_alt_size (a0::a1) = 1 + (exp5_alt_size a0 + exp3_alt_size a1) -/
def exp3_alt_size : List (pat × exp) → Nat
  | [] => 0
  | x :: xs => 1 + (exp5_alt_size x + exp3_alt_size xs)

/- HOL4: exp4_alt_size (a0,a1) = 1 + (mlstring_size a0 + exp_alt_size a1) -/
def exp4_alt_size : varN × exp → Nat
  | (x, e) => 1 + (mlstring_size x + exp_alt_size e)

/- HOL4: exp5_alt_size (a0,a1) = 1 + (pat_size a0 + exp_alt_size a1) -/
def exp5_alt_size : pat × exp → Nat
  | (p, e) => 1 + (pat_size p + exp_alt_size e)

/- HOL4: exp6_alt_size [] = 0 ∧
  exp6_alt_size (a0::a1) = 1 + (exp_alt_size a0 + exp6_alt_size a1) -/
def exp6_alt_size : List exp → Nat
  | [] => 0
  | x :: xs => 1 + (exp_alt_size x + exp6_alt_size xs)
end

/- HOL4: exp6_alt_size xs = LENGTH xs + SUM (MAP exp_alt_size xs) -/
theorem exp6_alt_size_thm (xs : List exp) :
    exp6_alt_size xs = LENGTH xs + SUM (MAP exp_alt_size xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [exp6_alt_size, ih, MAP, LENGTH, List.length_cons, List.map_cons, SUM]
    omega

/- HOL4: !pes s v env e.
    pmatch_rows pes s v = Match (env',p,e) ==>
    exp_alt_size e < exp3_alt_size pes -/
theorem pmatch_rows_Match_exp_alt_size {α : Type} [Nonempty α]
    (env' : List (varN × v)) (p : pat) :
    ∀ (pes : List (pat × exp)) (s : state κ φ) (x : v) (env : α) (e : exp),
      pmatch_rows pes s x = Match (env', p, e) →
        exp_alt_size e < exp3_alt_size pes := by
  intro pes s x _ e h
  induction pes with
  | nil => simp [pmatch_rows] at h
  | cons a ps ih =>
    obtain ⟨q, y⟩ := a
    simp only [pmatch_rows] at h
    simp only [exp3_alt_size, exp5_alt_size]
    split at h
    · contradiction
    · have := ih h
      omega
    · split at h
      · contradiction
      · simp only [semanticPrimitives.match_result.Match.injEq, Prod.mk.injEq] at h
        rw [h.2.2]
        omega

/- HOL4: dec_alt_size a = 1 + exp_alt_size a -/
def dec_alt_size (e : exp) := 1 + exp_alt_size e

namespace Aux

theorem size_append (xs ys : List exp) :
    exp6_alt_size (xs ++ ys) = exp6_alt_size xs + exp6_alt_size ys := by
  induction xs with
  | nil => simp [exp6_alt_size]
  | cons x xs ih => simp only [List.cons_append, exp6_alt_size, ih]; omega

theorem size_reverse (xs : List exp) : exp6_alt_size (REVERSE xs) = exp6_alt_size xs := by
  unfold REVERSE
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, size_append, ih]
    simp only [exp6_alt_size]
    omega

theorem clock_bound {α : Type} {s s' : state κ φ} {x : state κ φ × α} {r : α}
    (h : fix_clock s x = (s', r)) : s'.clock ≤ s.clock := by
  have he := congrArg (fun p => p.1.clock) h
  simp only [fix_clock] at he
  omega

theorem row_bound {ps : List (pat × exp)} {s : state κ φ} {x bs p e}
    (h : pmatch_rows ps s x = Match (bs, p, e)) : exp_alt_size e < exp3_alt_size ps := by
  induction ps with
  | nil => simp [pmatch_rows] at h
  | cons a ps ih =>
    obtain ⟨q, y⟩ := a
    simp only [pmatch_rows] at h
    simp only [exp3_alt_size, exp5_alt_size]
    split at h
    · contradiction
    · have := ih h
      omega
    · split at h
      · contradiction
      · simp only [semanticPrimitives.match_result.Match.injEq, Prod.mk.injEq] at h
        rw [h.2.2]
        omega

theorem branch_bound {x : v} {a b e : exp} (h : do_if x a b = some e) :
    exp_alt_size e ≤ exp_alt_size a + exp_alt_size b := by
  unfold do_if at h
  split at h
  · simp at h; subst e; omega
  · split at h
    · simp at h; subst e; omega
    · contradiction

theorem force_size : exp_alt_size (AppUnit (Var_local .None (mlit "f"))) < 100 := by
  simp only [AppUnit, exp_alt_size, exp6_alt_size, tra_size, flatLang.op_size, ast.op_size,
    option_size, if_neg (show Src Opapp ≠ Src (ThunkOp ForceThunk) by intro h; cases h)]
  decide

end Aux

set_option hygiene false in
macro "flat_eval_decr" : tactic => `(tactic| (
  all_goals
    (try have hc := Aux.clock_bound h)
    (try have hr := Aux.row_bound hp)
    (try have hb := Aux.branch_bound hi)
    (try have hf := Aux.force_size)
    (try simp only [dec_clock, Aux.size_reverse, exp6_alt_size, exp_alt_size] at *)
    (try rw [if_pos ht])
    first
    | (apply Prod.Lex.left; omega)
    | (apply _root_.Aux.lex_le <;> omega)))

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

/- HOL4: (evaluate (env:v flatSem$environment) ^s ([]:flatLang$exp list) =
    (s,Rval [])) ∧
  (evaluate env s (e1::e2::es) =
    case fix_clock s (evaluate env s [e1]) of
    | (s, Rval v) =>
        (case evaluate env s (e2::es) of
         | (s, Rval vs) => (s, Rval (HD v::vs))
         | res => res)
    | res => res) ∧
  (evaluate env s [Lit _ l] = (s, Rval [Litv l])) ∧
  (evaluate env s [Raise _ e] =
   case evaluate env s [e] of
   | (s, Rval v) => (s, Rerr (Rraise (HD v)))
   | res => res) ∧
  (evaluate env s [Handle _ e pes] =
   case fix_clock s (evaluate env s [e]) of
   | (s, Rerr (Rraise v)) =>
       (case pmatch_rows pes s v of
        | Match_type_error => (s, Rerr (Rabort Rtype_error))
        | No_match => (s, Rerr (Rraise v))
        | Match (env', p', e') =>
           if ALL_DISTINCT (pat_bindings p')
           then evaluate (env with v := env' ++ env.v) s [e']
           else (s, Rerr (Rabort Rtype_error)))
   | res => res) ∧
  (evaluate env s [Con _ NONE es] =
    case evaluate env s (REVERSE es) of
      | (s, Rval vs) => (s,Rval [Conv NONE (REVERSE vs)])
      | res => res) ∧
  (evaluate env s [Con _ (SOME cn) es] =
    case evaluate env s (REVERSE es) of
      | (s, Rval vs) => (s, Rval [Conv (SOME cn) (REVERSE vs)])
      | res => res) ∧
  (evaluate env s [Var_local _ n] = (s,
   case ALOOKUP env.v n of
   | SOME v => Rval [v]
   | NONE => Rerr (Rabort Rtype_error))) ∧
  (evaluate env s [Fun _ n e] = (s, Rval [Closure env n e])) ∧
  (evaluate env s [App _ op es] =
   case fix_clock s (evaluate env s (REVERSE es)) of
   | (s, Rval vs) =>
       if op = Src Opapp then
         (case flatSem$do_opapp (REVERSE vs) of
          | SOME (env', e) =>
            if s.clock = 0 then
              (s, Rerr (Rabort Rtimeout_error))
            else
              evaluate env' (dec_clock s) [e]
          | NONE => (s, Rerr (Rabort Rtype_error)))
       else if op = Src Eval then
         (case do_eval (REVERSE vs) s.eval_config of
            | SOME (decs, eval_config, retv) =>
              let s = s with <| eval_config := eval_config
                              ; ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle |> in
              if s.clock = 0 then
                (s, Rerr (Rabort Rtimeout_error))
              else (case evaluate_decs (dec_clock s) decs of
               | (s, NONE) => (s, Rval [retv])
               | (s, SOME e) => (s, Rerr e))
          | NONE => (s, Rerr (Rabort Rtype_error)))
       else if op = Src (ThunkOp ForceThunk) then
         (case dest_thunk vs s.refs of
          | BadRef => (s, Rerr (Rabort Rtype_error))
          | NotThunk => (s, Rerr (Rabort Rtype_error))
          | IsThunk Evaluated v => (s, Rval [v])
          | IsThunk NotEvaluated f =>
             (case evaluate <| v := [(«f»,f)] |> s
                    [AppUnit (Var_local None «f»)] of
              | (s, Rval vs2) =>
                  (case update_thunk vs s.refs vs2 of
                   | NONE => (s, Rerr (Rabort Rtype_error))
                   | SOME refs => (s with refs := refs, Rval vs2))
              | (s, Rerr e) => (s, Rerr e)))
       else
        (case (do_app s op (REVERSE vs)) of
         | NONE => (s, Rerr (Rabort Rtype_error))
         | SOME (s',r) => (s', evaluate$list_result r))
   | res => res) ∧
  (evaluate env s [If _ e1 e2 e3] =
   case fix_clock s (evaluate env s [e1]) of
   | (s, Rval vs) =>
     (case do_if (HD vs) e2 e3 of
      | SOME e => evaluate env s [e]
      | NONE => (s, Rerr (Rabort Rtype_error)))
   | res => res) ∧
  (evaluate env s [Mat _ e pes] =
   case fix_clock s (evaluate env s [e]) of
   | (s, Rval v) =>
       (case pmatch_rows pes s (HD v) of
        | Match_type_error => (s, Rerr (Rabort Rtype_error))
        | No_match => (s, Rerr (Rraise bind_exn_v))
        | Match (env', p', e') =>
           if ALL_DISTINCT (pat_bindings p')
           then evaluate (env with v := env' ++ env.v) s [e']
           else (s, Rerr (Rabort Rtype_error)))
   | res => res) ∧
  (evaluate env s [Let _ n e1 e2] =
   case fix_clock s (evaluate env s [e1]) of
   | (s, Rval vs) => evaluate (env with v updated_by opt_bind n (HD vs)) s [e2]
   | res => res) ∧
  (evaluate env s [Letrec _ funs e] =
   if ALL_DISTINCT (MAP FST funs)
   then evaluate (env with v := build_rec_env funs env env.v) s [e]
   else (s, Rerr(Rabort Rtype_error))) ∧
  (evaluate env s [Tick _ e] =
   case evaluate env s [e] of
   | (s, Rval vs) =>
       if s.clock = 0 then (s, Rerr (Rabort Rtimeout_error))
       else (dec_clock s, Rval vs)
   | res => res) ∧
  (evaluate_dec s e =
   case evaluate <| v := [] |> s [e] of
   | (s, Rval x) =>
     if x = [Unitv] then
       (s, NONE)
     else
       (s, SOME (Rabort Rtype_error))
   | (s, Rerr e) => (s, SOME e)) ∧
  (evaluate_decs s [] = (s, NONE)) ∧
  (evaluate_decs s (d::ds) =
   case fix_clock s (evaluate_dec s d) of
   | (s, NONE) => evaluate_decs s ds
   | (s, SOME e) => (s, SOME e)) -/
mutual
def evaluate (env : environment v) (s : state κ φ) : List exp → state κ φ × result (List v) v
  | [] => (s, Rval [])
  | e1 :: e2 :: es =>
    match h : fix_clock s (evaluate env s [e1]) with
    | (t, Rval xs) =>
      match evaluate env t (e2 :: es) with
      | (u, Rval ys) => (u, Rval (HD xs :: ys))
      | res => res
    | res => res
  | [Lit _ l] => (s, Rval [Litv l])
  | [Raise _ e] =>
    match evaluate env s [e] with
    | (t, Rval xs) => (t, Rerr (Rraise (HD xs)))
    | res => res
  | [Handle _ e pes] =>
    match h : fix_clock s (evaluate env s [e]) with
    | (t, Rerr (Rraise x)) =>
      match hp : pmatch_rows pes t x with
      | Match_type_error => (t, Rerr (Rabort Rtype_error))
      | No_match => (t, Rerr (Rraise x))
      | Match (bs, p, e') =>
        if ALL_DISTINCT (pat_bindings p) then evaluate ⟨bs ++ env.v⟩ t [e']
        else (t, Rerr (Rabort Rtype_error))
    | res => res
  | [Con _ cn es] =>
    match evaluate env s (REVERSE es) with
    | (t, Rval xs) => (t, Rval [Conv cn (REVERSE xs)])
    | res => res
  | [Var_local _ n] =>
    (s, match ALOOKUP env.v n with
        | some x => Rval [x]
        | none => Rerr (Rabort Rtype_error))
  | [Fun _ n e] => (s, Rval [Closure env n e])
  | [App _ o es] =>
    match h : fix_clock s (evaluate env s (REVERSE es)) with
    | (t, Rval vs) =>
      if o = Src Opapp then
        match do_opapp (REVERSE vs) with
        | some (env', e) =>
          if t.clock = 0 then (t, Rerr (Rabort Rtimeout_error))
          else evaluate env' (dec_clock t) [e]
        | none => (t, Rerr (Rabort Rtype_error))
      else if o = Src Eval then
        match do_eval (REVERSE vs) t.eval_config with
        | some (decs, ec, retv) =>
          let u := { t with eval_config := ec, ptr_eq_oracle := shift_seq 1 t.ptr_eq_oracle }
          if t.clock = 0 then (u, Rerr (Rabort Rtimeout_error))
          else
            match evaluate_decs (dec_clock u) decs with
            | (r, none) => (r, Rval [retv])
            | (r, some err) => (r, Rerr err)
        | none => (t, Rerr (Rabort Rtype_error))
      else if ht : o = Src (ThunkOp ForceThunk) then
        match dest_thunk vs t.refs with
        | BadRef | NotThunk => (t, Rerr (Rabort Rtype_error))
        | IsThunk Evaluated x => (t, Rval [x])
        | IsThunk NotEvaluated f =>
          match evaluate ⟨[(mlit "f", f)]⟩ t [AppUnit (Var_local .None (mlit "f"))] with
          | (u, Rval xs) =>
            match update_thunk vs u.refs xs with
            | none => (u, Rerr (Rabort Rtype_error))
            | some refs => ({ u with refs := refs }, Rval xs)
          | (u, Rerr err) => (u, Rerr err)
      else
        match do_app t o (REVERSE vs) with
        | none => (t, Rerr (Rabort Rtype_error))
        | some (u, r) => (u, evaluate.list_result r)
    | res => res
  | [If _ e1 e2 e3] =>
    match h : fix_clock s (evaluate env s [e1]) with
    | (t, Rval vs) =>
      match hi : do_if (HD vs) e2 e3 with
      | some e => evaluate env t [e]
      | none => (t, Rerr (Rabort Rtype_error))
    | res => res
  | [Mat _ e pes] =>
    match h : fix_clock s (evaluate env s [e]) with
    | (t, Rval xs) =>
      match hp : pmatch_rows pes t (HD xs) with
      | Match_type_error => (t, Rerr (Rabort Rtype_error))
      | No_match => (t, Rerr (Rraise bind_exn_v))
      | Match (bs, p, e') =>
        if ALL_DISTINCT (pat_bindings p) then evaluate ⟨bs ++ env.v⟩ t [e']
        else (t, Rerr (Rabort Rtype_error))
    | res => res
  | [Let _ n e1 e2] =>
    match h : fix_clock s (evaluate env s [e1]) with
    | (t, Rval vs) => evaluate ⟨opt_bind n (HD vs) env.v⟩ t [e2]
    | res => res
  | [Letrec _ fs e] =>
    if ALL_DISTINCT (MAP Prod.fst fs) then evaluate ⟨build_rec_env fs env env.v⟩ s [e]
    else (s, Rerr (Rabort Rtype_error))
  | [Tick _ e] =>
    match evaluate env s [e] with
    | (t, Rval xs) =>
      if t.clock = 0 then (t, Rerr (Rabort Rtimeout_error)) else (dec_clock t, Rval xs)
    | res => res
termination_by es => (s.clock, exp6_alt_size es)
decreasing_by flat_eval_decr


/- HOL4: (evaluate_dec s e =
   case evaluate <| v := [] |> s [e] of
   | (s, Rval x) =>
     if x = [Unitv] then
       (s, NONE)
     else
       (s, SOME (Rabort Rtype_error))
   | (s, Rerr e) => (s, SOME e)) -/
def evaluate_dec (s : state κ φ) (e : exp) : state κ φ × Option (error_result v) :=
  match evaluate ⟨[]⟩ s [e] with
  | (t, Rval xs) => if xs = [Unitv] then (t, none) else (t, some (Rabort Rtype_error))
  | (t, Rerr err) => (t, some err)
termination_by (s.clock, exp_alt_size e + 2)
decreasing_by flat_eval_decr


/- HOL4: (evaluate_decs s [] = (s, NONE)) ∧
  (evaluate_decs s (d::ds) =
   case fix_clock s (evaluate_dec s d) of
   | (s, NONE) => evaluate_decs s ds
   | (s, SOME e) => (s, SOME e)) -/
def evaluate_decs (s : state κ φ) : List exp → state κ φ × Option (error_result v)
  | [] => (s, none)
  | d :: ds =>
    match h : fix_clock s (evaluate_dec s d) with
    | (t, none) => evaluate_decs t ds
    | (t, some err) => (t, some err)
termination_by ds => (s.clock, exp6_alt_size ds + 2)
decreasing_by flat_eval_decr
end

/- HOL4: (op_CASE x f f0 f1 f2 f3 f4 f5 v = v' ⇔
   (∃o'. x = Src o' ∧ f o' = v') ∨ (∃n. x = GlobalVarAlloc n ∧ f0 n = v') ∨ (∃n. x = GlobalVarInit n ∧ f1 n = v') ∨
   (∃n. x = GlobalVarLookup n ∧ f2 n = v') ∨ (∃n n0. x = TagLenEq n n0 ∧ f3 n n0 = v') ∨ (∃n. x = LenEq n ∧ f4 n = v') ∨
   (∃n. x = El n ∧ f5 n = v') ∨ x = Id ∧ v = v') ∧
  (list_CASE x v f = v' ⇔ x = [] ∧ v = v' ∨ ∃a l. x = a::l ∧ f a l = v') ∧
  (option_CASE x v f = v' ⇔ x = NONE ∧ v = v' ∨ ∃a. x = SOME a ∧ f a = v') ∧
  (v_CASE x f f0 f1 f2 f3 f4 = v ⇔
   (∃l. x = Litv l ∧ f l = v) ∨ (∃o' l. x = Conv o' l ∧ f0 o' l = v) ∨ (∃e m e0. x = Closure e m e0 ∧ f1 e m e0 = v) ∨
   (∃e l m. x = Recclosure e l m ∧ f2 e l m = v) ∨ (∃b n. x = Loc b n ∧ f3 b n = v) ∨ ∃l. x = Vectorv l ∧ f4 l = v) ∧
  (store_v_CASE x f f0 f1 f2 = v ⇔
   (∃a. x = Refv a ∧ f a = v) ∨ (∃l. x = W8array l ∧ f0 l = v) ∨ (∃l. x = Varray l ∧ f1 l = v) ∨
   ∃t a. x = Thunk t a ∧ f2 t a = v) ∧
  (lit_CASE x f f0 f1 f2 f3 f4 = v ⇔
   (∃i. x = IntLit i ∧ f i = v) ∨ (∃c. x = Char c ∧ f0 c = v) ∨ (∃m. x = StrLit m ∧ f1 m = v) ∨
   (∃c. x = Word8 c ∧ f2 c = v) ∨ (∃c. x = Word64 c ∧ f3 c = v) ∨ ∃c. x = Float64 c ∧ f4 c = v) ∧
  (eq_result_CASE x f v = v' ⇔ (∃b. x = Eq_val b ∧ f b = v') ∨ x = Eq_type_error ∧ v = v') ∧
  (cmp_result_CASE x f v = v' ⇔ (∃i. x = Cmp_val i ∧ f i = v') ∨ x = Cmp_type_error ∧ v = v') ∧
  ((case x of W8 => v0 | W64 => v1) = v ⇔ x = W8 ∧ v0 = v ∨ x = W64 ∧ v1 = v) ∧
  (result_CASE x f f0 = v ⇔ (∃a. x = Rval a ∧ f a = v) ∨ ∃e. x = Rerr e ∧ f0 e = v) ∧
  (ffi_result_CASE x f f0 = v ⇔ (∃f' l. x = FFI_return f' l ∧ f f' l = v) ∨ ∃f'. x = FFI_final f' ∧ f0 f' = v) ∧
  (error_result_CASE x f f0 = v ⇔ (∃a. x = Rraise a ∧ f a = v) ∨ ∃a. x = Rabort a ∧ f0 a = v) -/
theorem case_eq_thms {α β γ : Type}
    (xo : op) (fo : ast.op → α) (fo0 fo1 fo2 : Nat → α) (fo3 : Nat → Nat → α)
    (fo4 fo5 : Nat → α) (va va' : α)
    (xl : List α) (vb vb' : β) (fl : α → List α → β) (xopt : Option α) (f : α → β)
    (xv : v) (fv : ast.lit → α) (fv0 : Option (ctor_id × type_id) → List v → α)
    (fv1 : environment v → varN → exp → α)
    (fv2 : environment v → List (varN × varN × exp) → varN → α)
    (fv3 : Prop → Nat → α) (fv4 : List v → α)
    (xs : store_v α) (fs0 : List word8 → β) (fs1 : List α → β) (fs2 : thunk_mode → α → β)
    (xlit : ast.lit) (fi : Int → α) (fc : char → α) (fm : mlstring → α)
    (fw8 : word8 → α) (fw64 ff64 : word64 → α)
    (xeq : eq_result) (fb : Prop → α) (xcmp : cmp_result)
    (xw : word_size) (v0 v1 : α)
    (xr : result α β) (fr : α → γ) (fr0 : error_result β → γ) (vc : γ)
    (xffi : ffi_result φ) (ff : ffi_state φ → List word8 → α) (ff0 : final_event → α)
    (xe : error_result α) (fe0 : semanticPrimitives.abort → β) :
    (op_CASE xo fo fo0 fo1 fo2 fo3 fo4 fo5 va = va' ↔
      (∃ o', xo = Src o' ∧ fo o' = va') ∨
      (∃ n, xo = GlobalVarAlloc n ∧ fo0 n = va') ∨
      (∃ n, xo = GlobalVarInit n ∧ fo1 n = va') ∨
      (∃ n, xo = GlobalVarLookup n ∧ fo2 n = va') ∨
      (∃ n n0, xo = TagLenEq n n0 ∧ fo3 n n0 = va') ∨
      (∃ n, xo = LenEq n ∧ fo4 n = va') ∨
      (∃ n, xo = El n ∧ fo5 n = va') ∨ xo = flatLang.Id ∧ va = va') ∧
    (list_CASE xl vb fl = vb' ↔ xl = [] ∧ vb = vb' ∨ ∃ a l, xl = a :: l ∧ fl a l = vb') ∧
    (option_CASE xopt vb f = vb' ↔ xopt = none ∧ vb = vb' ∨ ∃ a, xopt = some a ∧ f a = vb') ∧
    (v_CASE xv fv fv0 fv1 fv2 fv3 fv4 = va ↔
      (∃ l, xv = Litv l ∧ fv l = va) ∨
      (∃ o' l, xv = Conv o' l ∧ fv0 o' l = va) ∨
      (∃ e m e0, xv = Closure e m e0 ∧ fv1 e m e0 = va) ∨
      (∃ e l m, xv = Recclosure e l m ∧ fv2 e l m = va) ∨
      (∃ b n, xv = Loc b n ∧ fv3 b n = va) ∨ ∃ l, xv = Vectorv l ∧ fv4 l = va) ∧
    (semanticPrimitives.store_v_CASE xs f fs0 fs1 fs2 = vb ↔
      (∃ a, xs = Refv a ∧ f a = vb) ∨ (∃ l, xs = W8array l ∧ fs0 l = vb) ∨
      (∃ l, xs = Varray l ∧ fs1 l = vb) ∨ ∃ t a, xs = .Thunk t a ∧ fs2 t a = vb) ∧
    (ast.lit_CASE xlit fi fc fm fw8 fw64 ff64 = va ↔
      (∃ i, xlit = IntLit i ∧ fi i = va) ∨ (∃ c, xlit = ast.Char c ∧ fc c = va) ∨
      (∃ m, xlit = StrLit m ∧ fm m = va) ∨ (∃ c, xlit = Word8 c ∧ fw8 c = va) ∨
      (∃ c, xlit = Word64 c ∧ fw64 c = va) ∨ ∃ c, xlit = ast.Float64 c ∧ ff64 c = va) ∧
    (semanticPrimitives.eq_result_CASE xeq fb va = va' ↔
      (∃ b, xeq = Eq_val b ∧ fb b = va') ∨ xeq = Eq_type_error ∧ va = va') ∧
    (semanticPrimitives.cmp_result_CASE xcmp fi va = va' ↔
      (∃ i, xcmp = Cmp_val i ∧ fi i = va') ∨ xcmp = Cmp_type_error ∧ va = va') ∧
    (ast.word_size_CASE xw v0 v1 = va ↔ xw = W8 ∧ v0 = va ∨ xw = W64 ∧ v1 = va) ∧
    (semanticPrimitives.result_CASE xr fr fr0 = vc ↔
      (∃ a, xr = Rval a ∧ fr a = vc) ∨ ∃ e, xr = Rerr e ∧ fr0 e = vc) ∧
    (ffi_result_CASE xffi ff ff0 = va ↔
      (∃ f' l, xffi = FFI_return f' l ∧ ff f' l = va) ∨ ∃ f', xffi = FFI_final f' ∧ ff0 f' = va) ∧
    (semanticPrimitives.error_result_CASE xe f fe0 = vb ↔
      (∃ a, xe = Rraise a ∧ f a = vb) ∨ ∃ a, xe = Rabort a ∧ fe0 a = vb) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases xo <;> simp [op_CASE, and_assoc]
  · cases xl <;> simp [list_CASE, and_assoc]
  · cases xopt <;> simp [option_CASE]
  · cases xv <;> simp [v_CASE, and_assoc, -eq_iff_iff]
  · cases xs <;> simp [semanticPrimitives.store_v_CASE, and_assoc]
  · cases xlit <;> simp [ast.lit_CASE]
  · cases xeq <;> simp [semanticPrimitives.eq_result_CASE, -eq_iff_iff]
  · cases xcmp <;> simp [semanticPrimitives.cmp_result_CASE]
  · cases xw <;> simp [ast.word_size_CASE]
  · cases xr <;> simp [semanticPrimitives.result_CASE]
  · cases xffi <;> simp [ffi_result_CASE, and_assoc]
  · cases xe <;> simp [semanticPrimitives.error_result_CASE]

/- HOL4: do_app s op vs = SOME (s',r) ⇒ s.clock = s'.clock -/
theorem do_app_const (s : state κ φ) (o : op) (vs : List v) (s' : state κ φ) (r : result v v) :
    do_app s o vs = some (s', r) → s.clock = s'.clock := by
  unfold do_app
  split
  all_goals
    intro h
    repeat' first
      | (simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h)
      | (obtain ⟨rfl, _⟩ := h; rfl)
      | split at h

/- HOL4: (∀env ^s e r s2. evaluate env s e = (s2,r) ⇒ s2.clock ≤ s.clock) ∧
   (∀^s e r s2. evaluate_dec s e = (s2,r) ⇒ s2.clock ≤ s.clock) ∧
   (∀^s e r s2. evaluate_decs s e = (s2,r) ⇒ s2.clock ≤ s.clock) -/
theorem evaluate_clock :
    (∀ env (s : state κ φ) e r s2, evaluate env s e = (s2, r) → s2.clock ≤ s.clock) ∧
    (∀ (s : state κ φ) e r s2, evaluate_dec s e = (s2, r) → s2.clock ≤ s.clock) ∧
    (∀ (s : state κ φ) e r s2, evaluate_decs s e = (s2, r) → s2.clock ≤ s.clock) := by
  suffices bound :
      (∀ env (s : state κ φ) es, (evaluate env s es).1.clock ≤ s.clock) ∧
      (∀ (s : state κ φ) ds, (evaluate_decs s ds).1.clock ≤ s.clock) ∧
      (∀ (s : state κ φ) e, (evaluate_dec s e).1.clock ≤ s.clock) by
    refine ⟨?_, ?_, ?_⟩
    · intro env s es r t h
      simpa only [h] using bound.1 env s es
    · intro s e r t h
      simpa only [h] using bound.2.2 s e
    · intro s ds r t h
      simpa only [h] using bound.2.1 s ds
  apply evaluate.mutual_induct
    (fun env s es => (evaluate env s es).1.clock ≤ s.clock)
    (fun s ds => (evaluate_decs s ds).1.clock ≤ s.clock)
    (fun s e => (evaluate_dec s e).1.clock ≤ s.clock)
  all_goals
    intros
    first | rw [evaluate] | rw [evaluate_decs] | rw [evaluate_dec]
    try simp only [*, ↓reduceIte, dec_clock] at *
    try omega
    try exact Nat.min_le_left _ _
  all_goals
    split
  all_goals
    try
      rename_i heq
      have hclock := flatSem.Aux.clock_bound heq
    try simp_all only [Prod.mk.injEq, result.Rval.injEq, result.Rerr.injEq,
      error_result.Rraise.injEq, ↓reduceIte, ↓reduceDIte, reduceCtorEq]
    try omega
  all_goals
    try simp [MAP, List.attach_map_val (f := @Prod.fst varN (varN × exp))] at *
    try grind only [do_app_const]

/- HOL4: fix_clock s (evaluate env s e) = evaluate env s e /\
   fix_clock s (evaluate_dec s d) = evaluate_dec s d /\
   fix_clock s (evaluate_decs s ds) = evaluate_decs s ds -/
theorem fix_clock_evaluate (s : state κ φ) (env : environment v) (e : List exp)
    (d : exp) (ds : List exp) :
    fix_clock s (evaluate env s e) = evaluate env s e ∧
    fix_clock s (evaluate_dec s d) = evaluate_dec s d ∧
    fix_clock s (evaluate_decs s ds) = evaluate_decs s ds := by
  have h {α : Type} (x : state κ φ × α)
      (hb : ∀ r t, x = (t, r) → t.clock ≤ s.clock) : fix_clock s x = x := by
    obtain ⟨t, r⟩ := x
    simp only [fix_clock, Nat.min_eq_right (hb r t rfl)]
  exact ⟨h _ (evaluate_clock.1 env s e), h _ (evaluate_clock.2.1 s d),
    h _ (evaluate_clock.2.2 s ds)⟩

/- HOL4: (∀s env. evaluate env s [] = (s,Rval [])) ∧
  (∀s es env e2 e1.
     evaluate env s (e1::e2::es) =
     case evaluate env s [e1] of
       (s',Rval v) =>
         (case evaluate env s' (e2::es) of (s'',Rval vs) => (s'',Rval (HD v::vs)) | (s'',Rerr v8) => (s'',Rerr v8))
     | (s',Rerr v10) => (s',Rerr v10)) ∧ (∀v0 s l env. evaluate env s [Lit v0 l] = (s,Rval [Litv l])) ∧
  (∀v1 s env e.
     evaluate env s [Raise v1 e] =
     case evaluate env s [e] of (s',Rval v) => (s',Rerr (Rraise (HD v))) | (s',Rerr v8) => (s',Rerr v8)) ∧
  (∀v2 s pes env e.
     evaluate env s [Handle v2 e pes] =
     case evaluate env s [e] of
       (s',Rval v9) => (s',Rval v9)
     | (s',Rerr (Rraise v)) =>
       (case pmatch_rows pes s' v of
          No_match => (s',Rerr (Rraise v))
        | Match_type_error => (s',Rerr (Rabort Rtype_error))
        | Match (env',p',e') =>
          if ALL_DISTINCT (pat_bindings p') then evaluate (env with v := env' ++ env.v) s' [e']
          else (s',Rerr (Rabort Rtype_error)))
     | (s',Rerr (Rabort v14)) => (s',Rerr (Rabort v14))) ∧
  (∀v3 s es env.
     evaluate env s [Con v3 NONE es] =
     case evaluate env s (REVERSE es) of
       (s',Rval vs) => (s',Rval [Conv NONE (REVERSE vs)])
     | (s',Rerr v7) => (s',Rerr v7)) ∧
  (∀v4 s es env cn.
     evaluate env s [Con v4 (SOME cn) es] =
     case evaluate env s (REVERSE es) of
       (s',Rval vs) => (s',Rval [Conv (SOME cn) (REVERSE vs)])
     | (s',Rerr v7) => (s',Rerr v7)) ∧
  (∀v5 s n env.
     evaluate env s [Var_local v5 n] =
     (s,case ALOOKUP env.v n of NONE => Rerr (Rabort Rtype_error) | SOME v => Rval [v])) ∧
  (∀v6 s n env e. evaluate env s [Fun v6 n e] = (s,Rval [Closure env n e])) ∧
  (∀v7 s op es env.
     evaluate env s [App v7 op es] =
     case evaluate env s (REVERSE es) of
       (s',Rval vs) =>
         if op = Src Opapp then
           case do_opapp (REVERSE vs) of
             NONE => (s',Rerr (Rabort Rtype_error))
           | SOME (env',e) =>
             if s'.clock = 0 then (s',Rerr (Rabort Rtimeout_error)) else evaluate env' (dec_clock s') [e]
         else if op = Src Eval then
           case do_eval (REVERSE vs) s'.eval_config of
             NONE => (s',Rerr (Rabort Rtype_error))
           | SOME (decs,eval_config,retv) =>
             (let
                s'' = s' with <|eval_config := eval_config; ptr_eq_oracle := shift_seq 1 s'.ptr_eq_oracle|>
              in
                if s''.clock = 0 then (s'',Rerr (Rabort Rtimeout_error))
                else
                  case evaluate_decs (dec_clock s'') decs of
                    (s'³',NONE) => (s'³',Rval [retv])
                  | (s'³',SOME e) => (s'³',Rerr e))
         else if op = Src (ThunkOp ForceThunk) then
           case dest_thunk vs s'.refs of
             BadRef => (s',Rerr (Rabort Rtype_error))
           | NotThunk => (s',Rerr (Rabort Rtype_error))
           | IsThunk Evaluated v => (s',Rval [v])
           | IsThunk NotEvaluated v =>
             case evaluate <|v := [(«f»,v)]|> s' [AppUnit (Var_local None «f»)] of
               (s'',Rval vs2) =>
                 (case update_thunk vs s''.refs vs2 of
                    NONE => (s'',Rerr (Rabort Rtype_error))
                  | SOME refs => (s'' with refs := refs,Rval vs2))
             | (s'',Rerr e) => (s'',Rerr e)
         else
           (case do_app s' op (REVERSE vs) of
              NONE => (s',Rerr (Rabort Rtype_error))
            | SOME (s',r) => (s',list_result r))
     | (s',Rerr v11) => (s',Rerr v11)) ∧
  (∀v8 s env e3 e2 e1.
     evaluate env s [If v8 e1 e2 e3] =
     case evaluate env s [e1] of
       (s',Rval vs) =>
         (case do_if (HD vs) e2 e3 of NONE => (s',Rerr (Rabort Rtype_error)) | SOME e => evaluate env s' [e])
     | (s',Rerr v7) => (s',Rerr v7)) ∧
  (∀v9 s pes env e.
     evaluate env s [Mat v9 e pes] =
     case evaluate env s [e] of
       (s',Rval v) =>
         (case pmatch_rows pes s' (HD v) of
            No_match => (s',Rerr (Rraise bind_exn_v))
          | Match_type_error => (s',Rerr (Rabort Rtype_error))
          | Match (env',p',e') =>
            if ALL_DISTINCT (pat_bindings p') then evaluate (env with v := env' ++ env.v) s' [e']
            else (s',Rerr (Rabort Rtype_error)))
     | (s',Rerr v9) => (s',Rerr v9)) ∧
  (∀v10 s n env e2 e1.
     evaluate env s [Let v10 n e1 e2] =
     case evaluate env s [e1] of
       (s',Rval vs) => evaluate (env with v updated_by opt_bind n (HD vs)) s' [e2]
     | (s',Rerr v7) => (s',Rerr v7)) ∧
  (∀v11 s funs env e.
     evaluate env s [Letrec v11 funs e] =
     if ALL_DISTINCT (MAP FST funs) then evaluate (env with v := build_rec_env funs env env.v) s [e]
     else (s,Rerr (Rabort Rtype_error))) ∧
  (∀v12 s env e.
     evaluate env s [Tick v12 e] =
     case evaluate env s [e] of
       (s',Rval vs) => if s'.clock = 0 then (s',Rerr (Rabort Rtimeout_error)) else (dec_clock s',Rval vs)
     | (s',Rerr v7) => (s',Rerr v7)) ∧
  (∀s e.
     evaluate_dec s e =
     case evaluate <|v := []|> s [e] of
       (s',Rval [Unitv]) => (s',NONE)
     | (s',Rval x) => (s',SOME (Rabort Rtype_error))
     | (s',Rerr e) => (s',SOME e)) ∧ (∀s. evaluate_decs s [] = (s,NONE)) ∧
  ∀s ds d.
    evaluate_decs s (d::ds) = case evaluate_dec s d of (s',NONE) => evaluate_decs s' ds | (s',SOME e) => (s',SOME e) -/
theorem evaluate_def :
    (∀ (s : state κ φ) env, evaluate env s [] = (s, Rval [])) ∧
    (∀ (s : state κ φ) es env e2 e1,
      evaluate env s (e1 :: e2 :: es) =
        match evaluate env s [e1] with
        | (s', Rval vs1) =>
          match evaluate env s' (e2 :: es) with
          | (s'', Rval vs) => (s'', Rval (HD vs1 :: vs))
          | (s'', Rerr err) => (s'', Rerr err)
        | (s', Rerr err) => (s', Rerr err)) ∧
    (∀ v0 (s : state κ φ) l env, evaluate env s [Lit v0 l] = (s, Rval [Litv l])) ∧
    (∀ v1 (s : state κ φ) env e,
      evaluate env s [Raise v1 e] =
        match evaluate env s [e] with
        | (s', Rval vs) => (s', Rerr (Rraise (HD vs)))
        | (s', Rerr err) => (s', Rerr err)) ∧
    (∀ v2 (s : state κ φ) pes env e,
      evaluate env s [Handle v2 e pes] =
        match evaluate env s [e] with
        | (s', Rval vs) => (s', Rval vs)
        | (s', Rerr (Rraise x)) =>
          match pmatch_rows pes s' x with
          | No_match => (s', Rerr (Rraise x))
          | Match_type_error => (s', Rerr (Rabort Rtype_error))
          | Match (env', p', e') =>
            if ALL_DISTINCT (pat_bindings p') then evaluate { env with v := env' ++ env.v } s' [e']
            else (s', Rerr (Rabort Rtype_error))
        | (s', Rerr (Rabort err)) => (s', Rerr (Rabort err))) ∧
    (∀ v3 (s : state κ φ) es env,
      evaluate env s [Con v3 none es] =
        match evaluate env s (REVERSE es) with
        | (s', Rval vs) => (s', Rval [Conv none (REVERSE vs)])
        | (s', Rerr err) => (s', Rerr err)) ∧
    (∀ v4 (s : state κ φ) es env cn,
      evaluate env s [Con v4 (some cn) es] =
        match evaluate env s (REVERSE es) with
        | (s', Rval vs) => (s', Rval [Conv (some cn) (REVERSE vs)])
        | (s', Rerr err) => (s', Rerr err)) ∧
    (∀ v5 (s : state κ φ) n env,
      evaluate env s [Var_local v5 n] =
        (s, match ALOOKUP env.v n with
            | none => Rerr (Rabort Rtype_error)
            | some x => Rval [x])) ∧
    (∀ v6 (s : state κ φ) n env e, evaluate env s [Fun v6 n e] = (s, Rval [Closure env n e])) ∧
    (∀ v7 (s : state κ φ) o es env,
      evaluate env s [App v7 o es] =
        match evaluate env s (REVERSE es) with
        | (s', Rval vs) =>
          if o = Src Opapp then
            match do_opapp (REVERSE vs) with
            | none => (s', Rerr (Rabort Rtype_error))
            | some (env', e) =>
              if s'.clock = 0 then (s', Rerr (Rabort Rtimeout_error))
              else evaluate env' (dec_clock s') [e]
          else if o = Src Eval then
            match do_eval (REVERSE vs) s'.eval_config with
            | none => (s', Rerr (Rabort Rtype_error))
            | some (decs, ec, retv) =>
              let s'' := { s' with eval_config := ec, ptr_eq_oracle := shift_seq 1 s'.ptr_eq_oracle }
              if s''.clock = 0 then (s'', Rerr (Rabort Rtimeout_error))
              else
                match evaluate_decs (dec_clock s'') decs with
                | (s''', none) => (s''', Rval [retv])
                | (s''', some err) => (s''', Rerr err)
          else if o = Src (ThunkOp ForceThunk) then
            match dest_thunk vs s'.refs with
            | BadRef => (s', Rerr (Rabort Rtype_error))
            | NotThunk => (s', Rerr (Rabort Rtype_error))
            | IsThunk Evaluated x => (s', Rval [x])
            | IsThunk NotEvaluated x =>
              match evaluate ⟨[(mlit "f", x)]⟩ s' [AppUnit (Var_local .None (mlit "f"))] with
              | (s'', Rval vs2) =>
                match update_thunk vs s''.refs vs2 with
                | none => (s'', Rerr (Rabort Rtype_error))
                | some refs => ({ s'' with refs := refs }, Rval vs2)
              | (s'', Rerr err) => (s'', Rerr err)
          else
            match do_app s' o (REVERSE vs) with
            | none => (s', Rerr (Rabort Rtype_error))
            | some (t, r) => (t, evaluate.list_result r)
        | (s', Rerr err) => (s', Rerr err)) ∧
    (∀ v8 (s : state κ φ) env e3 e2 e1,
      evaluate env s [If v8 e1 e2 e3] =
        match evaluate env s [e1] with
        | (s', Rval vs) =>
          match do_if (HD vs) e2 e3 with
          | none => (s', Rerr (Rabort Rtype_error))
          | some e => evaluate env s' [e]
        | (s', Rerr err) => (s', Rerr err)) ∧
    (∀ v9 (s : state κ φ) pes env e,
      evaluate env s [Mat v9 e pes] =
        match evaluate env s [e] with
        | (s', Rval vs) =>
          match pmatch_rows pes s' (HD vs) with
          | No_match => (s', Rerr (Rraise bind_exn_v))
          | Match_type_error => (s', Rerr (Rabort Rtype_error))
          | Match (env', p', e') =>
            if ALL_DISTINCT (pat_bindings p') then evaluate { env with v := env' ++ env.v } s' [e']
            else (s', Rerr (Rabort Rtype_error))
        | (s', Rerr err) => (s', Rerr err)) ∧
    (∀ v10 (s : state κ φ) n env e2 e1,
      evaluate env s [Let v10 n e1 e2] =
        match evaluate env s [e1] with
        | (s', Rval vs) => evaluate { env with v := opt_bind n (HD vs) env.v } s' [e2]
        | (s', Rerr err) => (s', Rerr err)) ∧
    (∀ v11 (s : state κ φ) funs env e,
      evaluate env s [Letrec v11 funs e] =
        if ALL_DISTINCT (MAP Prod.fst funs) then
          evaluate { env with v := build_rec_env funs env env.v } s [e]
        else (s, Rerr (Rabort Rtype_error))) ∧
    (∀ v12 (s : state κ φ) env e,
      evaluate env s [Tick v12 e] =
        match evaluate env s [e] with
        | (s', Rval vs) =>
          if s'.clock = 0 then (s', Rerr (Rabort Rtimeout_error)) else (dec_clock s', Rval vs)
        | (s', Rerr err) => (s', Rerr err)) ∧
    (∀ (s : state κ φ) e,
      evaluate_dec s e =
        match evaluate ⟨[]⟩ s [e] with
        | (s', Rval xs) =>
          if xs = [Unitv] then (s', none) else (s', some (Rabort Rtype_error))
        | (s', Rerr err) => (s', some err)) ∧
    (∀ s : state κ φ, evaluate_decs s [] = (s, none)) ∧
    (∀ (s : state κ φ) ds d,
      evaluate_decs s (d :: ds) =
        match evaluate_dec s d with
        | (s', none) => evaluate_decs s' ds
        | (s', some err) => (s', some err)) := by
  have fe (s : state κ φ) env es :
      fix_clock s (evaluate env s es) = evaluate env s es :=
    (fix_clock_evaluate s env es default []).1
  have fd (s : state κ φ) d : fix_clock s (evaluate_dec s d) = evaluate_dec s d :=
    (fix_clock_evaluate s ⟨[]⟩ [] d []).2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intros
    first | rw [evaluate_decs] | rw [evaluate_dec] | rw [evaluate]
  all_goals
    split <;> try simp only [fe, fd] at *
  all_goals
    try simp only [*]
    try rfl
  all_goals try grind only

/- HOL4: ∀P0 P1 P2.
    (∀env s. P0 env s []) ∧
    (∀env s e1 e2 es.
       (∀s' v5 v. evaluate env s [e1] = (s',v5) ∧ v5 = Rval v ⇒ P0 env s' (e2::es)) ∧ P0 env s [e1] ⇒
       P0 env s (e1::e2::es)) ∧ (∀env s v0 l. P0 env s [Lit v0 l]) ∧
    (∀env s v1 e. P0 env s [e] ⇒ P0 env s [Raise v1 e]) ∧
    (∀env s v2 e pes.
       (∀s' v6 v10 v v1 env' v3 p' e'.
          evaluate env s [e] = (s',v6) ∧ v6 = Rerr v10 ∧ v10 = Rraise v ∧ pmatch_rows pes s' v = Match v1 ∧
          v1 = (env',v3) ∧ v3 = (p',e') ∧ ALL_DISTINCT (pat_bindings p') ⇒
          P0 (env with v := env' ++ env.v) s' [e']) ∧ P0 env s [e] ⇒
       P0 env s [Handle v2 e pes]) ∧ (∀env s v3 es. P0 env s (REVERSE es) ⇒ P0 env s [Con v3 NONE es]) ∧
    (∀env s v4 cn es. P0 env s (REVERSE es) ⇒ P0 env s [Con v4 (SOME cn) es]) ∧
    (∀env s v5 n. P0 env s [Var_local v5 n]) ∧ (∀env s v6 n e. P0 env s [Fun v6 n e]) ∧
    (∀env s v7 op es.
       (∀s' v7' vs v env' e.
          evaluate env s (REVERSE es) = (s',v7') ∧ v7' = Rval vs ∧ op = Src Opapp ∧ do_opapp (REVERSE vs) = SOME v ∧
          v = (env',e) ∧ s'.clock ≠ 0 ⇒
          P0 env' (dec_clock s') [e]) ∧
       (∀s' v7' vs v decs v3 eval_config retv s''.
          evaluate env s (REVERSE es) = (s',v7') ∧ v7' = Rval vs ∧ op ≠ Src Opapp ∧ op = Src Eval ∧
          do_eval (REVERSE vs) s'.eval_config = SOME v ∧ v = (decs,v3) ∧ v3 = (eval_config,retv) ∧
          s'' = s' with <|eval_config := eval_config; ptr_eq_oracle := shift_seq 1 s'.ptr_eq_oracle|> ∧ s''.clock ≠ 0 ⇒
          P2 (dec_clock s'') decs) ∧
       (∀s' v7' vs v2 v.
          evaluate env s (REVERSE es) = (s',v7') ∧ v7' = Rval vs ∧ op ≠ Src Opapp ∧ op ≠ Src Eval ∧
          op = Src (ThunkOp ForceThunk) ∧ dest_thunk vs s'.refs = IsThunk v2 v ∧ v2 = NotEvaluated ⇒
          P0 <|v := [(«f»,v)]|> s' [AppUnit (Var_local None «f»)]) ∧ P0 env s (REVERSE es) ⇒
       P0 env s [App v7 op es]) ∧
    (∀env s v8 e1 e2 e3.
       (∀s' v3 vs e. evaluate env s [e1] = (s',v3) ∧ v3 = Rval vs ∧ do_if (HD vs) e2 e3 = SOME e ⇒ P0 env s' [e]) ∧
       P0 env s [e1] ⇒
       P0 env s [If v8 e1 e2 e3]) ∧
    (∀env s v9 e pes.
       (∀s' v5 v v' env' v2 p' e'.
          evaluate env s [e] = (s',v5) ∧ v5 = Rval v ∧ pmatch_rows pes s' (HD v) = Match v' ∧ v' = (env',v2) ∧
          v2 = (p',e') ∧ ALL_DISTINCT (pat_bindings p') ⇒
          P0 (env with v := env' ++ env.v) s' [e']) ∧ P0 env s [e] ⇒
       P0 env s [Mat v9 e pes]) ∧
    (∀env s v10 n e1 e2.
       (∀s' v3 vs. evaluate env s [e1] = (s',v3) ∧ v3 = Rval vs ⇒ P0 (env with v updated_by opt_bind n (HD vs)) s' [e2]) ∧
       P0 env s [e1] ⇒
       P0 env s [Let v10 n e1 e2]) ∧
    (∀env s v11 funs e.
       (ALL_DISTINCT (MAP FST funs) ⇒ P0 (env with v := build_rec_env funs env env.v) s [e]) ⇒
       P0 env s [Letrec v11 funs e]) ∧ (∀env s v12 e. P0 env s [e] ⇒ P0 env s [Tick v12 e]) ∧
    (∀s e. P0 <|v := []|> s [e] ⇒ P1 s e) ∧ (∀s. P2 s []) ∧
    (∀s d ds. (∀s' v1. evaluate_dec s d = (s',v1) ∧ v1 = NONE ⇒ P2 s' ds) ∧ P1 s d ⇒ P2 s (d::ds)) ⇒
    (∀v0 v1 v2. P0 v0 v1 v2) ∧ (∀v0 v1. P1 v0 v1) ∧ ∀v0 v1. P2 v0 v1 -/
theorem evaluate_ind :
    ∀ (P0 : environment v → state κ φ → List exp → Prop)
      (P1 : state κ φ → exp → Prop) (P2 : state κ φ → List exp → Prop),
    (∀ env s, P0 env s []) ∧
    (∀ env s e1 e2 es,
      (∀ s' v5 x, evaluate env s [e1] = (s', v5) ∧ v5 = Rval x → P0 env s' (e2 :: es)) ∧
      P0 env s [e1] → P0 env s (e1 :: e2 :: es)) ∧
    (∀ env s v0 l, P0 env s [Lit v0 l]) ∧
    (∀ env s v1 e, P0 env s [e] → P0 env s [Raise v1 e]) ∧
    (∀ env s v2 e pes,
      (∀ s' v6 v10 x v1 env' v3 p' e',
        evaluate env s [e] = (s', v6) ∧ v6 = Rerr v10 ∧ v10 = Rraise x ∧
        pmatch_rows pes s' x = Match v1 ∧ v1 = (env', v3) ∧ v3 = (p', e') ∧
        ALL_DISTINCT (pat_bindings p') →
        P0 { env with v := env' ++ env.v } s' [e']) ∧ P0 env s [e] →
      P0 env s [Handle v2 e pes]) ∧
    (∀ env s v3 es, P0 env s (REVERSE es) → P0 env s [Con v3 none es]) ∧
    (∀ env s v4 cn es, P0 env s (REVERSE es) → P0 env s [Con v4 (some cn) es]) ∧
    (∀ env s v5 n, P0 env s [Var_local v5 n]) ∧
    (∀ env s v6 n e, P0 env s [Fun v6 n e]) ∧
    (∀ env s v7 o es,
      (∀ s' v7' vs x env' e,
        evaluate env s (REVERSE es) = (s', v7') ∧ v7' = Rval vs ∧ o = Src Opapp ∧
        do_opapp (REVERSE vs) = some x ∧ x = (env', e) ∧ s'.clock ≠ 0 →
        P0 env' (dec_clock s') [e]) ∧
      (∀ s' v7' vs x decs v3 ec retv s'',
        evaluate env s (REVERSE es) = (s', v7') ∧ v7' = Rval vs ∧ o ≠ Src Opapp ∧
        o = Src Eval ∧ do_eval (REVERSE vs) s'.eval_config = some x ∧ x = (decs, v3) ∧
        v3 = (ec, retv) ∧
        s'' = { s' with eval_config := ec, ptr_eq_oracle := shift_seq 1 s'.ptr_eq_oracle } ∧
        s''.clock ≠ 0 → P2 (dec_clock s'') decs) ∧
      (∀ s' v7' vs v2 x,
        evaluate env s (REVERSE es) = (s', v7') ∧ v7' = Rval vs ∧ o ≠ Src Opapp ∧
        o ≠ Src Eval ∧ o = Src (ThunkOp ForceThunk) ∧ dest_thunk vs s'.refs = IsThunk v2 x ∧
        v2 = NotEvaluated →
        P0 ⟨[(mlit "f", x)]⟩ s' [AppUnit (Var_local .None (mlit "f"))]) ∧
      P0 env s (REVERSE es) → P0 env s [App v7 o es]) ∧
    (∀ env s v8 e1 e2 e3,
      (∀ s' v3 vs e,
        evaluate env s [e1] = (s', v3) ∧ v3 = Rval vs ∧ do_if (HD vs) e2 e3 = some e →
        P0 env s' [e]) ∧ P0 env s [e1] → P0 env s [If v8 e1 e2 e3]) ∧
    (∀ env s v9 e pes,
      (∀ s' v5 x x' env' v2 p' e',
        evaluate env s [e] = (s', v5) ∧ v5 = Rval x ∧ pmatch_rows pes s' (HD x) = Match x' ∧
        x' = (env', v2) ∧ v2 = (p', e') ∧ ALL_DISTINCT (pat_bindings p') →
        P0 { env with v := env' ++ env.v } s' [e']) ∧ P0 env s [e] →
      P0 env s [Mat v9 e pes]) ∧
    (∀ env s v10 n e1 e2,
      (∀ s' v3 vs, evaluate env s [e1] = (s', v3) ∧ v3 = Rval vs →
        P0 { env with v := opt_bind n (HD vs) env.v } s' [e2]) ∧ P0 env s [e1] →
      P0 env s [Let v10 n e1 e2]) ∧
    (∀ env s v11 funs e,
      (ALL_DISTINCT (MAP Prod.fst funs) → P0 { env with v := build_rec_env funs env env.v } s [e]) →
      P0 env s [Letrec v11 funs e]) ∧
    (∀ env s v12 e, P0 env s [e] → P0 env s [Tick v12 e]) ∧
    (∀ s e, P0 ⟨[]⟩ s [e] → P1 s e) ∧
    (∀ s, P2 s []) ∧
    (∀ s d ds, (∀ s' v1, evaluate_dec s d = (s', v1) ∧ v1 = none → P2 s' ds) ∧
      P1 s d → P2 s (d :: ds)) →
    (∀ v0 v1 v2, P0 v0 v1 v2) ∧ (∀ v0 v1, P1 v0 v1) ∧ ∀ v0 v1, P2 v0 v1 := by
  intro P0 P1 P2 h
  have fe (s : state κ φ) env es :
      fix_clock s (evaluate env s es) = evaluate env s es :=
    (fix_clock_evaluate s env es default []).1
  have fd (s : state κ φ) d : fix_clock s (evaluate_dec s d) = evaluate_dec s d :=
    (fix_clock_evaluate s ⟨[]⟩ [] d []).2.1
  obtain ⟨nil, cons, lit, raise, handle, conNone, conSome, var, fn, app, cond,
    mat, letE, letrec, tick, dec, noDecs, moreDecs⟩ := h
  suffices (∀ env s es, P0 env s es) ∧ (∀ s ds, P2 s ds) ∧ ∀ s e, P1 s e from
    ⟨this.1, this.2.2, this.2.1⟩
  apply evaluate.mutual_induct P0 P2 P1
  case case13 | case14 =>
    intro env s t cn es
    cases cn <;> intros
    · exact conNone _ _ _ _ (by assumption)
    · exact conSome _ _ _ _ _ (by assumption)
  all_goals
    intros
    first
    | apply nil | apply cons | apply lit | apply raise | apply handle
    | apply var | apply fn | apply app | apply cond | apply mat | apply letE
    | apply letrec | apply tick | apply dec | apply noDecs | apply moreDecs
  all_goals
    clear nil cons lit raise handle conNone conSome var fn app cond mat letE letrec tick dec noDecs moreDecs
    try assumption
  all_goals
    try simp only [fe, fd, MAP, List.attach_map_val (f := @Prod.fst varN (varN × exp))] at *
    try grind only

/- HOL4: initial_state ffi k ec pe =
    <| clock       := k
     ; refs        := []
     ; ffi         := ffi
     ; globals     := []
     ; eval_config := ec
     ; ptr_eq_oracle := pe
     |> :('c,'ffi) flatSem$state -/
def initial_state (io : ffi_state φ) (k : Nat) (ec : install_config κ) (pe : Nat → Nat → Prop) :
    state κ φ := ⟨k, [], io, [], ec, pe⟩

/- HOL4: semantics (ec:'c install_config) (ffi:'ffi ffi_state) pe prog =
    if ∃k. SND (evaluate_decs (initial_state ffi k ec pe) prog)
           = SOME (Rabort Rtype_error)
      then Fail
    else
    case some res.
      ∃k s r outcome.
        evaluate_decs (initial_state ffi k ec pe) prog = (s,r) ∧
        (case r of
         | SOME (Rabort (Rffi_error e)) => outcome = FFI_outcome e
         | SOME (Rabort _) => F
         | _ => outcome = Success) ∧
        res = Terminate outcome s.ffi.io_events
    of SOME res => res
     | NONE =>
       Diverge
         (lprefix_lub$build_lprefix_lub
           (IMAGE (λk. fromList
             (FST (evaluate_decs (initial_state ffi k ec pe) prog)).ffi.io_events)
               UNIV)) -/
def semantics (ec : install_config κ) (io : ffi_state φ) (pe : Nat → Nat → Prop)
    (prog : List exp) : behaviour :=
  if ∃ k, (evaluate_decs (initial_state io k ec pe) prog).2 = some (Rabort Rtype_error) then Fail
  else
    match option_some (fun res => ∃ k s r oc,
      evaluate_decs (initial_state io k ec pe) prog = (s, r) ∧
      (match r with
       | some (Rabort (Rffi_error e)) => oc = FFI_outcome e
       | some (Rabort _) => False
       | _ => oc = Success) ∧ res = Terminate oc s.ffi.io_events) with
    | some res => res
    | none => Diverge (build_lprefix_lub
        (IMAGE (fun k => llist.fromList (evaluate_decs (initial_state io k ec pe) prog).1.ffi.io_events)
          UNIV))

end flatSem
