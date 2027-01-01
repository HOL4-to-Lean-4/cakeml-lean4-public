import CakeML.Translator.MlProg
import CakeML.Basis.Pure.Mlvector
import CakeML.Basis.Pure.Mlint
import CakeML.Prelude.Translator
import CakeML.Prelude.WordShifts
import CakeML.Prelude.LogicalOverloads
import CakeML.Aux.PartA.Concat

noncomputable section
open Classical
namespace ml_translator
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps ml_prog fpSem


variable {α β : Type}

/- HOL4: Definition empty_state_def:
  empty_state = <|
    clock := 0;
    refs := empty_store;
    (* force the ffi state to unit
       the monadic translator must be used for FFI calls *)
    ffi := initial_ffi_state ARB ();
    next_type_stamp := 0;
    next_exn_stamp := 0;
  (HOL4 text removed)
    ptr_eq_oracle := K (K F);
    eval_oracle := K (F,K (K (K 0)))|> -/
local instance : Nonempty (oracle Unit) := ⟨fun _ _ _ _ => Oracle_return () []⟩

def empty_state : state Unit :=
  { clock := 0, refs := [], ffi := initial_ffi_state ARB (), next_type_stamp := 0,
    next_exn_stamp := 0, eval_state := none, ptr_eq_oracle := fun _ _ => False,
    eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: Definition build_state_def:
  build_state refs po =
    empty_state with <| refs := refs; ptr_eq_oracle := po |> -/
def build_state (rs : store v) (po : Nat → Nat → Prop) :=
  {empty_state with refs := rs, ptr_eq_oracle := po}
/- HOL4: Definition Eval_def:
  Eval env exp P =
    !refs po. ?res refs' po'.
      eval_rel
        (build_state refs po) env exp
        (build_state (refs ++ refs') po') res /\
      P (res:v) -/
def Eval (e : sem_env v) (a : exp) (P : v → Prop) :=
  ∀ rs po, ∃ x more po', eval_rel (build_state rs po) e a (build_state (rs ++ more) po') x ∧ P x
/- HOL4: Definition AppReturns_def: (* think of this as a Hoare triple {P} cl {Q} *)
  AppReturns P cl Q =
    !v. P v ==>
      !refs po. ?env exp refs' po' u.
        do_opapp [cl;v] = SOME (env,exp) /\
        eval_rel (build_state refs po) env exp
                 (build_state (refs++refs') po') u /\
        Q u -/
def AppReturns (P : v → Prop) (cl : v) (Q : v → Prop) :=
  ∀ x, P x → ∀ rs po, ∃ e a more po' u,
    do_opapp [cl,x] = some (e,a) ∧ eval_rel (build_state rs po) e a
      (build_state (rs ++ more) po') u ∧ Q u
/- HOL4: Definition Arrow_def:
  Arrow a b =
    \f v. !x. AppReturns (a x) v (b (f x)) -/
def Arrow (a : α → v → Prop) (b : β → v → Prop) (f : α → β) (u : v) :=
  ∀ x, AppReturns (a x) u (b (f x))
/- HOL4: Definition Eq_def:
  Eq (abs:'a->v->bool) x =
    (\y v. (x = y) /\ abs y v) -/
def Eq (a : α → v → Prop) (x y : α) (u : v) := x = y ∧ a y u
/- HOL4: Definition And_def:
  And a P x v = (P x /\ a (x:'a) (v:v)) -/
def And (a : α → v → Prop) (P : α → Prop) (x : α) (u : v) := P x ∧ a x u
/- HOL4: Definition UNIT_v_def:
  UNIT_v (u : unit) = (Conv NONE []) -/
def UNIT_v (x : Unit) : v :=
  Conv none []
/- HOL4: Definition UNIT_TYPE_def:
  UNIT_TYPE (u:unit) (v:v) = (v = Conv NONE []) -/
def UNIT_TYPE (x : Unit) (u : v) := u = UNIT_v x
/- HOL4: Definition INT_v_def:
  INT_v i = Litv (IntLit i) -/
def INT_v (x : Int) : v :=
  Litv (IntLit x)
/- HOL4: Definition INT_def:
  INT i = \v:v. (v = Litv (IntLit i)) -/
def INT (x : Int) (u : v) := u = INT_v x
/- HOL4: Definition NUM_v_def:
  NUM_v n = INT_v (& n) -/
def NUM_v (x : Nat) : v :=
  Litv (IntLit ↑x)
/- HOL4: Definition NUM_def:
  NUM n = INT (& n) -/
def NUM (x : Nat) (u : v) := u = NUM_v x
/- HOL4: Definition BOOL_v_def:
  BOOL_v b = Boolv b -/
def BOOL_v (x : Prop) : v :=
  Boolv x
/- HOL4: Definition BOOL_def:
  BOOL b = \v:v. (v = Boolv b) -/
def BOOL (x : Prop) (u : v) := u = BOOL_v x
/- HOL4: Definition WORD_v_def:
  WORD_v (w:'a word) =
    if dimindex (:'a) <= 8
    then Litv (Word8 (w2w w << (8 - dimindex (:'a))))
    else if dimindex (:'a) <= 64
    then Litv (Word64 (w2w w << (64 - dimindex (:'a))))
    else Conv NONE [] -/
def WORD_v (x : word α) : v :=
  if dimindex α ≤ 8 then Litv (Word8 ((w2w x : word8) <<< (8 - dimindex α)))
  else if dimindex α ≤ 64 then Litv (Word64 ((w2w x : word64) <<< (64 - dimindex α))) else Conv none []
/- HOL4: Definition WORD_def:
  WORD (w:'a word) =
    \v:v. dimindex (:'a) <= 64 /\
          (v = Litv (if dimindex (:'a) <= 8
                     then Word8 (w2w w << (8 - dimindex (:'a)))
                     else Word64 (w2w w << (64 - dimindex (:'a))))) -/
def WORD (x : word α) (u : v) := dimindex α ≤ 64 ∧ u = WORD_v x
/- HOL4: Definition FLOAT64_def:
  FLOAT64 (f:(52,11)float) =
    λv:v. v = Litv (Float64 (machine_ieee$float_to_fp64 f)) -/
def FLOAT64 (x : float (Fin 52) (Fin 11)) (u : v) := u = Litv (Float64 (float_to_fp64 x))
/- HOL4: Definition CHAR_v_def:
  CHAR_v (c:char) = Litv (Char c) -/
def CHAR_v (x : char) : v :=
  Litv (ast.Char x)
/- HOL4: Definition CHAR_def:
  CHAR (c:char) = \v:v. (v = Litv (Char c)) -/
def CHAR (x : char) (u : v) := u = CHAR_v x
/- HOL4: Definition STRING_v_def:
  STRING_v s = Litv (StrLit s) -/
def STRING_v (x : mlstring) : v :=
  Litv (StrLit x)
/- HOL4: Definition STRING_TYPE_def:
  STRING_TYPE s = \v:v. (v = Litv (StrLit s)) -/
def STRING_TYPE (x : mlstring) (u : v) := u = STRING_v x
/- HOL4: Definition HOL_STRING_v_def:
  HOL_STRING_v cs = STRING_v (implode cs) -/
def HOL_STRING_v (x : string) : v :=
  Litv (StrLit (implode x))
/- HOL4: Definition HOL_STRING_TYPE_def:
  HOL_STRING_TYPE cs = STRING_TYPE (implode cs) -/
def HOL_STRING_TYPE (x : string) (u : v) := u = HOL_STRING_v x

/- HOL4: Definition CONTAINER_def:
  CONTAINER x = x -/
def CONTAINER (x : α) := x
/- HOL4: Definition TAG_def:
  TAG n x = x -/
def TAG (_ : α) (x : β) := x
/- HOL4: Definition PRECONDITION_def:
  PRECONDITION b = (b:bool) -/
def PRECONDITION (x : Prop) := x
/- HOL4: Definition PreImp_def:
  PreImp b1 b2 = (PRECONDITION b1 ==> b2) -/
def PreImp (x y : Prop) := PRECONDITION x → y
/- HOL4: Definition PreImpEval_def:
  PreImpEval b env code P = PreImp b (Eval env code P) -/
def PreImpEval (b : Prop) (e : sem_env v) (a : exp) (P : v → Prop) := PreImp b (Eval e a P)
/- HOL4: Definition LOOKUP_VAR_def:
  LOOKUP_VAR name env x = (lookup_var name env = SOME x) -/
def LOOKUP_VAR (n : varN) (e : sem_env v) (x : v) := lookup_var n e = some x

/- HOL4: Definition no_closures_def:
  (no_closures (Conv _ vs) = EVERY no_closures vs) /\
  (no_closures (Vectorv vs) = EVERY no_closures vs) /\
  (no_closures (Closure _ _ _) = F) /\
  (no_closures (Recclosure _ _ _) = F) /\
  (no_closures (Env _ _) = F) /\
  (no_closures _ = T) -/
def no_closures : v → Prop
  | .Conv _ vs | .Vectorv vs => ∀ x ∈ vs, no_closures x
  | .Closure .. | .Recclosure .. | .Env .. => False
  | _ => True

mutual
/- HOL4: Definition types_match_def:
  (types_match (Litv l1) (Litv l2) = lit_same_type l1 l2) /\
  (types_match (Loc b1 l1) (Loc b2 l2) = (b1 ∧ b2)) /\
  (types_match (Conv cn1 vs1) (Conv cn2 vs2) =
    (ctor_same_type cn1 cn2 /\ ((cn1 = cn2) ⇒ types_match_list vs1 vs2))) /\
  (types_match _ _ = F) /\
  (types_match_list [] [] = T) /\
  (types_match_list (v1::vs1) (v2::vs2) =
    (types_match v1 v2 /\ types_match_list vs1 vs2)) /\
(* We could change this case to T, or change the semantics to have a type error
 * when equality reaches unequal-length lists *)
  (types_match_list _ _ = F) -/
def types_match : v → v → Prop
  | .Litv a, .Litv b => lit_same_type a b
  | .Loc a _, .Loc b _ => a ∧ b
  | .Conv a xs, .Conv b ys => ctor_same_type a b ∧ (a = b → types_match_list xs ys)
  | _, _ => False
/- HOL4: Definition types_match_def:
  (types_match (Litv l1) (Litv l2) = lit_same_type l1 l2) /\
  (types_match (Loc b1 l1) (Loc b2 l2) = (b1 ∧ b2)) /\
  (types_match (Conv cn1 vs1) (Conv cn2 vs2) =
    (ctor_same_type cn1 cn2 /\ ((cn1 = cn2) ⇒ types_match_list vs1 vs2))) /\
  (types_match _ _ = F) /\
  (types_match_list [] [] = T) /\
  (types_match_list (v1::vs1) (v2::vs2) =
    (types_match v1 v2 /\ types_match_list vs1 vs2)) /\
(* We could change this case to T, or change the semantics to have a type error
 * when equality reaches unequal-length lists *)
  (types_match_list _ _ = F) -/
def types_match_list : List v → List v → Prop
  | [], [] => True
  | x::xs, y::ys => types_match x y ∧ types_match_list xs ys
  | _, _ => False
end
/- HOL4: Definition EqualityType_def:
  EqualityType (abs:'a->v->bool) <=>
    (!x1 v1. abs x1 v1 ==> no_closures v1) /\
    (!x1 v1 x2 v2. abs x1 v1 /\ abs x2 v2 ==> ((v1 = v2) = (x1 = x2))) /\
    (!x1 v1 x2 v2. abs x1 v1 /\ abs x2 v2 ==> types_match v1 v2) -/
def EqualityType (a : α → v → Prop) :=
  (∀ x u, a x u → no_closures u) ∧
  (∀ x u y w, a x u ∧ a y w → (u = w ↔ x = y)) ∧
  (∀ x u y w, a x u ∧ a y w → types_match u w)
/- HOL4: Definition EqualityType_at_def:
  EqualityType_at (abs:'a->v->bool) x <=>
    (!v. abs x v ==> no_closures v) /\
    (!v x2 v2. abs x v /\ abs x2 v2 ==> ((v = v2) = (x = x2))) /\
    (!v x2 v2. abs x v /\ abs x2 v2 ==> types_match v v2) -/
def EqualityType_at (a : α → v → Prop) (x : α) :=
  (∀ u, a x u → no_closures u) ∧
  (∀ u y w, a x u ∧ a y w → (u = w ↔ x = y)) ∧
  (∀ u y w, a x u ∧ a y w → types_match u w)
/- HOL4: Definition IsTypeRep_def:
  IsTypeRep f R <=> (!x. R x (f x : v)) -/
def IsTypeRep (f : α → v) (R : α → v → Prop) := ∀ x, R x (f x)
/- HOL4: Definition DUMMY_TYPE_REP_v:
  DUMMY_TYPE_REP_v x = UNIT_v () -/
def DUMMY_TYPE_REP_v (_ : α) := UNIT_v ()
/- HOL4: Definition ptr_eq_def:
  ptr_eq x y = (x = y:'a) -/
def ptr_eq (x y : α) := x = y
/- HOL4: Definition SafeVar_def:
  SafeVar = Var -/
def SafeVar := ast.Var
/- HOL4: Definition num_of_int_def:
  num_of_int i = Num (ABS i) -/
def num_of_int (i : Int) := i.natAbs
/- HOL4: Definition sub_check_def:
  sub_check (n:num) m = n - m -/
def sub_check (n m : Nat) := n - m
/- HOL4: Definition shift_count8_def:
  shift_count8 sh n : word8 =
    n2w (if sh = Ror then n MOD 8 else MIN n 8) -/
def shift_count8 (s : shift) (n : Nat) : word8 := n2w (if s = Ror then n % 8 else min n 8)
/- HOL4: Definition shift_count64_def:
  shift_count64 sh n : word64 =
    n2w (if sh = Ror then n MOD 64 else MIN n 64) -/
def shift_count64 (s : shift) (n : Nat) : word64 := n2w (if s = Ror then n % 64 else min n 64)

abbrev F64 := float (Fin 52) (Fin 11)

/- HOL4: Definition lift_fp_top_def:
  lift_fp_top f f1 f2 f3 =
  fp64_to_float (fp_top_comp f (float_to_fp64 f1) (float_to_fp64 f2)
                             (float_to_fp64 f3)) -/
def lift_fp_top (f : α) (x y z : F64) :=
  fp64_to_float (fp_top_comp f (float_to_fp64 x) (float_to_fp64 y) (float_to_fp64 z))
/- HOL4: Definition float64_fix_NaN_def:
  float64_fix_NaN (f:(52,11)float) = fp64_to_float (fix_NaN (float_to_fp64 f)) -/
def float64_fix_NaN (x : F64) := fp64_to_float (fix_NaN (float_to_fp64 x))
/- HOL4: Definition float64_fma_def:
  float64_fma (f1:(52,11)float) f2 f3 =
  float64_fix_NaN (SND (float_mul_add roundTiesToEven f1 f2 f3)) -/
def float64_fma (x y z : F64) := float64_fix_NaN (float_mul_add roundTiesToEven x y z).2
/- HOL4: Definition lift_fp_bop_def:
  lift_fp_bop f f1 f2 =
  fp64_to_float (fp_bop_comp f (float_to_fp64 f1) (float_to_fp64 f2)) -/
def lift_fp_bop (f : fp_bop) (x y : F64) := fp64_to_float (fp_bop_comp f (float_to_fp64 x) (float_to_fp64 y))
/- HOL4: Definition lift_fp_cmp_def:
  lift_fp_cmp f f1 f2 = fp_cmp f (float_to_fp64 f1) (float_to_fp64 f2) -/
def lift_fp_cmp (f : opb) (x y : F64) := fp_cmp f (float_to_fp64 x) (float_to_fp64 y)
/- HOL4: Definition float64_equal_def:
  float64_equal f1 f2 = fp64_equal (float_to_fp64 f1) (float_to_fp64 f2) -/
def float64_equal (x y : F64) := fp64_equal (float_to_fp64 x) (float_to_fp64 y)
/- HOL4: Definition lift_fp_uop_def:
  lift_fp_uop f f1 = fp64_to_float (fp_uop_comp f (float_to_fp64 f1)) -/
def lift_fp_uop (f : fp_uop) (x : F64) := fp64_to_float (fp_uop_comp f (float_to_fp64 x))
/- HOL4: Definition float64_sub_def:
  float64_sub = lift_fp_bop FP_Sub -/
def float64_sub := lift_fp_bop FP_Sub
/- HOL4: Definition float64_sqrt_def:
  float64_sqrt = lift_fp_uop FP_Sqrt -/
def float64_sqrt := lift_fp_uop FP_Sqrt
/- HOL4: Definition float64_neg_def:
  float64_neg = lift_fp_uop FP_Neg -/
def float64_neg := lift_fp_uop FP_Neg
/- HOL4: Definition float64_mul_def:
  float64_mul = lift_fp_bop FP_Mul -/
def float64_mul := lift_fp_bop FP_Mul
/- HOL4: Definition float64_less_equal_def:
  float64_less_equal = lift_fp_cmp Leq -/
def float64_less_equal := lift_fp_cmp Leq
/- HOL4: Definition float64_less_def:
  float64_less = lift_fp_cmp Lt -/
def float64_less := lift_fp_cmp Lt
/- HOL4: Definition float64_greater_equal_def:
  float64_greater_equal = lift_fp_cmp Geq -/
def float64_greater_equal := lift_fp_cmp Geq
/- HOL4: Definition float64_greater_def:
  float64_greater = lift_fp_cmp Gt -/
def float64_greater := lift_fp_cmp Gt
/- HOL4: Definition float64_div_def:
  float64_div = lift_fp_bop FP_Div -/
def float64_div := lift_fp_bop FP_Div
/- HOL4: Definition float64_add_def:
  float64_add = lift_fp_bop FP_Add -/
def float64_add := lift_fp_bop FP_Add
/- HOL4: Definition float64_abs_def:
  float64_abs = lift_fp_uop FP_Abs -/
def float64_abs := lift_fp_uop FP_Abs

/- HOL4: Definition LIST_TYPE_def:
  (LIST_TYPE a (x_2::x_1) v <=>
     ?v2_1 v2_2.
       v = Conv (SOME (TypeStamp «::» 1 1)) [v2_1; v2_2] /\
       a x_2 v2_1 /\ LIST_TYPE a x_1 v2_2) /\
  (LIST_TYPE a [] v <=>
     v = Conv (SOME (TypeStamp «[]» 1 0)) []) -/
def LIST_TYPE (a : α → v → Prop) : List α → v → Prop
  | x :: xs, u => ∃ y z, u = Conv (some (TypeStamp (mlit "::") 1 1)) [y,z] ∧ a x y ∧ LIST_TYPE a xs z
  | [], u => u = Conv (some (TypeStamp (mlit "[]") 1 0)) []
/- HOL4: Definition LIST_v_def:
  LIST_v a_v [] = Conv (SOME (TypeStamp «[]» 1 0)) [] /\
  LIST_v a_v (x :: xs) = Conv (SOME (TypeStamp «::» 1 1)) [a_v x; LIST_v a_v xs] -/
def LIST_v (a : α → v) : List α → v
  | [] => Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x :: xs => Conv (some (TypeStamp (mlit "::") 1 1)) [a x, LIST_v a xs]
/- HOL4: Definition PAIR_TYPE_def:
    PAIR_TYPE a b (x_2:'a,x_1:'b) v <=>
    ?v1_1 v1_2. v = Conv NONE [v1_1; v1_2] /\ a x_2 v1_1 /\ b x_1 v1_2 -/
def PAIR_TYPE (a : α → v → Prop) (b : β → v → Prop) (p : α × β) (u : v) :=
  ∃ x y, u = Conv none [x,y] ∧ a p.1 x ∧ b p.2 y
/- HOL4: Definition PAIR_v_def:
  PAIR_v a_v b_v (x, y) = Conv NONE [a_v x; b_v y] -/
def PAIR_v (a : α → v) (b : β → v) (p : α × β) := Conv none [a p.1,b p.2]
/- HOL4: Definition VECTOR_TYPE_def:
  VECTOR_TYPE a (Vector l) v <=>
    ?l'. v = Vectorv l' /\ LENGTH l = LENGTH l' /\ LIST_REL a l l' -/
def VECTOR_TYPE (a : α → v → Prop) : regexp_compiler.vector α → v → Prop
  | .Vector l, u => ∃ l', u = Vectorv l' ∧ l.length = l'.length ∧ LIST_REL a l l'
/- HOL4: Definition VECTOR_v_def:
  VECTOR_v v_a (Vector l) = Vectorv (MAP v_a l) -/
def VECTOR_v (a : α → v) : regexp_compiler.vector α → v
  | .Vector l => Vectorv (l.map a)
/- HOL4: Definition force_unit_type_def[simp,compute]:
  force_unit_type (u:unit) x = x -/
def force_unit_type (_ : Unit) (x : α) := x
/- HOL4: Definition force_gc_to_run_def:
  force_gc_to_run (i1:int) (i2:int) = () -/
def force_gc_to_run (_ _ : Int) := ()
/- HOL4: Definition force_out_of_memory_error_def:
  force_out_of_memory_error (x:'a) = x -/
def force_out_of_memory_error (x : α) := x
/- HOL4: Definition pure_seq_def:
  pure_seq x y = y -/
def pure_seq (_ : α) (y : β) := y
/- HOL4: Definition assert_shape_def:
  assert_shape (sa:shape_assert) x = x -/
def assert_shape (_ : shape_assert) (x : α) := x
/- HOL4: Definition FALSE_def:
  FALSE = F -/
def FALSE := False
/- HOL4: Definition TRUE_def:
  TRUE = T -/
def TRUE := True
/- HOL4: Definition MEMBER_def:
  (MEMBER (x:'a) [] <=> F) /\
  (MEMBER x (y::ys) <=> (x = y) \/ MEMBER x ys) -/
def MEMBER (x : α) (l : List α) := x ∈ l
/- HOL4: Definition ASHADOW_def:
  (ASHADOW [] = []) /\
  (ASHADOW (x::xs) =
     if EXISTS (\y. FST x = FST y) xs
     then x :: ASHADOW (FILTER (\y. FST x <> FST y) xs)
     else x :: ASHADOW xs) -/
def ASHADOW : List (α × β) → List (α × β)
  | [] => []
  | x::xs => x :: ASHADOW (xs.filter fun y => decide (x.1 ≠ y.1))
termination_by l => l.length
decreasing_by simp only [List.length_cons, List.length_unattach]; apply Nat.lt_succ_of_le; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
/- HOL4: Definition type_names_def:
  (type_names [] names = names) /\
  (type_names (Dtype _ tds :: xs) names =
     type_names xs (MAP (FST o SND) tds ++ names)) /\
  (type_names (x :: xs) names = type_names xs names) -/
def type_names : List dec → List mlstring → List mlstring
  | [], ns => ns
  | .Dtype _ ts :: ds, ns => type_names ds (ts.map (fun p => p.2.1) ++ ns)
  | _ :: ds, ns => type_names ds ns
/- HOL4: Definition no_change_refs_def:
  no_change_refs (Lit _) = T /\
  no_change_refs (Var _) = T /\
  no_change_refs (Fun _ _) = T /\
  no_change_refs (Let _ e1 e2) = (no_change_refs e1 /\ no_change_refs e2) /\
  no_change_refs (If e1 e2 e3) =
    (no_change_refs e1 /\ no_change_refs e2 /\ no_change_refs e3) /\
  no_change_refs (Raise e) = no_change_refs e /\
  no_change_refs (Letrec _ e) = no_change_refs e /\
  no_change_refs (Con _ es) = EVERY no_change_refs es /\
  no_change_refs (Tannot e _) = no_change_refs e /\
  no_change_refs (Lannot e _) = no_change_refs e /\
  no_change_refs (Assert e _) = no_change_refs e /\
  no_change_refs (Mat e pats) =
    (no_change_refs e /\ EVERY no_change_refs (MAP SND pats)) /\
  no_change_refs (App oper es) = ((case oper of
          Opassign => F
        | Opapp => F
        | Eval => F
        | Opref => F
        | Aw8alloc => F
        | Aw8update => F
        | Aw8update_unsafe => F
        | Aw8updateBit_unsafe => F
        | Aw8updateBit => F
        | CopyStrAw8 => F
        | CopyAw8Aw8 => F
        | CopyVecArr => F
        | CopyArrArr => F
        | XorAw8Str_unsafe => F
        | Aalloc => F
        | AallocEmpty => F
        | AallocFixed => F
        | Aupdate => F
        | Aupdate_unsafe => F
        | FFI _ => F
        | ThunkOp _ => F
        | _ => T) ∧ EVERY no_change_refs es) /\
  no_change_refs _ = F -/
def no_change_refs : exp → Prop
  | .Lit _ | .Ident _ | .Fun .. => True
  | .Let _ a b => no_change_refs a ∧ no_change_refs b
  | .If a b c => no_change_refs a ∧ no_change_refs b ∧ no_change_refs c
  | .Raise a | .Letrec _ a | .Tannot a _ | .Lannot a _ | .Assert a _ => no_change_refs a
  | .Con _ xs => ∀ x ∈ xs, no_change_refs x
  | .Mat a ps => no_change_refs a ∧ ∀ p ∈ ps, no_change_refs p.2
  | .App op xs =>
    (match op with
     | .Opassign | .Opapp | .Eval | .Opref | .Aw8alloc | .Aw8update | .Aw8update_unsafe
     | .Aw8updateBit_unsafe | .Aw8updateBit | .CopyStrAw8 | .CopyAw8Aw8 | .CopyVecArr
     | .CopyArrArr | .XorAw8Str_unsafe | .Aalloc | .AallocEmpty | .AallocFixed | .Aupdate
     | .Aupdate_unsafe | .FFI _ | .ThunkOp _ => False
     | _ => True) ∧ ∀ x ∈ xs, no_change_refs x
  | _ => False
termination_by x => sizeOf x
decreasing_by
  all_goals simp_wf
  all_goals first | omega | skip
  all_goals
    rename_i h
    have g := List.sizeOf_lt_of_mem h
    first | omega | (cases p; simp_all; omega)

/- HOL4: Definition Mat_cases_def:
  Mat_cases (INL (vars,x:exp)) = [(Pcon NONE (MAP Pvar vars),x)] /\
  Mat_cases (INR ps) =
    MAP (\ (name,vars,x:exp,t:stamp).
      (Pcon (SOME name) (MAP Pvar vars),x)) ps -/
def Mat_cases : (List varN × exp) ⊕ List («namespace».id modN conN × List varN × exp × stamp) → List (pat × exp)
  | .inl (ns,x) => [(Pcon none (ns.map Pvar),x)]
  | .inr ps => ps.map fun (n,ns,x,_) => (Pcon (some n) (ns.map Pvar),x)
/- HOL4: Definition good_cons_env_def:
  good_cons_env ps env <=>
    EVERY (\ (name,vars,x,t).
      ALL_DISTINCT (pats_bindings (MAP Pvar vars)) /\
      lookup_cons name env = SOME (LENGTH vars, t)) ps /\
    let (name,vars,x,t1) = HD ps in
      EVERY (\ (name,vars,x,t2). same_type t1 t2) ps -/
def good_cons_env [Nonempty α] (ps : List («namespace».id modN conN × List varN × α × stamp)) (e : sem_env v) :=
  EVERY (fun (n,ns,_,t) => ALL_DISTINCT (pats_bindings (ns.map Pvar)) ∧ lookup_cons n e = some (ns.length,t)) ps ∧
  EVERY (fun p => same_type (HD ps).2.2.2 p.2.2.2) ps
/- HOL4: Definition write_list_def:
  write_list [] (env:v sem_env) = env /\
  write_list ((n,v)::xs) env = write_list xs (write n v env) -/
def write_list : List (varN × v) → sem_env v → sem_env v
  | [], e => e
  | (n,x)::xs, e => write_list xs (write n x e)

/- HOL4: $FUN_FORALL = (λabs a v. ∀y. abs y a v) -/
def FUN_FORALL (a : α → β → v → Prop) (x : β) (u : v) := ∀ y, a y x u
/- HOL4: $FUN_EXISTS = (λabs a v. ∃y. abs y a v) -/
def FUN_EXISTS (a : α → β → v → Prop) (x : β) (u : v) := ∃ y, a y x u

/- HOL4: Overload True_ast[local] = “App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]” -/
abbrev True_ast := App (Test (Compare Leq) IntT) [Lit (IntLit 0), Lit (IntLit 0)]
/- HOL4: Overload False_ast[local] = “App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]” -/
abbrev False_ast := App (Test (Compare Lt) IntT) [Lit (IntLit 0), Lit (IntLit 0)]
/- HOL4: Overload ShiftExp[local] =
  ``\sz sh n x.
      App (Arith (Shift sh) (WordT sz))
        [x; Lit (if sz = W8 then Word8 (shift_count8 sh n)
                 else Word64 (shift_count64 sh n))]``; -/
abbrev ShiftExp (sz : word_size) (sh : shift) (n : Nat) (x : exp) :=
  App (Arith (Shift sh) (WordT sz)) [x, Lit (if sz = W8 then Word8 (shift_count8 sh n) else Word64 (shift_count64 sh n))]

end ml_translator

namespace Aux.M5PartA
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps ml_prog fpSem ml_translator

open ml_translator (Eval)
variable {env : sem_env v} {e a b c : exp} {P Q R S : v → Prop}
  {s t u : state Unit} {x y : v} {o : op}

theorem run (h : eval_rel s env e t x) (j : Nat) :
    ∃ k, evaluate {s with clock := k} env [e] = ({t with clock := j}, Rval [x]) := by
  obtain ⟨_, k, l, he⟩ := h
  exact evaluate_set_clock _ _ _ _ _ ⟨he, by simp⟩ j

theorem weaken (h : Eval env e P) (f : ∀ x, P x → Q x) : Eval env e Q := by
  intro rs po
  obtain ⟨x, more, po', he, hx⟩ := h rs po
  exact ⟨x, more, po', he, f x hx⟩

theorem constEval (x : v) (hx : P x)
    (h : ∀ s : state Unit, evaluate s env [e] = (s, Rval [x])) : Eval env e P := by
  intro rs po
  refine ⟨x, [], po, ?_, hx⟩
  rw [List.append_nil]
  exact ⟨rfl, 0, 0, h _⟩

theorem litEval {l : ast.lit} (h : P (Litv l)) : Eval env (Lit l) P :=
  constEval _ h (fun _ => evaluate_def.2.2.1 _ _ _)

def Runs (s : state Unit) (env : sem_env v) (es : List exp) (t : state Unit) (vs : List v) :=
  ∀ j, ∃ k, evaluate {s with clock := k} env es = ({t with clock := j}, Rval vs)

theorem consRun {es : List exp} {vs : List v} (h : eval_rel s env e t x)
    (g : Runs t env es u vs) : Runs s env (e :: es) u (x :: vs) := by
  intro j
  obtain ⟨l, hl⟩ := g j
  obtain ⟨k, hk⟩ := run h l
  refine ⟨k, ?_⟩
  rw [evaluate_cons, hk]
  simp only [hl, List.singleton_append]

def Regular (o : op) := o ≠ Opapp ∧ o ≠ ThunkOp ForceThunk ∧ o ≠ ast.Eval ∧ o ≠ PtrEq

def Gives (o : op) (xs : List v) (P : v → Prop) :=
  ∃ z, P z ∧ ∀ (rs : store v) (f : ffi_state Unit), do_app (rs,f) o xs = some ((rs,f), Rval z)

theorem appRun {es : List exp} {vs : List v} {rs more : store v} {po po' : Nat → Nat → Prop}
    (reg : Regular o)
    (h : Runs (build_state rs po) env es.reverse (build_state (rs ++ more) po') vs.reverse)
    (g : Gives o vs P) :
    ∃ z extra p, eval_rel (build_state rs po) env (App o es) (build_state (rs ++ extra) p) z ∧ P z := by
  obtain ⟨z, hz, hd⟩ := g
  obtain ⟨k, hk⟩ := h 0
  refine ⟨z, more, po', ⟨rfl, k, 0, ?_⟩, hz⟩
  rw [evaluate_def.2.2.2.2.2.2.2.2.1]
  simp only [REVERSE, hk, if_neg reg.1, if_neg reg.2.1, if_neg reg.2.2.1,
    if_neg reg.2.2.2, List.reverse_reverse, hd, list_result]
  <;> rfl

theorem unary (ha : Eval env a P) (reg : Regular o)
    (g : ∀ x, P x → Gives o [x] Q) : Eval env (App o [a]) Q := by
  intro rs po
  obtain ⟨x, m, p, hx, px⟩ := ha rs po
  exact appRun (vs := [x]) reg (run hx) (g x px)

theorem binary (ha : Eval env a P) (hb : Eval env b Q) (reg : Regular o)
    (g : ∀ x y, P x → Q y → Gives o [x,y] R) : Eval env (App o [a,b]) R := by
  intro rs po
  obtain ⟨y, m, p, hy, py⟩ := hb rs po
  obtain ⟨x, n, q, hx, px⟩ := ha (rs ++ m) p
  rw [List.append_assoc] at hx
  exact appRun (vs := [x,y]) reg (consRun hy (run hx)) (g x y px py)

theorem ternary (ha : Eval env a P) (hb : Eval env b Q) (hc : Eval env c R) (reg : Regular o)
    (g : ∀ x y z, P x → Q y → R z → Gives o [x,y,z] S) : Eval env (App o [a,b,c]) S := by
  intro rs po
  obtain ⟨z, m, p, hz, pz⟩ := hc rs po
  obtain ⟨y, n, q, hy, py⟩ := hb (rs ++ m) p
  obtain ⟨x, l, r, hx, px⟩ := ha (rs ++ m ++ n) q
  rw [List.append_assoc (rs ++ m), List.append_assoc rs m (n ++ l)] at hx
  exact appRun (vs := [x,y,z]) reg (consRun hz (consRun hy (run hx))) (g x y z px py pz)

theorem funIff {n : mlstring} : Eval env (Fun n e) P ↔ P (Closure env n e) := by
  constructor
  · intro h
    obtain ⟨w,_,_,⟨_,_,_,he⟩,hw⟩ := h [] (fun _ _ => False)
    rw [evaluate_def.2.2.2.2.2.2.2.1] at he
    cases he
    exact hw
  · exact fun h => constEval _ h (fun _ => evaluate_def.2.2.2.2.2.2.2.1 _ _ _ _)

theorem varIff {n : «namespace».id modN varN} :
    Eval env (Var n) P ↔ ∃ w, nsLookup env.v n = some w ∧ P w := by
  constructor
  · intro h
    obtain ⟨w,_,_,⟨_,_,_,he⟩,hw⟩ := h [] (fun _ _ => False)
    refine ⟨w,?_,hw⟩
    rw [evaluate_def.2.2.2.2.2.2.1] at he
    split at he <;> simp_all
  · rintro ⟨w,h,hw⟩
    exact constEval w hw (fun _ => by rw [evaluate_def.2.2.2.2.2.2.1, h])

theorem lookupWrite (n m : mlstring) (w : v) (env : sem_env v) :
    nsLookup (write m w env).v (Short n) = if m = n then some w else nsLookup env.v (Short n) := by
  unfold write
  cases env.v <;> simp [nsBind, nsLookup, ALOOKUP, eq_comm]

theorem letEval {n : Option mlstring} (h : Eval env a P)
    (g : ∀ w, P w → Eval {env with v := nsOptBind n w env.v} b Q) :
    Eval env (Let n a b) Q := by
  intro rs po
  obtain ⟨w,m,p,hw,pw⟩ := h rs po
  obtain ⟨z,l,q,⟨_,j,k,hz⟩,pz⟩ := g w pw (rs ++ m) p
  obtain ⟨i,hi⟩ := run hw j
  rw [List.append_assoc] at hz
  refine ⟨z,m ++ l,q,⟨rfl,i,k,?_⟩,pz⟩
  rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.1, hi]
  exact hz

theorem listCongr {α : Type} {A B : α → v → Prop} {xs : List α}
    (h : ∀ x ∈ xs, ∀ z, A x z ↔ B x z) : LIST_TYPE A xs = LIST_TYPE B xs := by
  induction xs with
  | nil => funext u; simp [LIST_TYPE]
  | cons x xs ih =>
    funext u
    rw [LIST_TYPE, LIST_TYPE, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    simp only [h x List.mem_cons_self]

theorem arithApp {φ : Type} (rs : store v) (f : ffi_state φ) (ar : ast.arith) (ty : prim_type) (xs : List v) :
    do_app (rs,f) (Arith ar ty) xs =
      (if EVERY (check_type ty) xs then
        match do_arith ar ty xs with
        | some (Sum.inr res) => some ((rs,f), Rval res)
        | some (Sum.inl exn) => some ((rs,f), Rerr (Rraise exn))
        | none => none
      else none) := by rfl

theorem testApp (rs : store v) (f : ffi_state Unit) (tst : ast.test) (ty : prim_type) (x y : v) :
    do_app (rs,f) (Test tst ty) [x,y] =
      (match do_test tst ty x y with
      | Eq_type_error => none
      | Eq_val b => some ((rs,f), Rval (Boolv b))) := by rfl

theorem indexArithApp (rs : store v) (f : ffi_state Unit) (ar : ast.arith) (xs : List v) :
    do_app (rs,f) (UnsafeIndexArith ar) xs =
      (match do_unsafe_index_arith rs ar xs with
      | some (Sum.inr res) => some ((rs,f), Rval res)
      | some (Sum.inl exn) => some ((rs,f), Rerr (Rraise exn))
      | none => none) := by rfl

theorem indexTestApp (rs : store v) (f : ffi_state Unit) (tst : ast.test) (xs : List v) :
    do_app (rs,f) (UnsafeIndexTest tst) xs =
      (match do_unsafe_index_test rs tst xs with
      | some res => some ((rs,f), Rval (Boolv res))
      | none => none) := by rfl

theorem boolNe : Boolv True ≠ Boolv False := by simp [Boolv]

theorem ifEval (h : Eval env a P)
    (g : ∀ x, P x → ∃ d, do_if x b c = some d ∧ Eval env d Q) :
    Eval env (If a b c) Q := by
  intro rs po
  obtain ⟨w,m,p,hw,pw⟩ := h rs po
  obtain ⟨d,hd,f⟩ := g w pw
  obtain ⟨z,l,q,⟨_,j,k,hz⟩,pz⟩ := f (rs ++ m) p
  obtain ⟨i,hi⟩ := run hw j
  rw [List.append_assoc] at hz
  refine ⟨z,m ++ l,q,⟨rfl,i,k,?_⟩,pz⟩
  rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.1, hi]
  simp only [HD, hd, hz]

theorem ifBool {p : Prop} (h : Eval env a (BOOL p))
    (g : p → Eval env b Q) (f : ¬p → Eval env c Q) : Eval env (If a b c) Q := by
  apply ifEval h
  rintro _ rfl
  by_cases hp : p
  · exact ⟨b,by simp [BOOL_v,do_if,hp],g hp⟩
  · exact ⟨c,by simp [BOOL_v,do_if,hp,Ne.symm boolNe],f hp⟩

theorem logEval {op : lop} (h : Eval env a P)
    (g : ∀ x, P x → (do_log op x b = some (Exp b) ∧ Eval env b Q) ∨
      (do_log op x b = some (Val x) ∧ Q x)) : Eval env (Log op a b) Q := by
  intro rs po
  obtain ⟨w,m,p,hw,pw⟩ := h rs po
  rcases g w pw with ⟨hd,f⟩|⟨hd,f⟩
  · obtain ⟨z,l,q,⟨_,j,k,hz⟩,pz⟩ := f (rs ++ m) p
    obtain ⟨i,hi⟩ := run hw j
    rw [List.append_assoc] at hz
    refine ⟨z,m ++ l,q,⟨rfl,i,k,?_⟩,pz⟩
    rw [evaluate_def.2.2.2.2.2.2.2.2.2.1, hi]
    simp only [HD, hd, hz]
  · obtain ⟨i,hi⟩ := run hw 0
    refine ⟨w,m,p,⟨rfl,i,0,?_⟩,f⟩
    rw [evaluate_def.2.2.2.2.2.2.2.2.2.1, hi]
    simp only [HD, hd]

theorem localInt (n : mlstring) (env : sem_env v) (i : Int) :
    Eval (write n (INT_v i) env) (Var (Short n)) (INT i) :=
  varIff.mpr ⟨_,by rw [lookupWrite, if_pos rfl],rfl⟩

theorem eqApp (rs : store v) (f : ffi_state Unit) (x y : v) :
    do_app (rs,f) Equality [x,y] =
      (match do_eq x y with
      | Eq_type_error => none
      | Eq_val b => some ((rs,f), Rval (Boolv b))) := by rfl

mutual
theorem eqVal (x y : v) (h : types_match x y) : do_eq x y = Eq_val (x = y) := by
  cases x <;> cases y <;> simp only [types_match] at h <;> try contradiction
  · simp [do_eq,h]
  · rename_i a xs b ys
    by_cases he : a = b
    · subst b
      have hh := h.2 rfl
      have hl : LENGTH xs = LENGTH ys := by
        clear h
        induction xs generalizing ys with
        | nil => cases ys <;> simp_all [types_match_list,LENGTH]
        | cons x xs ih =>
          cases ys <;> simp_all [types_match_list,LENGTH]
          exact ih _ hh.2
      simp [do_eq,hl,eqList xs ys hh]
    · simp [do_eq,he,h.1]
  · obtain ⟨h₁,h₂⟩ := h
    simp [do_eq,h₁,h₂]
termination_by sizeOf x
decreasing_by all_goals decreasing_tactic

theorem eqList (xs ys : List v) (h : types_match_list xs ys) :
    do_eq_list xs ys = Eq_val (xs = ys) := by
  cases xs <;> cases ys <;> simp only [types_match_list] at h <;> try contradiction
  · simp [do_eq_list]
  · rename_i x xs y ys
    simp only [do_eq_list,eqVal x y h.1,eqList xs ys h.2]
    by_cases he : x = y <;> simp [he]
termination_by sizeOf xs
decreasing_by all_goals decreasing_tactic
end

theorem convApp (rs : store v) (f : ffi_state Unit) (t u : prim_type) (x : v) :
    do_app (rs,f) (FromTo t u) [x] =
      (if check_type t x then
        match do_conversion x t u with
        | some (Sum.inr res) => some ((rs,f), Rval res)
        | some (Sum.inl exn) => some ((rs,f), Rerr (Rraise exn))
        | none => none
      else none) := by rfl

theorem word8Eq (w : word8) (x : v) : WORD w x ↔ x = Litv (Word8 w) := by
  simp [WORD,WORD_v,Aux.dimindex_8, w2w,n2w,w2n]

theorem word64Eq (w : word64) (x : v) : WORD w x ↔ x = Litv (Word64 w) := by
  simp [WORD,WORD_v,Aux.dimindex_64,w2w,n2w,w2n]

theorem floatRound (f : F64) : fp64_to_float (float_to_fp64 f) = f := by
  obtain ⟨s,e,m⟩ := f
  have hs := s.isLt
  have he := e.isLt
  have hm := m.isLt
  have d1 := Aux.dimindex_fin 1 (by decide)
  have d11 := Aux.dimindex_fin 11 (by decide)
  have d12 := Aux.dimindex_fin 12 (by decide)
  have d52 := Aux.dimindex_fin 52 (by decide)
  simp only [fp64_to_float,float_to_fp64,_root_.Aux.word_concat_fin,word_extract,word_bits,w2w,n2w,w2n,
    float.mk.injEq,← BitVec.toNat_inj,BitVec.toNat_ofNat,BITS]
  simp only [d1,d11,d12,d52,Aux.dimindex_64] at *
  omega

theorem bitsRound (w : word64) : float_to_fp64 (fp64_to_float w) = w := by
  have hw := w.isLt
  have d1 := Aux.dimindex_fin 1 (by decide)
  have d11 := Aux.dimindex_fin 11 (by decide)
  have d12 := Aux.dimindex_fin 12 (by decide)
  have d52 := Aux.dimindex_fin 52 (by decide)
  apply BitVec.eq_of_toNat_eq
  simp only [fp64_to_float,float_to_fp64,_root_.Aux.word_concat_fin,word_extract,word_bits,w2w,n2w,w2n,
    BitVec.toNat_ofNat,BITS]
  simp only [d1,d11,d12,d52,Aux.dimindex_64] at *
  omega

theorem numCast (n : Nat) : Num (↑n) = n := by
  have h := Classical.epsilon_spec (p := fun m : Nat => (n : Int) = ↑m) ⟨n,rfl⟩
  exact (Int.ofNat_inj.mp h).symm

theorem listRep {α : Type} {a : α → v → Prop} {xs : List α} {u : v}
    (h : LIST_TYPE a xs u) :
    ∃ ys, v_to_list u = some ys ∧ u = list_to_v ys ∧ LIST_REL a xs ys := by
  induction xs generalizing u with
  | nil =>
    rw [LIST_TYPE] at h
    subst u
    exact ⟨[],by simp [v_to_list,list_type_num],rfl,trivial⟩
  | cons x xs ih =>
    rw [LIST_TYPE] at h
    obtain ⟨y,z,rfl,hy,hz⟩ := h
    obtain ⟨ys,he,hh,hr⟩ := ih hz
    refine ⟨y::ys,by simp [v_to_list,list_type_num,he],?_,?_⟩
    · rw [hh]; rfl
    · rw [LIST_REL]; exact ⟨hy,hr⟩

theorem listChars (xs : string) :
    LIST_TYPE CHAR xs (list_to_v (MAP (fun c => Litv (ast.Char c)) xs)) := by
  induction xs with
  | nil => rw [LIST_TYPE]; rfl
  | cons c xs ih =>
    rw [LIST_TYPE]
    exact ⟨_,_,rfl,rfl,ih⟩

theorem strsRep (xs : List mlstring) (ys : List v) (h : LIST_REL STRING_TYPE xs ys) :
    vs_to_string ys = some (concat xs) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp only [LIST_REL] at h <;> first | contradiction | rfl
  | cons s xs ih =>
    cases ys with
    | nil => simp [LIST_REL] at h
    | cons y ys =>
      rw [LIST_REL] at h
      obtain ⟨rfl,g⟩ := h
      simp only [STRING_v,vs_to_string,ih ys g]
      rw [concat_cons]

theorem quad {d : exp} {T : v → Prop} (ha : Eval env a P) (hb : Eval env b Q)
    (hc : Eval env c R) (hd : Eval env d S) (reg : Regular o)
    (g : ∀ w x y z, P w → Q x → R y → S z → Gives o [w,x,y,z] T) :
    Eval env (App o [a,b,c,d]) T := by
  intro rs po
  obtain ⟨z,m,p,hz,pz⟩ := hd rs po
  obtain ⟨y,n,q,hy,py⟩ := hc (rs ++ m) p
  obtain ⟨x,l,r,hx,px⟩ := hb (rs ++ m ++ n) q
  obtain ⟨w,k,t,hw,pw⟩ := ha (rs ++ m ++ n ++ l) r
  have runAll := consRun hz (consRun hy (consRun hx (run hw)))
  simp only [List.append_assoc] at runAll
  exact appRun (vs := [w,x,y,z]) reg runAll (g w x y z pw px py pz)

theorem listLen {α : Type} {a : α → v → Prop} {xs : List α} {ys : List v}
    (h : LIST_REL a xs ys) : xs.length = ys.length := by
  induction xs generalizing ys <;> cases ys <;> simp_all [LIST_REL]
  apply_assumption; exact h.2

theorem listEl {α : Type} [Nonempty α] {a : α → v → Prop} {xs : List α} {ys : List v}
    (h : LIST_REL a xs ys) {n : Nat} (hn : n < xs.length) : a (EL n xs) (EL n ys) := by
  induction xs generalizing ys n with
  | nil => simp at hn
  | cons x xs ih =>
    cases ys with
    | nil => simp [LIST_REL] at h
    | cons y ys =>
      rw [LIST_REL] at h
      cases n with
      | zero => simpa [Aux.EL_zero] using h.1
      | succ n => simpa [Aux.EL_succ] using ih h.2 (show n < xs.length by simpa using hn)

theorem listNil {α : Type} (a : α → v → Prop)
    (h : lookup_cons (Short (mlit "[]")) env = some (0,TypeStamp (mlit "[]") 1 0)) :
    Eval env (Con (some (Short (mlit "[]"))) []) (LIST_TYPE a []) := by
  unfold lookup_cons at h
  apply constEval _ (by rw [LIST_TYPE])
  intro st
  rw [evaluate_def.2.2.2.2.2.1]
  simp [do_con_check,h,REVERSE,evaluate_def.1,build_conv,LENGTH]

theorem listCons {α : Type} {A : α → v → Prop} {z : α} {zs : List α}
    (h : lookup_cons (Short (mlit "::")) env = some (2,TypeStamp (mlit "::") 1 1))
    (g : Eval env a (A z)) (f : Eval env b (LIST_TYPE A zs)) :
    Eval env (Con (some (Short (mlit "::"))) [a,b]) (LIST_TYPE A (z::zs)) := by
  intro rs po
  obtain ⟨y,m,p,hy,py⟩ := f rs po
  obtain ⟨x,n,q,hx,px⟩ := g (rs ++ m) p
  obtain ⟨k,hk⟩ := consRun hy (run hx) 0
  rw [List.append_assoc] at hk
  unfold lookup_cons at h
  refine ⟨Conv (some (TypeStamp (mlit "::") 1 1)) [x,y],m ++ n,q,⟨rfl,k,0,?_⟩,by rw [LIST_TYPE]; exact ⟨x,y,rfl,px,py⟩⟩
  rw [evaluate_def.2.2.2.2.2.1]
  simp [do_con_check,h,REVERSE,hk,build_conv,LENGTH]

variable {α β : Type}

def align (m : Nat) (w : BitVec n) : BitVec m := BitVec.ofNat m w.toNat <<< (m-n)

theorem alignNat {n m : Nat} (h : n ≤ m) (w : BitVec n) :
    (align m w).toNat = w.toNat * 2^(m-n) := by
  have hw := w.isLt
  have hm : w.toNat < 2^m := Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) h)
  have hb : w.toNat * 2^(m-n) < 2^m := by
    have hh := Nat.mul_lt_mul_of_pos_right hw (Nat.two_pow_pos (m-n))
    rwa [← Nat.pow_add,Nat.add_sub_of_le h] at hh
  rw [align,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hm,
    Nat.shiftLeft_eq,Nat.mod_eq_of_lt hb]

theorem alignInj {n m : Nat} (h : n ≤ m) (w z : BitVec n) :
    align m w = align m z ↔ w = z := by
  rw [← BitVec.toNat_inj,alignNat h,alignNat h]
  exact ⟨fun g => BitVec.eq_of_toNat_eq (Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) g),
    fun g => by rw [g]⟩

theorem alignBit {n m : Nat} (h : n ≤ m) (w : BitVec n) (i : Nat) :
    (align m w).getLsbD i = (decide (m - n ≤ i) && w.getLsbD (i - (m-n))) := by
  have hg : ∀ j ≥ n, w.getLsbD j = false := by
    intro j hj
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w.isLt
      (Nat.pow_le_pow_right (by decide) hj))
  rw [align,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ofNat,BitVec.testBit_toNat]
  by_cases hi : i < m
  · by_cases hh : i < m-n
    · simp [hh,show ¬ m ≤ i+n by omega]
    · simp [hi,hh,show m ≤ i+n by omega,show i - (m-n) < m by omega]
  · simp [hi,hg _ (by omega : i - (m-n) ≥ n)]

theorem unalign {m n : Nat} (h : n ≤ m) (w : BitVec n) :
    (align m w >>> (m-n)).toNat = w.toNat := by
  rw [BitVec.toNat_ushiftRight,alignNat h,Nat.shiftRight_eq_div_pow,
    Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

theorem wordBound {w : word α} (h : Eval env a (WORD w)) : dimindex α ≤ 64 := by
  obtain ⟨_,_,_,_,hw⟩ := h [] (fun _ _ => False)
  exact hw.1

theorem asrMin {k : Nat} (w : BitVec k) (n : Nat) :
    w.sshiftRight (min n k) = w.sshiftRight n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_sshiftRight]
  rcases Nat.le_total n k with h|h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h,if_neg (by omega : ¬ k + i < k),if_neg (by omega : ¬ n + i < k)]

theorem lslMin {k : Nat} (w : BitVec k) (n : Nat) :
    w <<< min n k = w <<< n := by
  rcases Nat.le_total n k with h|h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h,BitVec.shiftLeft_eq_zero (Nat.le_refl k),BitVec.shiftLeft_eq_zero h]

theorem lsrMin {k : Nat} (w : BitVec k) (n : Nat) :
    w >>> min n k = w >>> n := by
  rcases Nat.le_total n k with h|h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h,BitVec.ushiftRight_eq_zero (Nat.le_refl k),BitVec.ushiftRight_eq_zero h]

theorem packNat {α β : Type} (w : word α) (h : dimindex α ≤ dimindex β) :
    w2n (word_lsl (w2w w : word β) (dimindex β - dimindex α)) =
      w2n w * 2^(dimindex β - dimindex α) :=
  alignNat h w

theorem packInj {α β : Type} (w z : word α) (h : dimindex α ≤ dimindex β) :
    word_lsl (w2w w : word β) (dimindex β - dimindex α) =
    word_lsl (w2w z : word β) (dimindex β - dimindex α) ↔ w = z :=
  alignInj h w z

theorem unpackNat {α β : Type} (w : word α) (h : dimindex α ≤ dimindex β) :
    w2n (word_lsr (word_lsl (w2w w : word β) (dimindex β - dimindex α))
    (dimindex β - dimindex α)) = w2n w :=
  unalign h w

theorem read64 {w : word α} (h : Eval env a (WORD w)) (he : ¬dimindex α ≤ 8) :
    Eval env (App (FromTo (WordT W64) IntT) [a]) (NUM (w2n w * 2^(64 - dimindex α))) := by
  have hw := wordBound h
  apply unary h (by simp [Regular])
  rintro _ ⟨_,rfl⟩
  refine ⟨_,rfl,?_⟩
  intro r f
  have ht := packNat w (show dimindex α ≤ dimindex (Fin 64) by rwa [Aux.dimindex_64])
  rw [Aux.dimindex_64] at ht
  rw [convApp]
  simp [WORD_v,he,hw,check_type,do_conversion,the_Litv_Word64,NUM_v,← ht,word_lsl]

theorem alignAdd {m n : Nat} (h : n ≤ m) (x y : BitVec n) :
    align m x + align m y = align m (x+y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,alignNat h,alignNat h,alignNat h,BitVec.toNat_add,← Nat.add_mul]
  have hp : 2^m = 2^n * 2^(m-n) := by rw [← Nat.pow_add,Nat.add_sub_of_le h]
  rw [hp,Nat.mul_mod_mul_right]

theorem alignSub {m n : Nat} (h : n ≤ m) (x y : BitVec n) :
    align m x - align m y = align m (x-y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub,alignNat h,alignNat h,alignNat h,BitVec.toNat_sub]
  have hp : 2^m = 2^n * 2^(m-n) := by rw [← Nat.pow_add,Nat.add_sub_of_le h]
  rw [hp,← Nat.sub_mul,← Nat.add_mul,Nat.mul_mod_mul_right]

theorem alignAnd {m n : Nat} (h : n ≤ m) (x y : BitVec n) :
    align m x &&& align m y = align m (x &&& y) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases he : m-n ≤ i <;> simp [alignBit h,he]

theorem alignOr {m n : Nat} (h : n ≤ m) (x y : BitVec n) :
    align m x ||| align m y = align m (x ||| y) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases he : m-n ≤ i <;> simp [alignBit h,he]

theorem alignXor {m n : Nat} (h : n ≤ m) (x y : BitVec n) :
    align m x ^^^ align m y = align m (x ^^^ y) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases he : m-n ≤ i <;> simp [alignBit h,he]

theorem alignLsl {m k : Nat} (h : k ≤ m) (x : BitVec k) (n : Nat) :
    align m x <<< n = align m (x <<< n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [alignBit h,BitVec.getLsbD_shiftLeft]
  by_cases g : m-k+n ≤ i
  · rw [show i-n-(m-k) = i-(m-k)-n by omega]
    simp [hi,show ¬ i < n by omega, show m-k ≤ i-n by omega, show m-k ≤ i by omega,
      show i-(m-k) < k by omega, show ¬ i-(m-k) < n by omega]
  · by_cases hn : i < n
    · simp [hn,show i-(m-k) < n by omega]
    · by_cases he : i < m-k
      · simp [show ¬ m-k ≤ i by omega,show ¬ m-k ≤ i-n by omega]
      · simp [show i-(m-k) < n by omega,show ¬ m-k ≤ i-n by omega]

theorem alignLsr {m k : Nat} (h : k ≤ m) (x : BitVec k) (n : Nat) :
    (align m x >>> n >>> (m-k)) <<< (m-k) = align m (x >>> n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,alignBit h]
  by_cases g : i < m-k
  · simp [g,show ¬ m ≤ i+k by omega]
  · have he : n + (m-k + (i-(m-k))) - (m-k) = n + (i-(m-k)) := by omega
    rw [he]
    simp [hi,g,show m ≤ i+k by omega]
    <;> omega

theorem alignAsr {m k : Nat} (h : k ≤ m) (hk : 1 ≤ k) (x : BitVec k) (n : Nat) :
    ((align m x).sshiftRight n >>> (m-k)) <<< (m-k) = align m (x.sshiftRight n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,alignBit h,
    BitVec.getLsbD_sshiftRight,BitVec.msb_eq_getLsbD_last]
  by_cases g : i < m-k
  · simp [g,show ¬ m ≤ i+k by omega]
  · have he : n + (m-k + (i-(m-k))) - (m-k) = n + (i-(m-k)) := by omega
    rw [he,show m-1-(m-k) = k-1 by omega]
    simp only [decide_eq_true (show m-k ≤ i by omega),decide_eq_true hi,decide_eq_false g,
      decide_eq_false (show ¬ m ≤ m-k+(i-(m-k)) by omega),
      decide_eq_false (show ¬ k ≤ i-(m-k) by omega),
      decide_eq_true (show m-k ≤ m-1 by omega),
      decide_eq_true (show m-k ≤ n+(m-k+(i-(m-k))) by omega)]
    simp only [show (n + (m-k + (i-(m-k))) < m) = (n+(i-(m-k)) < k) by apply propext; omega]
    simp

def packed (β : Type) (w : word α) : word β :=
  word_lsl (w2w w) (dimindex β - dimindex α)

theorem packedLsl (h : dimindex α ≤ dimindex β) (x : word α) (n : Nat) :
    word_lsl (packed β x) n = packed β (word_lsl x n) := alignLsl h x n

theorem packedLsr (h : dimindex α ≤ dimindex β) (x : word α) (n : Nat) :
    word_lsl (word_lsr (packed β x) (n+(dimindex β-dimindex α))) (dimindex β-dimindex α) =
      packed β (word_lsr x n) := by
  have he (m k : Nat) (z : word β) : word_lsr z (m+k) = word_lsr (word_lsr z m) k := by
    apply BitVec.eq_of_getLsbD_eq
    intros
    simp [word_lsr, Nat.add_assoc]
  rw [he]
  exact alignLsr h x n

theorem packedAsr (h : dimindex α ≤ dimindex β) (x : word α) (n : Nat) :
    word_lsl (word_asr (packed β x) (n+(dimindex β-dimindex α))) (dimindex β-dimindex α) =
      packed β (word_asr x n) := by
  unfold word_asr
  rw [BitVec.sshiftRight_add]
  refine Eq.trans ?_ (alignAsr h (Aux.dimindex_pos α) x n)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [word_lsl,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_sshiftRight,
    BitVec.getLsbD_ushiftRight]
  by_cases he : i < dimindex β - dimindex α
  · simp [he]
  · simp [packed,align,w2w,w2n,n2w,word_lsl,he,hi,show ¬ dimindex β ≤ i - (dimindex β-dimindex α) by omega,
      show dimindex β-dimindex α + (i-(dimindex β-dimindex α)) = i by omega]

theorem packedRor (h : dimindex α = dimindex β) (x : word α) (n : Nat) :
    word_ror (packed β x) n = packed β (word_ror x n) := by
  have aux {k m : Nat} (g : k = m) (y : BitVec k) :
      (align m y).rotateRight n = align m (y.rotateRight n) := by
    subst m
    simp only [align,Nat.sub_self,BitVec.shiftLeft_zero,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  exact aux h x

theorem packI (h : dimindex α ≤ dimindex β) (i : Int) :
    word_lsl (i2w i : word β) (dimindex β-dimindex α) = packed β (i2w i : word α) := by
  have aux {k m : Nat} (g : k ≤ m) (u : Nat) :
      BitVec.ofNat m u <<< (m-k) = align m (BitVec.ofNat k u) := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [alignBit g,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ofNat,BitVec.getLsbD_ofNat]
    by_cases hh : j < m-k
    · simp [hh,show ¬ m ≤ j+k by omega]
    · simp [hj,hh,show m ≤ j+k by omega,show j-(m-k)<k by omega,show j-(m-k)<m by omega]
  unfold i2w
  split
  · have hz := alignSub h (0 : word α) (n2w (Num (-i)))
    have zero : align (dimindex β) (0 : word α) = 0 := by simp [align]
    rw [zero] at hz
    have sub (k : Nat) (x : BitVec k) : (0 : BitVec k) - x = -x := BitVec.zero_sub x
    rw [sub _ _,sub _ _] at hz
    exact (BitVec.shiftLeft_neg.trans (congrArg Neg.neg (aux h (Num (-i))))).trans hz
  · exact aux h _

theorem pack8 (w : word α) (h : dimindex α ≤ 8) :
    WORD w = WORD (packed (Fin 8) w) := by
  funext u
  apply propext
  rw [word8Eq]
  simp [packed,Aux.dimindex_8,WORD,WORD_v,h,show dimindex α ≤ 64 by omega,word_lsl]

theorem sh8 {w : word8} (sh : shift) (n : Nat) (h : Eval env a (WORD w)) :
    Eval env (ShiftExp W8 sh n a) (WORD (shift8_lookup sh w n)) := by
  simp only [ShiftExp,if_true]
  have g : Eval env (Lit (Word8 (shift_count8 sh n))) (WORD (shift_count8 sh n)) :=
    litEval ((word8Eq _ _).mpr rfl)
  apply binary h g (by simp [Regular])
  simp only [word8Eq]
  rintro _ _ rfl rfl
  refine ⟨_,(word8Eq _ _).mpr rfl,?_⟩
  intro r f
  rw [arithApp]
  have hc : do_arith (Shift sh) (WordT W8) [Litv (Word8 w), Litv (Word8 (shift_count8 sh n))] =
      some (Sum.inr (Litv (Word8 (shift8_lookup sh w n)))) := by
    have hd := Aux.dimindex_8
    have hc : w2n (shift_count8 sh n) =
        (if sh = Ror then n % dimindex (Fin 8) else min n (dimindex (Fin 8))) := by
      simp only [shift_count8,w2n,n2w,BitVec.toNat_ofNat,hd]
      apply Nat.mod_eq_of_lt
      split <;> omega
    simp only [do_arith,MAP,List.map_cons,List.map_nil,the_Litv_Word8,hc]
    cases sh <;> simp [shift8_lookup,word_lsl,word_lsr,word_asr,word_ror,
      lslMin,lsrMin,asrMin,BitVec.rotateRight_mod_eq_rotateRight]
  simp [check_type,EVERY,hc]

theorem readWord8 {w : word8} (h : Eval env a (WORD w)) :
    Eval env (App (FromTo (WordT W8) IntT) [a]) (NUM (w2n w)) := by
  apply unary h (by simp [Regular])
  simp only [word8Eq]
  rintro _ rfl
  refine ⟨_,rfl,?_⟩
  intro r f
  simp [convApp,check_type,do_conversion,the_Litv_Word8,NUM_v]

theorem makeWord8 {i : Int} (h : Eval env a (INT i)) :
    Eval env (App (FromTo IntT (WordT W8)) [a]) (WORD (i2w i : word8)) := by
  apply unary h (by simp [Regular])
  rintro _ rfl
  refine ⟨_,(word8Eq _ _).mpr rfl,?_⟩
  intro r f
  simp [convApp,check_type,do_conversion,the_Litv_IntLit,INT_v]

theorem pack64 (w : word α) (h : ¬dimindex α ≤ 8 ∧ dimindex α ≤ 64) :
    WORD w = WORD (packed (Fin 64) w) := by
  funext u
  apply propext
  rw [word64Eq]
  simp [packed,Aux.dimindex_64,WORD,WORD_v,h.1,h.2,word_lsl]

theorem sh64 {w : word64} (sh : shift) (n : Nat) (h : Eval env a (WORD w)) :
    Eval env (ShiftExp W64 sh n a) (WORD (shift64_lookup sh w n)) := by
  simp only [ShiftExp,reduceCtorEq,if_false]
  have g : Eval env (Lit (Word64 (shift_count64 sh n))) (WORD (shift_count64 sh n)) :=
    litEval ((word64Eq _ _).mpr rfl)
  apply binary h g (by simp [Regular])
  simp only [word64Eq]
  rintro _ _ rfl rfl
  refine ⟨_,(word64Eq _ _).mpr rfl,?_⟩
  intro r f
  rw [arithApp]
  have hc : do_arith (Shift sh) (WordT W64) [Litv (Word64 w), Litv (Word64 (shift_count64 sh n))] =
      some (Sum.inr (Litv (Word64 (shift64_lookup sh w n)))) := by
    have hd := Aux.dimindex_64
    have hc : w2n (shift_count64 sh n) =
        (if sh = Ror then n % dimindex (Fin 64) else min n (dimindex (Fin 64))) := by
      simp only [shift_count64,w2n,n2w,BitVec.toNat_ofNat,hd]
      apply Nat.mod_eq_of_lt
      split <;> omega
    simp only [do_arith,MAP,List.map_cons,List.map_nil,the_Litv_Word64,hc]
    cases sh <;> simp [shift64_lookup,word_lsl,word_lsr,word_asr,word_ror,
      lslMin,lsrMin,asrMin,BitVec.rotateRight_mod_eq_rotateRight]
  simp [check_type,EVERY,hc]

theorem readWord64 {w : word64} (h : Eval env a (WORD w)) :
    Eval env (App (FromTo (WordT W64) IntT) [a]) (NUM (w2n w)) := by
  apply unary h (by simp [Regular])
  simp only [word64Eq]
  rintro _ rfl
  refine ⟨_,rfl,?_⟩
  intro r f
  simp [convApp,check_type,do_conversion,the_Litv_Word64,NUM_v]

theorem makeWord64 {i : Int} (h : Eval env a (INT i)) :
    Eval env (App (FromTo IntT (WordT W64)) [a]) (WORD (i2w i : word64)) := by
  apply unary h (by simp [Regular])
  rintro _ rfl
  refine ⟨_,(word64Eq _ _).mpr rfl,?_⟩
  intro r f
  simp [convApp,check_type,do_conversion,the_Litv_IntLit,INT_v]

theorem litEquality {A : α → v → Prop} (f : α → ast.lit)
    (hf : ∀ a x, A a x ↔ x = Litv (f a))
    (hi : ∀ x y, f x = f y → x = y)
    (ht : ∀ x y, lit_same_type (f x) (f y)) : EqualityType A := by
  simp only [EqualityType,hf]
  refine ⟨?_,?_,?_⟩
  · rintro _ _ rfl; simp [no_closures]
  · rintro x _ y _ ⟨rfl,rfl⟩; simp; exact ⟨hi _ _,congrArg f⟩
  · rintro x _ y _ ⟨rfl,rfl⟩; rw [types_match]; exact ht _ _

theorem wordEquality (α : Type) : EqualityType (@WORD α) := by
  by_cases h : dimindex α ≤ 8
  · apply litEquality (fun w => Word8 (packed (Fin 8) w))
    · intro a x; rw [pack8 a h,word8Eq]
    · intro x y he
      exact (alignInj (show dimindex α ≤ dimindex (Fin 8) by rwa [Aux.dimindex_8]) x y).mp
        (ast.lit.Word8.inj he)
    · intros; trivial
  by_cases hw : dimindex α ≤ 64
  · apply litEquality (fun w => Word64 (packed (Fin 64) w))
    · intro a x; rw [pack64 a ⟨h,hw⟩,word64Eq]
    · intro x y he
      exact (alignInj (show dimindex α ≤ dimindex (Fin 64) by rwa [Aux.dimindex_64]) x y).mp
        (ast.lit.Word64.inj he)
    · intros; trivial
  · simp [EqualityType,WORD,hw]

theorem ashInd {P : List (α × β) → Prop} (xs : List (α × β)) (nil : P [])
    (cons : ∀ x xs, P (xs.filter fun y => decide (x.1 ≠ y.1)) → P (x::xs)) : P xs := by
  match xs with
  | [] => exact nil
  | x :: xs => exact cons x xs (ashInd _ nil cons)
termination_by xs.length
decreasing_by simp; exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem nthInj {xs : List α} (h : xs.Nodup) {i j : Nat} (hi : i < xs.length) (hj : j < xs.length)
    (he : xs[i] = xs[j]) : i = j := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp h
    cases i <;> cases j
    · rfl
    · simp only [List.getElem_cons_zero,List.getElem_cons_succ] at he
      exact False.elim (hn (he.symm ▸ List.getElem_mem ..))
    · simp only [List.getElem_cons_zero,List.getElem_cons_succ] at he
      exact False.elim (hn (he ▸ List.getElem_mem ..))
    · exact congrArg Nat.succ (ih hd (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) he)

theorem copySlice {xs : List α} {i n : Nat} (h : i+n ≤ xs.length) :
    copy_array (xs,↑i) ↑n none = some ((xs.drop i).take n) := by
  simp [copy_array, I, ABS, ← Int.natCast_add, show ¬ (↑i : Int) < 0 by omega,
    show ¬ (↑n : Int) < 0 by omega,show ¬ (↑(i+n) : Int) < 0 by omega,numCast,
    LENGTH,Nat.not_lt.mpr h,TAKE,DROP]

theorem segEq {xs : List α} {i n : Nat} (h : i+n ≤ xs.length) :
    SEG n i xs = (xs.drop i).take n := by
  induction xs generalizing i n with
  | nil => have : n = 0 := by simp at h; omega
           simp [this,SEG]
  | cons x xs ih =>
    cases n with
    | zero => simp [SEG]
    | succ n =>
      cases i with
      | zero => rw [SEG,ih (i := 0) (n := n) (by simpa using h)]; simp
      | succ i => rw [SEG,ih (i := i) (n := n+1) (by simp at h; omega)]; simp

theorem sliceRel {A : α → v → Prop} {xs : List α} {ys : List v}
    (h : LIST_REL A xs ys) (i n : Nat) :
    LIST_REL A ((xs.drop i).take n) ((ys.drop i).take n) := by
  have he := listLen h
  obtain ⟨_,hf⟩ := (Aux.LIST_REL_iff _ _ _).mp h
  apply (Aux.LIST_REL_iff _ _ _).mpr
  refine ⟨by simp [he],?_⟩
  intro j hj
  simp only [List.getElem_take,List.getElem_drop]
  apply hf

theorem relRev {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : LIST_REL R xs ys) : LIST_REL R xs.reverse ys.reverse := by
  obtain ⟨he,hf⟩ := (Aux.LIST_REL_iff _ _ _).mp h
  apply (Aux.LIST_REL_iff _ _ _).mpr
  refine ⟨by simp [he],?_⟩
  intro j hj
  simp only [List.getElem_reverse,← he]
  apply hf

theorem argsEval (ps : List ((v → Prop) × exp)) (rs : store v) (po : Nat → Nat → Prop)
    (h : ∀ p ∈ ps, Eval env p.2 p.1) :
    ∃ m vs q, Runs (build_state rs po) env (ps.map Prod.snd) (build_state (rs ++ m) q) vs ∧
      LIST_REL (fun p w => p.1 w) ps vs := by
  induction ps generalizing rs po with
  | nil =>
    refine ⟨[],[],po,?_,trivial⟩
    rw [List.append_nil]
    exact fun j => ⟨j,evaluate_def.1 _ _⟩
  | cons p ps ih =>
    obtain ⟨w,m,q,hw,hp⟩ := h p List.mem_cons_self rs po
    obtain ⟨l,vs,r,hv,hr⟩ := ih (rs ++ m) q (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.append_assoc] at hv
    exact ⟨_,_,_,consRun hw hv,by rw [LIST_REL]; exact ⟨hp,hr⟩⟩

theorem anyMatch (c : «namespace» modN conN (Nat × stamp)) (xs : List v) :
    pmatch_list c [] (REPLICATE xs.length Pany) xs [] = Match [] := by
  induction xs <;> simp_all [REPLICATE,pmatch_list,pmatch]

theorem packBit {k n m : Nat} (x : BitVec n) (h : k ≤ m) (i : Nat) :
    (align m (BitVec.ofNat k x.toNat)).getLsbD i =
    (decide (m-k ≤ i) && decide (i < m) && x.getLsbD (i-(m-k))) := by
  rw [alignBit h,BitVec.getLsbD_ofNat,BitVec.testBit_toNat]
  by_cases hh : m-k ≤ i
  · simp only [show i-(m-k)<k ↔ i<m by omega,decide_eq_true hh,Bool.true_and]
  · simp [hh]

theorem packUp {m n k : Nat} (x : BitVec n) (hk : k ≤ m) (hn : n ≤ k) :
    align m x >>> (k-n) = align m (BitVec.ofNat k x.toNat) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ushiftRight,alignBit (Nat.le_trans hn hk),packBit x hk,
    show k-n+i-(m-n) = i-(m-k) by omega]
  by_cases g : m-k ≤ i
  · simp [hi,g,show m ≤ k-n+i+n by omega]
  · simp [hi,g,show ¬m ≤ k-n+i+n by omega]

theorem packDown {m n k : Nat} (x : BitVec n) (hk : n ≤ m) (hn : k ≤ n) :
    align m x <<< (n-k) = align m (BitVec.ofNat k x.toNat) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_shiftLeft,alignBit hk,packBit x (Nat.le_trans hn hk),
    show i-(n-k)-(m-n) = i-(m-k) by omega]
  by_cases g : m-k ≤ i
  · simp [hi,show ¬i<n-k by omega,show m ≤ i+k by omega,show m ≤ i-(n-k)+n by omega]
  · by_cases he : i<n-k
    · simp [he,show ¬m ≤ i+k by omega]
    · simp [hi,show ¬m ≤ i+k by omega,show ¬m ≤ i-(n-k)+n by omega]

theorem castUp {n k m d : Nat} (x : BitVec n) (hn : n ≤ d) (hd : d ≤ m) (hk : k ≤ m) :
    ((BitVec.ofNat m (align d x).toNat >>> (d-n)) <<< (m-k)) =
    align m (BitVec.ofNat k x.toNat) := by
  have hw : (BitVec.ofNat m (align d x).toNat >>> (d-n)).toNat = x.toNat := by
    rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
      (Nat.lt_of_lt_of_le (align d x).isLt (Nat.pow_le_pow_right (by decide) hd))]
    exact (BitVec.toNat_ushiftRight _ _).symm.trans (unalign hn x)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [packBit x hk,BitVec.getLsbD_shiftLeft,← BitVec.testBit_toNat,hw,BitVec.testBit_toNat]
  by_cases g : i < m-k <;> simp [hi,g] <;> grind

theorem castDown {n k m d : Nat} (x : BitVec n) (hn : n ≤ d) (hk : k ≤ m) :
    BitVec.ofNat m (align d x >>> (d-n)).toNat <<< (m-k) =
    align m (BitVec.ofNat k x.toNat) := by
  rw [unalign hn]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [packBit x hk,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ofNat,BitVec.testBit_toNat]
  by_cases g : i < m-k <;> simp [hi,g,show i - (m-k)<m by omega] <;> grind

theorem wordWiden {α β γ : Type} (x : word α) (h : dimindex β ≤ dimindex γ) (hn : dimindex α ≤ dimindex β) :
    word_lsr (packed γ x) (dimindex β-dimindex α) = packed γ (w2w x : word β) :=
  packUp x h hn

theorem wordNarrow {α β γ : Type} (x : word α) (h : dimindex α ≤ dimindex γ) (hn : dimindex β ≤ dimindex α) :
    word_lsl (packed γ x) (dimindex α-dimindex β) = packed γ (w2w x : word β) :=
  packDown x h hn

theorem castNat (α : Type) (n : Nat) : (i2w (↑n) : word α) = n2w n := by
  simp [i2w,show ¬ (n : Int) < 0 by omega,numCast]

theorem allocRun {es : List exp} {vs : List v} {rs more : store v} {po po' : Nat → Nat → Prop}
    {o : op} {z : v} {extra : store v}
    (reg : Regular o)
    (h : Runs (build_state rs po) env es.reverse (build_state (rs ++ more) po') vs.reverse)
    (hd : do_app (rs ++ more,empty_state.ffi) o vs =
      some (((rs ++ more) ++ extra,empty_state.ffi),Rval z)) :
    eval_rel (build_state rs po) env (App o es) (build_state ((rs ++ more) ++ extra) po') z := by
  obtain ⟨k,hk⟩ := h 0
  refine ⟨rfl,k,0,?_⟩
  rw [evaluate_def.2.2.2.2.2.2.2.2.1]
  simp only [REVERSE,hk, if_neg reg.1, if_neg reg.2.1, if_neg reg.2.2.1,
    if_neg reg.2.2.2, List.reverse_reverse]
  simp only [build_state,hd,list_result]
  <;> rfl

theorem bigAlloc {n : Int} (h : Eval env a (INT n)) (hn : ¬ n < 0) :
    Eval env (App Aalloc [a,a]) (fun _ => True) := by
  intro rs po
  obtain ⟨_,m,p,he,rfl⟩ := h rs po
  obtain ⟨_,l,q,hf,rfl⟩ := h (rs ++ m) p
  rw [List.append_assoc] at hf
  let extra := [Varray (REPLICATE (Num (ABS n)) (INT_v n))]
  refine ⟨Loc True (LENGTH (rs ++ (m ++ l))), (m ++ l) ++ extra,q,?_,trivial⟩
  rw [← List.append_assoc]
  apply allocRun (vs := [INT_v n,INT_v n]) (by simp [Regular]) (consRun he (run hf))
  let t := rs ++ (m ++ l)
  change (if n < 0 then some ((t,empty_state.ffi),Rerr (Rraise sub_exn_v))
    else some ((t ++ extra,empty_state.ffi),Rval (Loc True (LENGTH t)))) = _
  rw [if_neg hn]

theorem bytesRun (env : sem_env v) (rs : store v) (po : Nat → Nat → Prop) :
    eval_rel (build_state rs po) env (App Aw8alloc [Lit (IntLit 0),Lit (Word8 0)])
      (build_state (rs ++ [W8array []]) po) (Loc True (LENGTH rs)) := by
  have he : Runs (build_state rs po) env [Lit (Word8 0),Lit (IntLit 0)]
      (build_state (rs ++ []) po) [Litv (Word8 0),Litv (IntLit 0)] := by
    rw [List.append_nil]
    intro j
    exact ⟨j,by rw [evaluate_cons,evaluate_def.2.2.1]; simp [evaluate_def.2.2.1]⟩
  have hd (r : store v) (f : ffi_state Unit) :
      do_app (r,f) Aw8alloc [Litv (IntLit 0),Litv (Word8 0)] =
      some ((r ++ [W8array []],f),Rval (Loc True (LENGTH r))) := by
    change (if (0 : Int) < 0 then some ((r,f),Rerr (Rraise sub_exn_v)) else
      some ((r ++ [W8array (REPLICATE (Num (ABS 0)) (0 : word8))],f),Rval (Loc True (LENGTH r)))) = _
    have hn : Num 0 = 0 := numCast 0
    simp [ABS,hn,REPLICATE]
  have g := allocRun (env := env) (es := [Lit (IntLit 0),Lit (Word8 0)])
    (vs := [Litv (IntLit 0),Litv (Word8 0)]) (extra := [W8array []])
    (o := Aw8alloc) (by simp [Regular]) he (hd _ _)
  simpa using g

set_option maxHeartbeats 2000000 in
theorem ffiEmpty (s : mlstring) (rs m : store v) (f : ffi_state Unit) :
    do_app (rs ++ W8array [] :: m,f) (FFI (mlit "")) [STRING_v s,Loc True rs.length] =
    some ((rs ++ W8array [] :: m,f),Rval (Conv none [])) := by
  let t := rs ++ W8array [] :: m
  have ht : rs.length < t.length := by simp [t]
  have hel : EL rs.length t = W8array [] := by
    unfold t
    induction rs <;> simp_all [Aux.EL_zero,Aux.EL_succ]
  have hup : LUPDATE (W8array []) rs.length t = t := by
    unfold t
    clear ht hel
    induction rs <;> simp_all [LUPDATE]
  unfold STRING_v
  rw [do_app.eq_def]
  dsimp only
  have he : mlit "" = implode [] := rfl
  change EL _ (rs ++ W8array [] :: m) = _ at hel
  unfold t at ht hup
  simp [store_lookup,LENGTH,hel,call_FFI,he,store_assign,store_v_same_type,hup]

set_option maxHeartbeats 3000000 in
theorem appRefs {φ : Type} (rs rs' : store v) (f f' : ffi_state φ) (o : op)
    (xs : List v) (es : List exp) (r : result v v)
    (hn : no_change_refs (App o es))
    (h : do_app (rs,f) o xs = some ((rs',f'),r)) : rs' = rs := by
  rw [no_change_refs.eq_def] at hn
  rw [do_app.eq_def] at h
  dsimp only at h
  delta do_app.match_37 at h
  dsimp only at h
  cases o <;> unfold do_app._sparseCasesOn_37 at h <;> dsimp only at h
  all_goals try exact False.elim hn.1
  all_goals sc_elim
  all_goals cases h <;> rfl

theorem pureOps {o : op} {xs : List exp} (hn : no_change_refs (App o xs)) :
    o ≠ Opapp ∧ o ≠ ThunkOp ForceThunk ∧ o ≠ ast.Eval ∧ EVERY no_change_refs (REVERSE xs) := by
  have hg : ∀ x ∈ xs, no_change_refs x := by
    rw [no_change_refs.eq_def] at hn
    exact hn.2
  refine ⟨?_,?_,?_,by simpa [Aux.EVERY_iff,REVERSE]⟩
  all_goals intro he; subst o; simp [no_change_refs] at hn

def steady {φ : Type} (s : state φ) (env : sem_env v) (es : List exp) :=
  ∀ t vs, evaluate s env es = (t,Rval vs) ∧ EVERY no_change_refs es → t.refs = s.refs

def steadyMatch {φ : Type} (s : state φ) (env : sem_env v) (x : v) (ps : List (pat × exp)) (err : v) :=
  ∀ t vs, evaluate_match s env x ps err = (t,Rval vs) ∧ EVERY no_change_refs (MAP Prod.snd ps) →
    t.refs = s.refs

theorem stampsAgree {x y z : stamp} (h : same_type x y) (g : same_type x z) :
    same_type y z := by
  cases x <;> cases y <;> cases z <;> simp_all [same_type]

theorem matEval {ps : List (pat × exp)} (h : Eval env a P)
    (g : ∀ w, P w → ∀ s : state Unit,
      can_pmatch_all env.c s.refs (MAP Prod.fst ps) w ∧
      ∃ e d, Eval e d Q ∧ ∀ j, evaluate_match {s with clock := j} env w ps bind_exn_v =
        evaluate {s with clock := j} e [d]) :
    Eval env (Mat a ps) Q := by
  intro rs po
  obtain ⟨w,m,p,hw,pw⟩ := h rs po
  obtain ⟨hc,e,d,hd,hm⟩ := g w pw (build_state (rs ++ m) p)
  obtain ⟨z,l,q,⟨_,j,k,hz⟩,pz⟩ := hd (rs ++ m) p
  obtain ⟨i,hi⟩ := run hw j
  rw [List.append_assoc] at hz
  refine ⟨z,m ++ l,q,⟨rfl,i,k,?_⟩,pz⟩
  rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.1, hi]
  simp only [HD, if_pos hc, hm, hz]

end Aux.M5PartA

namespace ml_translator
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps ml_prog fpSem Aux.M5PartA
variable {α β : Type}

/- HOL4: explode s = l <=> s = strlit l -/
theorem explode_eq (s : mlstring) (l : string) :
    explode s = l ↔ s = implode l := by
  cases s
  simp [explode_implode]

/- HOL4: l = explode s <=> s = strlit l -/
theorem eq_explode (s : mlstring) (l : string) :
    l = explode s ↔ s = implode l := by
  rw [eq_comm, explode_eq]

/- HOL4: (build_state refs po).refs = refs ∧
  (build_state refs po).ptr_eq_oracle = po ∧
  (build_state refs po).clock = empty_state.clock ∧
  (build_state refs po).ffi = empty_state.ffi ∧
  (build_state refs po).next_type_stamp = empty_state.next_type_stamp ∧
  (build_state refs po).next_exn_stamp = empty_state.next_exn_stamp ∧
  (build_state refs po).eval_state = empty_state.eval_state -/
theorem build_state_simp (refs : store v) (po : Nat → Nat → Prop) :
    (build_state refs po).refs = refs ∧ (build_state refs po).ptr_eq_oracle = po ∧
    (build_state refs po).clock = empty_state.clock ∧ (build_state refs po).ffi = empty_state.ffi ∧
    (build_state refs po).next_type_stamp = empty_state.next_type_stamp ∧
    (build_state refs po).next_exn_stamp = empty_state.next_exn_stamp ∧
    (build_state refs po).eval_state = empty_state.eval_state := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/- HOL4: AppReturns P cl Q ⇔
    ∀v. P v ⇒
        ∃env exp.
          do_opapp [cl;v] = SOME (env,exp) ∧
          ∀refs po.
            ∃refs' po' u.
              eval_rel (build_state refs po) env exp
                       (build_state (refs++refs') po') u ∧
              Q u -/
theorem AppReturns_thm (P Q : v → Prop) (cl : v) :
    AppReturns P cl Q ↔
    ∀ v, P v →
    ∃ env exp,
    do_opapp [cl, v] = some (env,exp) ∧
    ∀ refs po, ∃ refs' po' u, eval_rel (build_state refs po) env exp (build_state (refs ++ refs') po') u ∧ Q u := by
  constructor
  · intro h x hx
    obtain ⟨e, a, _, _, _, he, _⟩ := h x hx [] (fun _ _ => False)
    refine ⟨e, a, he, ?_⟩
    intro rs po
    obtain ⟨e', a', m, p, u, he', hu⟩ := h x hx rs po
    rw [he] at he'
    cases he'
    exact ⟨m,p,u,hu⟩
  · intro h x hx rs po
    obtain ⟨e,a,he,f⟩ := h x hx
    obtain ⟨m,p,u,hu⟩ := f rs po
    exact ⟨e,a,m,p,u,he,hu⟩

/- HOL4: eval_rel (build_state s.refs s.ptr_eq_oracle) env exp
            (build_state (s.refs ++ refs') po') x ⇒
   eval_rel (s:'ffi state) env exp
            (s with <| refs := s.refs ++ refs'; ptr_eq_oracle := po' |>) x -/
theorem evaluate_empty_state_IMP {φ : Type} (s : state φ)
    (env : sem_env v)
    (exp : exp)
    (refs' : store v)
    (po' : Nat → Nat → Prop)
    (x : v) :
    eval_rel (build_state s.refs s.ptr_eq_oracle) env exp (build_state (s.refs ++ refs') po') x →
    eval_rel s env exp {s with refs := s.refs ++ refs', ptr_eq_oracle := po'} x := by
  rintro ⟨_,k,j,h⟩
  have g := evaluate_ffi_etc_intro _ _ _ _ _ s
    ⟨h, by simp, rfl, rfl, rfl, rfl, by simp, rfl⟩
  exact ⟨rfl,g⟩

/- HOL4: Eval env x1 ((a --> b) f) ==>
    Eval env x2 (a x) ==>
    Eval env (App Opapp [x1;x2]) (b (f x)) -/
theorem Eval_Arrow (a : α → v → Prop) (b : β → v → Prop) (f : α → β) (env : sem_env v) (x1 x2 : exp) (x : α) :
    Eval env x1 ((Arrow a b) f) → Eval env x2 (a x) → Eval env (App Opapp [x1, x2]) (b (f x)) := by
  intro hf ha rs po
  obtain ⟨y,m,p,hy,py⟩ := ha rs po
  obtain ⟨u,n,q,hu,pu⟩ := hf (rs ++ m) p
  obtain ⟨e,b',l,r,z,hd,⟨_,j,k,hz⟩,pz⟩ := pu x y py (rs ++ m ++ n) q
  obtain ⟨i,hi⟩ := consRun hy (run hu) (j+1)
  simp only [List.append_assoc] at hz hi
  refine ⟨z,m ++ (n ++ l),r,⟨rfl,i,k,?_⟩,pz⟩
  rw [evaluate_def.2.2.2.2.2.2.2.2.1]
  simp only [REVERSE, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, hi, if_true, hd, Nat.succ_ne_zero, if_false]
  exact hz

/- HOL4: (!v x. a x v ==> Eval (write name v env) body (b ((f:'a->'b) x))) ==>
    Eval env (Fun name body) ((a --> b) f) -/
theorem Eval_Fun (a : α → v → Prop)
    (b : β → v → Prop)
    (f : α → β)
    (env : sem_env v)
    (name : mlstring)
    (body : exp) :
    (∀ v x, a x v → Eval (write name v env) body (b (f x))) → Eval env (Fun name body) ((Arrow a b) f) := by
  intro h
  apply funIff.mpr
  intro x u hu rs po
  obtain ⟨z,m,q,hz⟩ := h u x hu rs po
  exact ⟨_,_,m,q,z,rfl,hz⟩

/- HOL4: (!v. a x v ==> Eval (write name v env) body (b (f x))) ==>
    Eval env (Fun name body) ((Eq a x --> b) f) -/
theorem Eval_Fun_Eq (a : α → v → Prop)
    (b : β → v → Prop)
    (f : α → β)
    (env : sem_env v)
    (name : mlstring)
    (body : exp)
    (x : α) :
    (∀ v, a x v → Eval (write name v env) body (b (f x))) → Eval env (Fun name body) ((Arrow (Eq a x) b) f) := by
  intro h
  apply Eval_Fun
  rintro u y ⟨rfl,hu⟩
  exact h u hu

/- HOL4: Eval env exp ((And a P --> b) f) ==>
    (P x ==> Eval env exp ((Eq a x --> b) f)) -/
theorem And_IMP_Eq (a : α → v → Prop)
    (b : β → v → Prop)
    (f : α → β)
    (env : sem_env v)
    (exp : exp)
    (P : α → Prop)
    (x : α) :
    Eval env exp ((Arrow (And a P) b) f) → P x → Eval env exp ((Arrow (Eq a x) b) f) := by
  intro h hp
  apply weaken h
  rintro u hu y w ⟨rfl,hw⟩
  exact hu x w ⟨hp,hw⟩

/- HOL4: (!x. P x ==> Eval env (Fun name exp) ((Eq a x --> b) f)) ==>
    Eval env (Fun name exp) ((And a P --> b) f) -/
theorem Eq_IMP_And (a : α → v → Prop)
    (b : β → v → Prop)
    (f : α → β)
    (env : sem_env v)
    (name : mlstring)
    (exp : exp)
    (P : α → Prop) :
    (∀ x, P x → Eval env (Fun name exp) ((Arrow (Eq a x) b) f)) → Eval env (Fun name exp) ((Arrow (And a P) b) f) := by
  intro h
  apply funIff.mpr
  rintro x w ⟨hp,hw⟩
  exact funIff.mp (h x hp) x w ⟨rfl,hw⟩

/- HOL4: (!v x. P x ==> a x v ==> Eval (write name v env) body (b (f x))) ==>
    Eval env (Fun name body) ((And a P --> b) f) -/
theorem Eval_Fun_And (a : α → v → Prop)
    (b : β → v → Prop)
    (f : α → β)
    (env : sem_env v)
    (name : mlstring)
    (body : exp)
    (P : α → Prop) :
    (∀ v x, P x → a x v → Eval (write name v env) body (b (f x))) → Eval env (Fun name body) ((Arrow (And a P) b) f) := by
  intro h
  apply Eval_Fun
  exact fun u x hu => h u x hu.1 hu.2

/- HOL4: Eval env exp (a res) /\
    (!v. a res v ==> Eval (write name v env) body (b (f res))) ==>
    Eval env (Let (SOME name) exp body) (b (LET f res)) -/
theorem Eval_Let (a : α → v → Prop)
    (b : β → v → Prop)
    (f : α → β)
    (env : sem_env v)
    (name : mlstring)
    (exp body : ast.exp)
    (res : α) :
    Eval env exp (a res) ∧ (∀ v, a res v → Eval (write name v env) body (b (f res))) →
    Eval env (Let (some name) exp body) (b (LET f res)) := by
  rintro ⟨h,g⟩
  exact letEval h g

/- HOL4: P v ==> !iden. nsLookup env.v iden = SOME v ==> Eval env (Var iden) P -/
theorem Eval_Var_general (env : sem_env v) (P : v → Prop) (v : v) :
    P v → ∀ iden, nsLookup env.v iden = some v → Eval env (Var iden) P := by
  exact fun h n hn => varIff.mpr ⟨v,hn,h⟩

/- HOL4: P v ==> !name env.
               (nsLookup env.v (Short name) = SOME v) ==>
               Eval env (Var (Short name)) P -/
theorem Eval_Var_Short (P : v → Prop) (v : v) :
    P v → ∀ name (env : sem_env semanticPrimitives.v), nsLookup env.v (Short name) = some v → Eval env (Var (Short name)) P := by
  exact fun h n e => Eval_Var_general e P v h _

/- HOL4: P v ==> !m name env.
               (nsLookup env.v (Long m (Short name)) = SOME v) ==>
               Eval env (Var (Long m (Short name))) P -/
theorem Eval_Var_Long (P : v → Prop) (v : v) :
    P v → ∀ m name (env : sem_env semanticPrimitives.v), nsLookup env.v (Long m (Short name)) = some v → Eval env (Var (Long m (Short name))) P := by
  exact fun h m n e => Eval_Var_general e P v h _

/- HOL4: !env1.
      Eval env1 (Var (Short name)) P /\
      (lookup_var name env = lookup_var name env1) ==>
      Eval env (Var (Short name)) P -/
theorem Eval_Var_SWAP_ENV (env : sem_env v) (name : mlstring) (P : v → Prop) :
    ∀ env1, Eval env1 (Var (Short name)) P ∧ lookup_var name env = lookup_var name env1 → Eval env (Var (Short name)) P := by
  rintro e ⟨h,g⟩
  unfold lookup_var at g
  rwa [varIff, g, ← varIff]

/- HOL4: LOOKUP_VAR name env x ==> Eval env (Var (Short name)) ($= x) -/
theorem LOOKUP_VAR_THM (env : sem_env v) (name : mlstring) (x : v) :
    LOOKUP_VAR name env x → Eval env (Var (Short name)) (_root_.Eq x) := by
  exact fun h => varIff.mpr ⟨x,h,rfl⟩

/- HOL4: LOOKUP_VAR name (write x v  env) y =
    if x = name then (v = y) else LOOKUP_VAR name env y -/
theorem LOOKUP_VAR_SIMP (env : sem_env v) (name x : mlstring) (v y : semanticPrimitives.v) :
    LOOKUP_VAR name (write x v env) y ↔ if x = name then v = y else LOOKUP_VAR name env y := by
  unfold LOOKUP_VAR lookup_var
  rw [lookupWrite]
  split <;> simp

/- HOL4: !n. Eval env (Lit (IntLit n)) (INT n) -/
theorem Eval_Val_INT (env : sem_env v) :
    ∀ n, Eval env (Lit (IntLit n)) (INT n) := by
  intro n
  exact litEval rfl

/- HOL4: !n. Eval env (Lit (IntLit (&n))) (NUM n) -/
theorem Eval_Val_NUM (env : sem_env v) :
    ∀ n, Eval env (Lit (IntLit (int_of_num n))) (NUM n) := by
  intro n
  exact litEval rfl

/- HOL4: Eval env (Con NONE []) (UNIT_TYPE ()) -/
theorem Eval_Val_UNIT (env : sem_env v) :
    Eval env (Con none []) (UNIT_TYPE ()) := by
  apply constEval _ (show UNIT_TYPE () (Conv none []) from rfl)
  intro s
  rw [evaluate_def.2.2.2.2.2.1]
  simp [do_con_check, REVERSE, evaluate_def.1, build_conv]

/- HOL4: Eval env True_ast (BOOL T) -/
theorem Eval_Val_BOOL_T (env : sem_env v) :
    Eval env (App (Test (Compare Leq) IntT) [Lit (IntLit 0), Lit (IntLit 0)]) (BOOL True) := by
  apply binary (Eval_Val_INT env 0) (Eval_Val_INT env 0) (by simp [Regular])
  rintro _ _ rfl rfl
  refine ⟨_,rfl,?_⟩
  intro rs f'
  rw [testApp]
  simp [INT_v, BOOL_v, do_test, dest_Litv, semanticPrimitives.int_cmp]

/- HOL4: Eval env False_ast (BOOL F) -/
theorem Eval_Val_BOOL_F (env : sem_env v) :
    Eval env (App (Test (Compare Lt) IntT) [Lit (IntLit 0), Lit (IntLit 0)]) (BOOL False) := by
  apply binary (Eval_Val_INT env 0) (Eval_Val_INT env 0) (by simp [Regular])
  rintro _ _ rfl rfl
  refine ⟨_,rfl,?_⟩
  intro rs f'
  rw [testApp]
  simp [INT_v, BOOL_v, do_test, dest_Litv, semanticPrimitives.int_cmp]

/- HOL4: !c. Eval env (Lit (Char c)) (CHAR c) -/
theorem Eval_Val_CHAR (env : sem_env v) :
    ∀ c, Eval env (Lit (ast.Char c)) (CHAR c) := by
  intro c
  exact litEval rfl

/- HOL4: !s. Eval env (Lit (StrLit s)) (STRING_TYPE s) -/
theorem Eval_Val_STRING (env : sem_env v) :
    ∀ s, Eval env (Lit (StrLit s)) (STRING_TYPE s) := by
  intro s
  exact litEval rfl

/- HOL4: !w:'a word.
    dimindex(:'a) ≤ 64 ⇒
    Eval env (Lit (if dimindex(:'a) ≤ 8
                   then Word8 (w2w w << (8-dimindex(:'a)))
                   else Word64 (w2w w << (64-dimindex(:'a)))))
             (WORD w) -/
theorem Eval_Val_WORD (env : sem_env v) :
    ∀ w : word α, dimindex α ≤ 64 →
    Eval env
    (Lit (if dimindex α ≤ 8 then Word8 (word_lsl (w2w w) (8 - dimindex α)) else Word64 (word_lsl (w2w w) (64 - dimindex α))))
    (WORD w) := by
  intro w h
  apply litEval
  exact ⟨h, by unfold WORD_v; split <;> simp_all [word_lsl]⟩

/- HOL4: ∀f : (52,11) float.
    Eval env (Lit (Float64 (float_to_fp64 f))) (FLOAT64 f) -/
theorem Eval_Val_FLOAT64 (env : sem_env v) :
    ∀ f, Eval env (Lit (Float64 (float_to_fp64 f))) (FLOAT64 f) := by
  intro x
  exact litEval rfl

/- HOL4: a < 2 ** (dimindex (:'a) - n) /\ b < 2 ** (dimindex (:'a) - n) /\
    n <= dimindex (:'a) ==>
  ((n2w a ≪ n) = ((n2w b : 'a word) ≪ n) <=> a = b) -/
theorem LSL_n2w_eq (a b n : Nat) :
    a < 2 ^ (dimindex α - n) ∧ b < 2 ^ (dimindex α - n) ∧ n ≤ dimindex α →
    (word_lsl (n2w a : word α) n = word_lsl (n2w b) n ↔ a = b) := by
  rintro ⟨ha,hb,hn⟩
  have he (q : Nat) (hq : q < 2^(dimindex α - n)) :
      (word_lsl (n2w q : word α) n).toNat = q * 2^n := by
    have hm : q < 2^dimindex α :=
      Nat.lt_of_lt_of_le hq (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    have hh := Nat.mul_lt_mul_of_pos_right hq (Nat.two_pow_pos n)
    rw [← Nat.pow_add, Nat.sub_add_cancel hn] at hh
    rw [word_lsl,n2w,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hm,
      Nat.shiftLeft_eq,Nat.mod_eq_of_lt hh]
  rw [← BitVec.toNat_inj,he a ha,he b hb]
  exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _),fun h => by rw [h]⟩

/- HOL4: EqualityType NUM /\ EqualityType INT /\
  EqualityType BOOL /\ EqualityType WORD /\
  EqualityType CHAR /\ EqualityType STRING_TYPE /\
  EqualityType UNIT_TYPE /\ EqualityType HOL_STRING_TYPE /\
  EqualityType WORD /\ EqualityType FLOAT64 -/
theorem EqualityType_NUM_BOOL :
    EqualityType NUM ∧ EqualityType INT ∧ EqualityType BOOL ∧ EqualityType (@WORD α) ∧ EqualityType CHAR ∧
    EqualityType STRING_TYPE ∧ EqualityType UNIT_TYPE ∧ EqualityType HOL_STRING_TYPE ∧ EqualityType (@WORD β) ∧
    EqualityType FLOAT64 := by
  refine ⟨?_,?_,?_,wordEquality _,?_,?_,?_,?_,wordEquality _,?_⟩
  · apply litEquality (fun x : Nat => IntLit x) (fun _ _ => Iff.rfl) _ (by intros; trivial)
    simp [Int.ofNat_inj]
  · exact litEquality IntLit (fun _ _ => Iff.rfl) (by simp) (by intros; trivial)
  · refine ⟨?_,?_,?_⟩
    · rintro x _ rfl; by_cases hx : x <;> simp [BOOL_v,Boolv,hx,no_closures]
    all_goals rintro x _ y _ ⟨rfl,rfl⟩
    all_goals by_cases hx : x <;> by_cases hy : y <;>
      simp [BOOL_v,Boolv,hx,hy,types_match,types_match_list,ctor_same_type,same_type]
  · exact litEquality ast.Char (fun _ _ => Iff.rfl) (by simp) (by intros; trivial)
  · exact litEquality StrLit (fun _ _ => Iff.rfl) (by simp) (by intros; trivial)
  · simp [EqualityType,UNIT_TYPE,UNIT_v,no_closures,types_match,types_match_list,ctor_same_type]
  · exact litEquality (fun x => StrLit (implode x)) (fun _ _ => Iff.rfl) (by simp) (by intros; trivial)
  · apply litEquality (fun x => Float64 (float_to_fp64 x)) (fun _ _ => Iff.rfl) _ (by intros; trivial)
    intro x y he
    simpa [floatRound] using congrArg fp64_to_float (ast.lit.Float64.inj he)

/- HOL4: EqualityType TY = (!x. EqualityType_at TY x) -/
theorem EqualityType_eq_at (TY : α → v → Prop) :
    EqualityType TY ↔ ∀ x, EqualityType_at TY x := by
  unfold EqualityType EqualityType_at
  exact ⟨fun h x => ⟨h.1 x,h.2.1 x,h.2.2 x⟩,
    fun h => ⟨fun x => (h x).1,fun x => (h x).2.1,fun x => (h x).2.2⟩⟩

/- HOL4: EqualityType_at TY x <=>
  !y vx vy. Case (x, y, vx, vy) ==>
  TY x vx /\ TY y vy ==>
  (x = y ==> vx = vy ==> no_closures vx)
        /\ (vx = vy <=> x = y) /\ types_match vx vy -/
theorem EqualityType_at_eq_Case_rearranged (TY : α → v → Prop) (x : α) :
    EqualityType_at TY x ↔
    ∀ y vx vy,
    K True (x,y,vx,vy) → TY x vx ∧ TY y vy → (x = y → vx = vy → no_closures vx) ∧ (vx = vy ↔ x = y) ∧ types_match vx vy := by
  constructor
  · intro h y u w _ g
    exact ⟨fun _ _ => h.1 u g.1,h.2.1 u y w g,h.2.2 u y w g⟩
  · intro h
    exact ⟨fun u hu => (h x u u trivial ⟨hu,hu⟩).1 rfl rfl,
      fun u y w g => (h y u w trivial g).2.1,
      fun u y w g => (h y u w trivial g).2.2⟩

/- HOL4: EqualityType abs = (!x y vx vy. abs x vx /\ abs y vy
    ==> (x = y ==> vx = vy ==> no_closures vx)
        /\ (vx = vy <=> x = y) /\ types_match vx vy) -/
theorem EqualityType_def_rearranged (abs : α → v → Prop) :
    EqualityType abs ↔
    ∀ x y vx vy, abs x vx ∧ abs y vy → (x = y → vx = vy → no_closures vx) ∧ (vx = vy ↔ x = y) ∧ types_match vx vy := by
  simp only [EqualityType_eq_at, EqualityType_at_eq_Case_rearranged, K, true_implies]

/- HOL4: (!a. ?r. (a = num2a r) ∧ r < (N : num))
    ==> (!TY stamps stn. (GENLIST (\n v. TY (num2a n) v) N
                = MAPi (\pos st v. v = Conv (SOME (TypeStamp st stn pos)) []) stamps)
        ==> ALL_DISTINCT stamps
        ==> EqualityType TY) -/
theorem EqualityType_from_ONTO (num2a : Nat → α) (N : Nat) :
    (∀ a, ∃ r, a = num2a r ∧ r < N) →
    ∀ (TY : α → v → Prop) stamps stn,
    GENLIST (fun n v => TY (num2a n) v) N = MAPi (fun pos st v => v = Conv (some (TypeStamp st stn pos)) []) stamps →
    ALL_DISTINCT stamps →
    EqualityType TY := by
  intro ho TY stamps stn he hd
  rw [Aux.GENLIST_eq,Aux.MAPi_eq] at he
  have hl : N = stamps.length := by simpa using congrArg List.length he
  have hf (i : Nat) (hi : i < N) :
      TY (num2a i) = (fun u => u = Conv (some (TypeStamp (stamps.get ⟨i,by omega⟩) stn i)) []) := by
    have hx := List.getElem_of_eq he (i := i) (by simp; omega)
    simpa using hx
  rw [EqualityType_def_rearranged]
  intro x y u w
  obtain ⟨a,rfl,ha⟩ := ho x
  obtain ⟨b,rfl,hb⟩ := ho y
  rw [hf a ha,hf b hb]
  rintro ⟨rfl,rfl⟩
  refine ⟨by simp [no_closures],⟨?_,?_⟩,?_⟩
  · intro g
    simp at g
    exact congrArg num2a g.2
  · intro g
    have hh := hf a ha
    rw [g,hf b hb] at hh
    exact (iff_of_eq (congrFun hh _)).mpr rfl
  · simp [types_match,ctor_same_type,same_type,types_match_list]

/- HOL4: (!a. ?r. (a = num2a r) ∧ r < (N : num))
    ==> (!TY stamps. (GENLIST (\n v. TY (num2a n) v) N
                = MAP (\st v. v = Conv (SOME (ExnStamp st)) []) stamps)
        ==> ALL_DISTINCT stamps
        ==> EqualityType TY) -/
theorem EqualityType_from_ONTO_Exn (num2a : Nat → α) (N : Nat) :
    (∀ a, ∃ r, a = num2a r ∧ r < N) →
    ∀ (TY : α → v → Prop) stamps,
    GENLIST (fun n v => TY (num2a n) v) N = MAP (fun st v => v = Conv (some (ExnStamp st)) []) stamps →
    ALL_DISTINCT stamps →
    EqualityType TY := by
  intro ho TY stamps he hd
  rw [Aux.GENLIST_eq,MAP] at he
  have hl : N = stamps.length := by simpa using congrArg List.length he
  have hf (i : Nat) (hi : i < N) :
      TY (num2a i) = (fun u => u = Conv (some (ExnStamp (stamps.get ⟨i,by omega⟩))) []) := by
    have hx := List.getElem_of_eq he (i := i) (by simp; omega)
    simpa using hx
  rw [EqualityType_def_rearranged]
  intro x y u w
  obtain ⟨a,rfl,ha⟩ := ho x
  obtain ⟨b,rfl,hb⟩ := ho y
  rw [hf a ha,hf b hb]
  rintro ⟨rfl,rfl⟩
  refine ⟨by simp [no_closures],⟨?_,?_⟩,?_⟩
  · intro g
    simp at g
    exact congrArg num2a (nthInj ((Aux.ALL_DISTINCT_iff _).mp hd) (by omega : a < stamps.length)
      (by omega : b < stamps.length) g)
  · intro g
    have hh := hf a ha
    rw [g,hf b hb] at hh
    exact (iff_of_eq (congrFun hh _)).mpr rfl
  · simp [types_match,ctor_same_type,same_type,types_match_list]

/- HOL4: !n m. types_match_list (REPLICATE n x) (REPLICATE m y) =
  (n = m /\ (0 < n ==> types_match x y)) -/
theorem types_match_list_REPLICATE (x y : v) :
    ∀ n m, types_match_list (REPLICATE n x) (REPLICATE m y) =
    (n = m ∧ (0 < n → types_match x y)) := by
  intro n
  induction n with
  | zero => intro m; cases m <;> simp [REPLICATE, types_match_list]
  | succ n ih =>
    intro m
    cases m <;> simp [REPLICATE, types_match_list, ih] <;> grind

/- HOL4: EqualityType R ==> IsTypeRep f R ==> IsTypeRep g R ==>
  g = f -/
theorem IsTypeRep_EqualityType_Unique (R : α → v → Prop) (f g : α → v) :
    EqualityType R → IsTypeRep f R → IsTypeRep g R → g = f := by
  intro h a b
  funext x
  exact (h.2.1 _ _ _ _ ⟨b x,a x⟩).mpr rfl

/- HOL4: EqualityType R ==> IsTypeRep f R ==> INJ f UNIV UNIV -/
theorem IsTypeRep_EqualityType_INJ (R : α → v → Prop) (f : α → v) :
    EqualityType R → IsTypeRep f R → INJ f UNIV UNIV := by
  intro h a
  exact ⟨fun _ _ => trivial,fun x y _ _ => (h.2.1 _ _ _ _ ⟨a x,a y⟩).mp⟩

/- HOL4: IsTypeRep NUM_v NUM /\ IsTypeRep INT_v INT /\
  IsTypeRep BOOL_v BOOL /\
  IsTypeRep CHAR_v CHAR /\
  IsTypeRep UNIT_v UNIT_TYPE /\
  IsTypeRep STRING_v STRING_TYPE /\
  IsTypeRep HOL_STRING_v HOL_STRING_TYPE /\
  (dimindex (:'a) <= 64 ==> IsTypeRep WORD_v (WORD : 'a word -> v -> bool)) -/
theorem IsTypeRep_NUM_BOOL :
    IsTypeRep NUM_v NUM ∧ IsTypeRep INT_v INT ∧ IsTypeRep BOOL_v BOOL ∧ IsTypeRep CHAR_v CHAR ∧
    IsTypeRep UNIT_v UNIT_TYPE ∧ IsTypeRep STRING_v STRING_TYPE ∧ IsTypeRep HOL_STRING_v HOL_STRING_TYPE ∧
    (dimindex α ≤ 64 → IsTypeRep (@WORD_v α) WORD) := by
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun h _ => ⟨h,rfl⟩⟩

/- HOL4: !vs1 vs2. types_match_list vs1 vs2 ==> LENGTH vs1 = LENGTH vs2 -/
theorem types_match_list_length :
    ∀ vs1 vs2, types_match_list vs1 vs2 → LENGTH vs1 = LENGTH vs2 := by
  intro xs
  induction xs with
  | nil => intro ys; cases ys <;> simp [types_match_list, LENGTH]
  | cons x xs ih =>
    intro ys
    cases ys with
    | nil => simp [types_match_list]
    | cons y ys => exact fun h => congrArg Nat.succ (ih ys (show types_match x y ∧ _ from h).2)

/- HOL4: (!v1 v2. types_match v1 v2 ==> (do_eq v1 v2 = Eq_val (v1 = v2))) /\
  (!vs1 vs2.
     types_match_list vs1 vs2 ==> (do_eq_list vs1 vs2 = Eq_val (vs1 = vs2))) -/
theorem type_match_implies_do_eq_succeeds :
    (∀ v1 v2, types_match v1 v2 → do_eq v1 v2 = Eq_val (v1 = v2)) ∧
    ∀ vs1 vs2, types_match_list vs1 vs2 → do_eq_list vs1 vs2 = Eq_val (vs1 = vs2) := by
  exact ⟨eqVal,eqList⟩

/- HOL4: (!a x1 v1 x2 v2. EqualityType a /\ a x1 v1 /\ a x2 v2 ==>
                   (do_eq v1 v2 = Eq_val (x1 = x2))) -/
theorem do_eq_succeeds :
    (∀ (a : α → v → Prop) x1 v1 x2 v2, EqualityType a ∧ a x1 v1 ∧ a x2 v2 →
    (do_eq v1 v2 = Eq_val (x1 = x2))) := by
  rintro a x u y w ⟨h,hx,hy⟩
  rw [type_match_implies_do_eq_succeeds.1 _ _ (h.2.2 x u y w ⟨hx,hy⟩),
      propext (h.2.1 x u y w ⟨hx,hy⟩)]

/- HOL4: empty_state with refs := r =
   s2 with <| refs := r'; ffi := f |> ⇔
   ∃refs ffi.
   s2 = empty_state with <| refs := refs; ffi := ffi |> ∧
   r' = r ∧ f = empty_state.ffi -/
theorem empty_state_with_refs_eq (r r' : store v) (s2 : state Unit) (f : ffi_state Unit) :
    {empty_state with refs := r} = {s2 with refs := r', ffi := f} ↔
    ∃ refs ffi, s2 = {empty_state with refs := refs, ffi := ffi} ∧ r' = r ∧ f = empty_state.ffi := by
  cases s2
  simp [state.mk.injEq, empty_state, eq_comm]
  <;> grind

/- HOL4: empty_state with <| refs := r; ffi := empty_state.ffi |> =
    empty_state with refs := r -/
theorem empty_state_with_ffi_elim (r : store v) :
    {empty_state with refs := r, ffi := empty_state.ffi} = {empty_state with refs := r} := by
  rfl

/- HOL4: Eval env x1 (a y1) /\ Eval env x2 (a y2) ==>
    EqualityType a ==>
    Eval env (App Equality [x1;x2]) (BOOL (y1 = y2)) -/
theorem Eval_Equality (env : sem_env v) (x1 x2 : exp) (a : α → v → Prop) (y1 y2 : α) :
    Eval env x1 (a y1) ∧ Eval env x2 (a y2) → EqualityType a → Eval env (App Equality [x1, x2]) (BOOL (y1 = y2)) := by
  rintro ⟨f,g⟩ h
  apply binary f g (by simp [Regular])
  intro x y hx hy
  refine ⟨_,rfl,?_⟩
  intro rs ff
  rw [eqApp, do_eq_succeeds a y1 x y2 y ⟨h,hx,hy⟩]
  rfl

/- HOL4: Eval env x1 (a y1) /\ Eval env x2 (a y2) ==>
  EqualityType a ==>
  Eval env (App PtrEq [x1;x2]) (λv. ∃c. v = Boolv c ∧ (c ⇒ y1 = y2)) -/
theorem Eval_PtrEq_guard (env : sem_env v) (x1 x2 : exp) (a : α → v → Prop) (y1 y2 : α) :
    Eval env x1 (a y1) ∧ Eval env x2 (a y2) →
    EqualityType a →
    Eval env (App PtrEq [x1,x2]) (fun v => ∃ c, v = Boolv c ∧ (c → y1 = y2)) := by
  rintro ⟨f,g⟩ h rs po
  obtain ⟨y,m,p,hy,py⟩ := g rs po
  obtain ⟨u,n,q,hu,pu⟩ := f (rs ++ m) p
  obtain ⟨i,hi⟩ := consRun hy (run hu) 0
  rw [List.append_assoc] at hi
  refine ⟨_,m ++ n,UPDATE 0 (misc.shift_seq 1 (q 0)) q,⟨rfl,i,0,?_⟩,_,rfl,
    show (y1 = y2 ∧ q 0 0) → y1 = y2 from fun hc => hc.1⟩
  rw [evaluate_def.2.2.2.2.2.2.2.2.1]
  simp only [REVERSE, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, hi, reduceCtorEq, if_false, if_true,
    do_eq_succeeds a y1 u y2 y ⟨h,pu,py⟩]
  <;> rfl

/- HOL4: Eval env x1 (λv. ∃c. v = Boolv c ∧ R c) /\
  Eval env x2 (b t1) /\ Eval env x3 (b t2) /\
  (∀c. R c ⇒ (if c then t1 else t2) = t) ==>
  Eval env (If x1 x2 x3) (b t) -/
theorem Eval_If_guard (env : sem_env v) (x1 x2 x3 : exp) (R : Prop → Prop) (b : β → v → Prop) (t1 t2 t : β) :
    Eval env x1 (fun v => ∃ c, v = Boolv c ∧ R c) ∧
    Eval env x2 (b t1) ∧ Eval env x3 (b t2) ∧
    (∀ c, R c → (if c then t1 else t2) = t) →
    Eval env (If x1 x2 x3) (b t) := by
  rintro ⟨h,g,f,k⟩
  apply ifEval h
  rintro _ ⟨p,rfl,hp⟩
  rw [← k p hp]
  by_cases hc : p
  · exact ⟨x2,by simp [do_if,hc],by simpa [hc]⟩
  · exact ⟨x3,by simp [do_if,hc,Ne.symm boolNe],by simpa [hc]⟩

/- HOL4: Eval env x1 (a y1) /\ Eval env x2 (a y2) /\ Eval env e1 (b t1) /\ Eval env e2 (b t2) ==>
  EqualityType a /\ (y1 = y2 ⇒ t1 = t2) ==>
  Eval env (If (App PtrEq [x1;x2]) e1 e2) (b (if ptr_eq y1 y2 then t1 else t2)) -/
theorem Eval_PtrEq (env : sem_env v)
    (x1 x2 : exp)
    (a : α → v → Prop)
    (y1 y2 : α)
    (e1 e2 : exp)
    (b : β → v → Prop)
    (t1 t2 : β) :
    Eval env x1 (a y1) ∧ Eval env x2 (a y2) ∧ Eval env e1 (b t1) ∧ Eval env e2 (b t2) →
    EqualityType a ∧ (y1 = y2 → t1 = t2) →
    Eval env (If (App PtrEq [x1, x2]) e1 e2) (b (if ptr_eq y1 y2 then t1 else t2)) := by
  rintro ⟨h,g,f,k⟩ ⟨eq,he⟩
  refine Eval_If_guard _ _ _ _ (fun c => c → y1 = y2) b t1 t2 _
    ⟨Eval_PtrEq_guard env _ _ a y1 y2 ⟨h,g⟩ eq,f,k,?_⟩
  unfold ptr_eq
  intros
  split <;> split <;> grind

/- HOL4: Eval env x1 (a y1) /\ Eval env x2 (a y2) ==>
  EqualityType a ==>
  Eval env (App PtrEq [x1;x2])
    (\v. ?c. v = Boolv c /\ (c ==> ptr_eq y1 y2)) -/
theorem Eval_PtrEq_test (env : sem_env v) (x1 x2 : exp) (a : α → v → Prop) (y1 y2 : α) :
    Eval env x1 (a y1) ∧ Eval env x2 (a y2) →
    EqualityType a →
    Eval env (App PtrEq [x1, x2]) (fun v => ∃ c, v = Boolv c ∧ (c → ptr_eq y1 y2)) := by
  exact Eval_PtrEq_guard env x1 x2 a y1 y2

/- HOL4: Eval env e (BOOL p) ==>
  Eval env e (\v. ?c. v = Boolv c /\ (c ==> p)) -/
theorem Eval_Bool_guard (env : sem_env v) (e : exp) (p : Prop) :
    Eval env e (BOOL p) → Eval env e (fun v => ∃ c, v = Boolv c ∧ (c → p)) := by
  intro h
  exact weaken h fun _ hu => ⟨p,hu,id⟩

/- HOL4: Eval env e1 (\v. ?c. v = Boolv c /\ (c ==> p)) /\
  Eval env e2 (\v. ?c. v = Boolv c /\ (c ==> q)) ==>
  Eval env (Log Andalso e1 e2)
    (\v. ?c. v = Boolv c /\ (c ==> p /\ q)) -/
theorem Eval_And_guard (env : sem_env v) (e1 e2 : exp) (p q : Prop) :
    Eval env e1 (fun v => ∃ c, v = Boolv c ∧ (c → p)) ∧ Eval env e2 (fun v => ∃ c, v = Boolv c ∧ (c → q)) →
    Eval env (Log Andalso e1 e2) (fun v => ∃ c, v = Boolv c ∧ (c → p ∧ q)) := by
  rintro ⟨h,g⟩
  apply logEval h
  rintro _ ⟨c,rfl,hc⟩
  by_cases hp : c
  · left
    refine ⟨by simp [do_log,hp],weaken g ?_⟩
    rintro _ ⟨d,rfl,hd⟩
    exact ⟨d,rfl,fun h => ⟨hc hp,hd h⟩⟩
  · exact Or.inr ⟨by simp [do_log,hp,Ne.symm boolNe],c,rfl,fun h => False.elim (hp h)⟩

/- HOL4: Eval env e (\v. ?c. v = Boolv c /\ (c ==> p)) /\
  Eval env e1 (b t1) /\ Eval env e2 (b t2) ==>
  (p ==> t1 = t2) ==>
  Eval env (If e e1 e2) (b (if p then t1 else t2)) -/
theorem Eval_PtrEq_If (env : sem_env v) (e e1 e2 : exp) (p : Prop) (b : α → v → Prop) (t1 t2 : α) :
    Eval env e (fun v => ∃ c, v = Boolv c ∧ (c → p)) ∧ Eval env e1 (b t1) ∧ Eval env e2 (b t2) →
    (p → t1 = t2) →
    Eval env (If e e1 e2) (b (if p then t1 else t2)) := by
  rintro ⟨h,g,f⟩ he
  refine Eval_If_guard _ _ _ _ (fun c => c → p) b t1 t2 _ ⟨h,g,f,?_⟩
  intros
  split <;> split <;> grind

/- HOL4: (a1 ==> Eval env x1 (BOOL b1)) /\
   (a2 ==> Eval env x2 (BOOL b2))
   ==>
   (a1 /\ (~CONTAINER b1 ==> a2) ==>
    Eval env (Log Orelse x1 x2) (BOOL (b1 \/ b2))) -/
theorem Eval_Or (env : sem_env v) (x1 x2 : exp) (a1 a2 b1 b2 : Prop) :
    (a1 → Eval env x1 (BOOL b1)) ∧ (a2 → Eval env x2 (BOOL b2)) →
    a1 ∧ (¬CONTAINER b1 → a2) →
    Eval env (Log Orelse x1 x2) (BOOL (b1 ∨ b2)) := by
  rintro ⟨h,g⟩ ⟨k,f⟩
  apply logEval (h k)
  rintro _ rfl
  by_cases hp : ¬b1
  · exact Or.inl ⟨by simp [do_log,BOOL_v,hp],by simpa [hp] using g (f hp)⟩
  · have hp := Classical.byContradiction hp
    exact Or.inr ⟨by simp [do_log,BOOL_v,hp,boolNe],by simp [BOOL,BOOL_v,hp]⟩

/- HOL4: (a1 ==> Eval env x1 (BOOL b1)) /\
   (a2 ==> Eval env x2 (BOOL b2))
   ==>
   (a1 /\ (CONTAINER b1 ==> a2) ==>
    Eval env (Log Andalso x1 x2) (BOOL (b1 /\ b2))) -/
theorem Eval_And (env : sem_env v) (x1 x2 : exp) (a1 a2 b1 b2 : Prop) :
    (a1 → Eval env x1 (BOOL b1)) ∧ (a2 → Eval env x2 (BOOL b2)) →
    a1 ∧ (CONTAINER b1 → a2) →
    Eval env (Log Andalso x1 x2) (BOOL (b1 ∧ b2)) := by
  rintro ⟨h,g⟩ ⟨k,f⟩
  apply logEval (h k)
  rintro _ rfl
  by_cases hp : b1
  · exact Or.inl ⟨by simp [do_log,BOOL_v,hp],by simpa [hp] using g (f hp)⟩
  · exact Or.inr ⟨by simp [do_log,BOOL_v,hp,Ne.symm boolNe],by simp [BOOL,BOOL_v,hp]⟩

/- HOL4: (a1 ==> Eval env x1 (BOOL b1)) /\
   (a2 ==> Eval env x2 (a b2)) /\
   (a3 ==> Eval env x3 (a b3))
   ==>
   (a1 /\ (CONTAINER b1 ==> a2) /\ (~CONTAINER b1 ==> a3) ==>
    Eval env (If x1 x2 x3) (a (if b1 then b2 else b3))) -/
theorem Eval_If (env : sem_env v) (x1 x2 x3 : exp) (a1 a2 a3 b1 : Prop) (a : α → v → Prop) (b2 b3 : α) :
    (a1 → Eval env x1 (BOOL b1)) ∧ (a2 → Eval env x2 (a b2)) ∧ (a3 → Eval env x3 (a b3)) →
    a1 ∧ (CONTAINER b1 → a2) ∧ (¬CONTAINER b1 → a3) →
    Eval env (If x1 x2 x3) (a (if b1 then b2 else b3)) := by
  rintro ⟨h,g,f⟩ ⟨k,hg,hf⟩
  apply ifBool (h k)
  · intro hp; rw [if_pos hp]; exact g (hg hp)
  · intro hp; rw [if_neg hp]; exact f (hf hp)

/- HOL4: Eval env x1 (BOOL b1) ==>
  Eval env (App (Arith Not BoolT) [x1]) (BOOL (~b1)) -/
theorem Eval_Bool_Not (env : sem_env v) (x1 : exp) (b1 : Prop) :
    Eval env x1 (BOOL b1) → Eval env (App (Arith ast.Not BoolT) [x1]) (BOOL (¬b1)) := by
  intro h
  apply unary h (by simp [Regular])
  rintro _ rfl
  refine ⟨_,rfl,?_⟩
  intro rs f
  rw [arithApp]
  by_cases hb : b1 <;> simp [BOOL_v,check_type,EVERY,do_arith,the_Boolv,hb,Boolv]

/- HOL4: Eval env x1 (BOOL b1) ==>
  Eval env x2 (BOOL b2) ==>
  Eval env (If x1 x2 True_ast) (BOOL (b1 ==> b2)) -/
theorem Eval_Implies (env : sem_env v) (x1 x2 : exp) (b1 b2 : Prop) :
    Eval env x1 (BOOL b1) →
    Eval env x2 (BOOL b2) →
    Eval env (If x1 x2 (App (Test (Compare Leq) IntT) [Lit (IntLit 0), Lit (IntLit 0)])) (BOOL (b1 → b2)) := by
  intro h g
  apply ifBool h
  · intro hp; simpa [hp] using g
  · intro hp; simpa [hp] using Eval_Val_BOOL_T env

/- HOL4: Eval env x1 (BOOL b1) ==>
  Eval env x2 (BOOL b2) ==>
  Eval env (App (Test Equal BoolT) [x1; x2]) (BOOL (b1 = b2)) -/
theorem Eval_BOOL_EQ (env : sem_env v) (x1 x2 : exp) (b1 b2 : Prop) :
    Eval env x1 (BOOL b1) → Eval env x2 (BOOL b2) → Eval env (App (Test ast.Equal BoolT) [x1, x2]) (BOOL (b1 ↔ b2)) := by
  intro h g
  apply binary h g (by simp [Regular])
  rintro _ _ rfl rfl
  refine ⟨_,rfl,?_⟩
  intro rs f
  rw [testApp]
  by_cases h1 : b1 <;> by_cases h2 : b2 <;>
    simp [BOOL_v,h1,h2,do_test,check_type,do_eq,do_eq_list,Boolv,ctor_same_type,same_type,LENGTH]

/- HOL4: Eval (write x v env) (Var (Short y)) p =
      if x = y then p v else Eval env (Var (Short y)) p -/
theorem Eval_Var_SIMP (env : sem_env v) (x y : mlstring) (p : v → Prop) (v : v) :
    Eval (write x v env) (Var (Short y)) p ↔ if x = y then p v else Eval env (Var (Short y)) p := by
  rw [varIff, lookupWrite, varIff]
  split <;> simp

/- HOL4: Eval env exp (a x) ==> Eval env exp ((Eq a x) x) -/
theorem Eval_Eq (env : sem_env v) (exp : exp) (a : α → v → Prop) (x : α) :
    Eval env exp (a x) → Eval env exp (Eq a x x) := by
  intro h
  exact weaken h fun _ hu => ⟨rfl,hu⟩

/- HOL4: (!x. p x f v) ==> (FUN_FORALL x. p x) f v -/
theorem FUN_FORALL_INTRO (p : α → β → v → Prop) (f : β) (v : v) :
    (∀ x, p x f v) → (FUN_FORALL p) f v := by
  exact id

/- HOL4: eval_rel s1 env e s2 x2 /\ eval_rel s1 env e s3 x3 ==>
    s2 = s3 /\ x2 = x3 -/
theorem eval_rel_11 (s1 s2 s3 : state α) (env : sem_env v) (e : exp) (x2 x3 : v) :
    eval_rel s1 env e s2 x2 ∧ eval_rel s1 env e s3 x3 → s2 = s3 ∧ x2 = x3 := by
  rintro ⟨⟨c,k,j,h⟩,⟨d,l,i,g⟩⟩
  have a := evaluate_add_to_clock _ _ _ _ _ l ⟨h,by simp⟩
  have b := evaluate_add_to_clock _ _ _ _ _ k ⟨g,by simp⟩
  dsimp only at a b
  rw [Nat.add_comm l k, a] at b
  obtain ⟨eq,hx⟩ := Prod.mk.inj b
  have ht := congrArg (fun s : state α => {s with clock := s1.clock}) eq
  cases s2
  cases s3
  simp only [state.mk.injEq] at ht
  simp at c d
  simp only [state.mk.injEq]
  exact ⟨by grind, by simpa using hx⟩

/- HOL4: (!x. Eval env exp ((p x) f)) ==>
    Eval env exp ((FUN_FORALL x. p x) f) -/
theorem Eval_FUN_FORALL [Nonempty α] (env : sem_env v) (exp : exp) (p : α → β → v → Prop) (f : β) :
    (∀ x, Eval env exp (p x f)) → Eval env exp ((FUN_FORALL p) f) := by
  intro h rs po
  obtain ⟨x,m,p,hx,_⟩ := h (Classical.choice ‹Nonempty α›) rs po
  refine ⟨x,m,p,hx,?_⟩
  intro y
  obtain ⟨u,n,q,hu,hp⟩ := h y rs po
  rw [(eval_rel_11 _ _ _ _ _ _ _ ⟨hx,hu⟩).2]
  exact hp

/- HOL4: (!x. Eval env exp ((p x) f)) =
    Eval env exp ((FUN_FORALL x. p x) f) -/
theorem Eval_FUN_FORALL_EQ [Nonempty α] (env : sem_env v) (exp : exp) (p : α → β → v → Prop) (f : β) :
    (∀ x, Eval env exp (p x f)) ↔ Eval env exp ((FUN_FORALL p) f) := by
  exact ⟨Eval_FUN_FORALL env exp p f,fun h x => weaken h fun _ hu => hu x⟩

/- HOL4: (∀a. (FUN_EXISTS x. Eq a x) = a) ∧ (∀b a. (FUN_FORALL x. a --> b x) = a --> FUN_FORALL x. b x) ∧
  ∀b a. (FUN_FORALL x. a x --> b) = (FUN_EXISTS x. a x) --> b -/
theorem FUN_QUANT_SIMP {γ : Type} [Nonempty γ] :
    (∀ a : α → v → Prop, FUN_EXISTS (fun x => Eq a x) = a) ∧
    (∀ (b : γ → β → v → Prop) (a : α → v → Prop),
      FUN_FORALL (fun x => Arrow a (b x)) = Arrow a (FUN_FORALL b)) ∧
    ∀ (b : β → v → Prop) (a : γ → α → v → Prop),
      FUN_FORALL (fun x => Arrow (a x) b) = Arrow (FUN_EXISTS a) b := by
  refine ⟨?_,?_,?_⟩
  · intro a
    funext x u
    simp [FUN_EXISTS,Eq]
  · intro b a
    funext f u
    apply propext
    constructor
    · intro h y w hw rs po
      obtain ⟨e,t,m,p,z,hd,he,_⟩ := h (Classical.choice ‹Nonempty γ›) y w hw rs po
      refine ⟨e,t,m,p,z,hd,he,?_⟩
      intro i
      obtain ⟨e',t',_,_,z',hd',he',hz⟩ := h i y w hw rs po
      rw [hd] at hd'
      cases hd'
      rw [(eval_rel_11 _ _ _ _ _ _ _ ⟨he,he'⟩).2]
      exact hz
    · intro h i y w hw rs po
      obtain ⟨e,t,m,p,z,hd,he,hz⟩ := h y w hw rs po
      exact ⟨e,t,m,p,z,hd,he,hz i⟩
  · intro b a
    funext f u
    apply propext
    constructor
    · rintro h y w ⟨i,hi⟩
      exact h i y w hi
    · exact fun h i y w hw => h y w ⟨i,hw⟩

/- HOL4: !funs fname name body.
      (ALL_DISTINCT (MAP (\ (f,x,e). f) funs)) ==>
      (!v. a n v ==>
           Eval (write name v (write_rec funs env2 env2)) body (b (f n))) ==>
      LOOKUP_VAR fname env (Recclosure env2 funs fname) ==>
      (find_recfun fname funs = SOME (name,body)) ==>
      Eval env (Var (Short fname)) ((Eq a n --> b) f) -/
theorem Eval_Recclosure_ALT (a : α → v → Prop)
    (b : β → v → Prop)
    (f : α → β)
    (env : sem_env v)
    (env2 : sem_env v)
    (n : α) :
    ∀ funs fname name body,
    ALL_DISTINCT (MAP (fun (f,_,_) => f) funs) →
    (∀ v, a n v → Eval (write name v (write_rec funs env2 env2)) body (b (f n))) →
    LOOKUP_VAR fname env (Recclosure env2 funs fname) →
    find_recfun fname funs = some (name,body) →
    Eval env (Var (Short fname)) ((Arrow (Eq a n) b) f) := by
  intro funs fname name body hd h hv hf
  apply varIff.mpr
  refine ⟨_,hv,?_⟩
  rintro _ w ⟨rfl,hw⟩ rs po
  obtain ⟨u,m,p,hu,pu⟩ := h w hw rs po
  refine ⟨_,_,m,p,u,?_,hu,pu⟩
  have he : (write_rec funs env2 env2).v = build_rec_env funs env2 env2.v := by
    unfold write_rec build_rec_env FOLDR
    generalize funs = fs at *
    suffices ∀ l : List (varN × varN × ast.exp),
        (l.foldr (fun f e => write f.1 (Recclosure env2 fs f.1) e) env2).v =
        l.foldr (fun (f,_,_) e => nsBind f (Recclosure env2 fs f) e) env2.v from this fs
    intro l
    induction l <;> simp_all [write]
  have hc : (write_rec funs env2 env2).c = env2.c := by
    unfold write_rec
    generalize funs = fs
    suffices ∀ l : List (varN × varN × ast.exp),
        (l.foldr (fun f e => write f.1 (Recclosure env2 fs f.1) e) env2).c = env2.c from this fs
    intro l
    induction l <;> simp_all [write]
  simp [do_opapp,hd,hf,write,he,hc]

/- HOL4: (!v. a n v ==>
         Eval (write name v (write_rec [(fname,name,body)] env2 env2))
              body (b (f n))) ==>
    LOOKUP_VAR fname env (Recclosure env2 [(fname,name,body)] fname) ==>
    Eval env (Var (Short fname)) ((Eq a n --> b) f) -/
theorem Eval_Recclosure (a : α → v → Prop)
    (b : β → v → Prop)
    (f : α → β)
    (env : sem_env v)
    (env2 : sem_env v)
    (n : α)
    (fname name : mlstring)
    (body : exp) :
    (∀ v, a n v → Eval (write name v (write_rec [(fname,name,body)] env2 env2)) body (b (f n))) →
    LOOKUP_VAR fname env (Recclosure env2 [(fname,name,body)] fname) →
    Eval env (Var (Short fname)) ((Arrow (Eq a n) b) f) := by
  intro h g
  exact Eval_Recclosure_ALT a b f env env2 n _ _ name body
    (by simp [ALL_DISTINCT,MAP]) h g (by simp [find_recfun])

/- HOL4: LOOKUP_VAR name env (Recclosure x1 x2 x3) ==>
    (P f (Recclosure x1 x2 x3) =
     Eval env (Var (Short name)) (P f)) -/
theorem Eval_Eq_Recclosure (env x1 : sem_env v)
    (name x3 : mlstring)
    (x2 : List (varN × varN × exp))
    (P : α → v → Prop)
    (f : α) :
    LOOKUP_VAR name env (Recclosure x1 x2 x3) → (P f (Recclosure x1 x2 x3) ↔ Eval env (Var (Short name)) (P f)) := by
  intro h
  unfold LOOKUP_VAR lookup_var at h
  simp [varIff,h]

/- HOL4: Eval env (Fun v x) p ==>
    !env2. Eval env2 (Var name) ($= (Closure env v x)) ==>
           Eval env2 (Var name) p -/
theorem Eval_Eq_Fun (env : sem_env v) (x : exp) (name : «namespace».id modN varN) (p : v → Prop) (v : mlstring) :
    Eval env (Fun v x) p → ∀ env2, Eval env2 (Var name) (_root_.Eq (Closure env v x)) → Eval env2 (Var name) p := by
  intro h e he
  exact weaken he fun _ hu => hu ▸ funIff.mp h

/- HOL4: Eval env exp P ==> (!v. P v ==> Q v) ==> Eval env exp Q -/
theorem Eval_WEAKEN (env : sem_env v) (exp : exp) (P Q : v → Prop) :
    Eval env exp P → (∀ v, P v → Q v) → Eval env exp Q := by
  exact weaken

/- HOL4: (!v. P v = (v = x)) ==>
    Eval env (Var name) ($= x) ==> Eval env (Var name) P -/
theorem Eval_CONST (env : sem_env v) (P : v → Prop) (x : v) (name : «namespace».id modN varN) :
    (∀ v, P v ↔ v = x) → Eval env (Var name) (_root_.Eq x) → Eval env (Var name) P := by
  intro h g
  exact weaken g fun u hu => (h u).mpr hu.symm

/- HOL4: ∀n1 n2.
    Eval env x1 (INT n1) ⇒
    Eval env x2 (INT n2) ⇒
    Eval env (App (Arith Add IntT) [x1; x2]) (INT (n1 + n2)) -/
theorem Eval_INT_ADD (env : sem_env v) (x1 x2 : exp) :
    ∀ n1 n2, Eval env x1 (INT n1) → Eval env x2 (INT n2) → Eval env (App (Arith ast.Add IntT) [x1, x2]) (INT (n1 + n2)) := by
  intro n1 n2 h g
  apply binary h g (by simp [Regular])
  rintro _ _ rfl rfl
  refine ⟨_,rfl,?_⟩
  intro rs f'
  rw [arithApp]
  simp [INT_v, check_type, EVERY, do_arith, MAP, the_Litv_IntLit]

/- HOL4: ∀n1 n2.
    Eval env x1 (INT n1) ⇒
    Eval env x2 (INT n2) ⇒
    Eval env (App (Arith Sub IntT) [x1; x2]) (INT (n1 - n2)) -/
theorem Eval_INT_SUB (env : sem_env v) (x1 x2 : exp) :
    ∀ n1 n2, Eval env x1 (INT n1) → Eval env x2 (INT n2) → Eval env (App (Arith ast.Sub IntT) [x1, x2]) (INT (n1 - n2)) := by
  intro n1 n2 h g
  apply binary h g (by simp [Regular])
  rintro _ _ rfl rfl
  refine ⟨_,rfl,?_⟩
  intro rs f'
  rw [arithApp]
  simp [INT_v, check_type, EVERY, do_arith, MAP, the_Litv_IntLit]

/- HOL4: ∀n1 n2.
    Eval env x1 (INT n1) ⇒
    Eval env x2 (INT n2) ⇒
    Eval env (App (Arith Mul IntT) [x1; x2]) (INT (n1 * n2)) -/
theorem Eval_INT_MULT (env : sem_env v) (x1 x2 : exp) :
    ∀ n1 n2, Eval env x1 (INT n1) → Eval env x2 (INT n2) → Eval env (App (Arith ast.Mul IntT) [x1, x2]) (INT (n1 * n2)) := by
  intro n1 n2 h g
  apply binary h g (by simp [Regular])
  rintro _ _ rfl rfl
  refine ⟨_,rfl,?_⟩
  intro rs f'
  rw [arithApp]
  simp [INT_v, check_type, EVERY, do_arith, MAP, the_Litv_IntLit]

/- HOL4: ∀n1 n2.
    Eval env x1 (INT n1) ⇒
    Eval env x2 (INT n2) ⇒
    PRECONDITION (n2 ≠ 0) ⇒
    Eval env (App (Arith (Div RoundDown) IntT) [x1; x2]) (INT (n1 / n2)) -/
theorem Eval_INT_DIV (env : sem_env v) (x1 x2 : exp) :
    ∀ n1 n2,
    Eval env x1 (INT n1) →
    Eval env x2 (INT n2) →
    PRECONDITION (n2 ≠ 0) →
    Eval env (App (Arith (ast.Div RoundDown) IntT) [x1, x2]) (INT (int_div n1 n2)) := by
  intro n1 n2 h g hn
  apply binary h g (by simp [Regular])
  rintro _ _ rfl rfl
  refine ⟨_,rfl,?_⟩
  intro rs f'
  unfold PRECONDITION at hn
  rw [arithApp]
  simp [INT_v, check_type, EVERY, do_arith, MAP, the_Litv_IntLit,
    hn]

/- HOL4: ∀n1 n2.
    Eval env x1 (INT n1) ⇒
    Eval env x2 (INT n2) ⇒
    PRECONDITION (n2 ≠ 0) ⇒
    Eval env (App (Arith (Mod RoundDown) IntT) [x1; x2]) (INT (n1 % n2)) -/
theorem Eval_INT_MOD (env : sem_env v) (x1 x2 : exp) :
    ∀ n1 n2,
    Eval env x1 (INT n1) →
    Eval env x2 (INT n2) →
    PRECONDITION (n2 ≠ 0) →
    Eval env (App (Arith (ast.Mod RoundDown) IntT) [x1, x2]) (INT (int_mod n1 n2)) := by
  intro n1 n2 h g hn
  apply binary h g (by simp [Regular])
  rintro _ _ rfl rfl
  refine ⟨_,rfl,?_⟩
  intro rs f'
  unfold PRECONDITION at hn
  rw [arithApp]
  simp [INT_v, check_type, EVERY, do_arith, MAP, the_Litv_IntLit,
    hn]

/- HOL4: ∀n1 n2.
    Eval env x1 (INT n1) ⇒
    Eval env x2 (INT n2) ⇒
    PRECONDITION (n2 ≠ 0) ⇒
    Eval env (App (Arith (Div TowardsZero) IntT) [x1; x2]) (INT (n1 quot n2)) -/
theorem Eval_INT_QUOT (env : sem_env v) (x1 x2 : exp) :
    ∀ n1 n2,
    Eval env x1 (INT n1) →
    Eval env x2 (INT n2) →
    PRECONDITION (n2 ≠ 0) →
    Eval env (App (Arith (ast.Div TowardsZero) IntT) [x1, x2]) (INT (int_quot n1 n2)) := by
  intro n1 n2 h g hn
  apply binary h g (by simp [Regular])
  rintro _ _ rfl rfl
  refine ⟨_,rfl,?_⟩
  intro rs f'
  unfold PRECONDITION at hn
  rw [arithApp]
  simp [INT_v, check_type, EVERY, do_arith, MAP, the_Litv_IntLit,
    hn]

/- HOL4: ∀n1 n2.
    Eval env x1 (INT n1) ⇒
    Eval env x2 (INT n2) ⇒
    PRECONDITION (n2 ≠ 0) ⇒
    Eval env (App (Arith (Mod TowardsZero) IntT) [x1; x2]) (INT (n1 rem n2)) -/
theorem Eval_INT_REM (env : sem_env v) (x1 x2 : exp) :
    ∀ n1 n2,
    Eval env x1 (INT n1) →
    Eval env x2 (INT n2) →
    PRECONDITION (n2 ≠ 0) →
    Eval env (App (Arith (ast.Mod TowardsZero) IntT) [x1, x2]) (INT (int_rem n1 n2)) := by
  intro n1 n2 h g hn
  apply binary h g (by simp [Regular])
  rintro _ _ rfl rfl
  refine ⟨_,rfl,?_⟩
  intro rs f'
  unfold PRECONDITION at hn
  rw [arithApp]
  simp [INT_v, check_type, EVERY, do_arith, MAP, the_Litv_IntLit,
    hn]

/- HOL4: ∀f n1 n2.
    Eval env x1 (INT n1) ==>
    Eval env x2 (INT n2) ==>
    Eval env (App (Test (Compare f) IntT) [x1;x2]) (BOOL (int_cmp f n1 n2)) -/
theorem Eval_INT_CMP (env : sem_env v) (x1 x2 : exp) :
    ∀ f n1 n2,
    Eval env x1 (INT n1) →
    Eval env x2 (INT n2) →
    Eval env (App (Test (Compare f) IntT) [x1,x2]) (BOOL (semanticPrimitives.int_cmp f n1 n2)) := by
  intro f n1 n2 h g
  apply binary h g (by simp [Regular])
  rintro _ _ rfl rfl
  refine ⟨_,rfl,?_⟩
  intro rs f'
  rw [testApp]
  simp [INT_v, BOOL_v, do_test, dest_Litv, semanticPrimitives.int_cmp]

/- HOL4: ∀n1 n2.
    Eval env x1 (INT n1) ⇒ Eval env x2 (INT n2) ⇒ Eval env (App (Test (Compare Lt) IntT) [x1; x2]) (BOOL (n1 < n2)) -/
theorem Eval_INT_LESS (env : sem_env v) (x1 x2 : exp) :
    ∀ n1 n2,
    Eval env x1 (INT n1) → Eval env x2 (INT n2) → Eval env (App (Test (Compare Lt) IntT) [x1, x2]) (BOOL (n1 < n2)) := by
  exact Eval_INT_CMP env x1 x2 Lt

/- HOL4: ∀n1 n2.
    Eval env x1 (INT n1) ⇒ Eval env x2 (INT n2) ⇒ Eval env (App (Test (Compare Leq) IntT) [x1; x2]) (BOOL (n1 ≤ n2)) -/
theorem Eval_INT_LESS_EQ (env : sem_env v) (x1 x2 : exp) :
    ∀ n1 n2,
    Eval env x1 (INT n1) → Eval env x2 (INT n2) → Eval env (App (Test (Compare Leq) IntT) [x1, x2]) (BOOL (n1 ≤ n2)) := by
  exact Eval_INT_CMP env x1 x2 Leq

/- HOL4: ∀n1 n2.
    Eval env x1 (INT n1) ⇒ Eval env x2 (INT n2) ⇒ Eval env (App (Test (Compare Gt) IntT) [x1; x2]) (BOOL (n1 > n2)) -/
theorem Eval_INT_GREATER (env : sem_env v) (x1 x2 : exp) :
    ∀ n1 n2,
    Eval env x1 (INT n1) → Eval env x2 (INT n2) → Eval env (App (Test (Compare Gt) IntT) [x1, x2]) (BOOL (n1 > n2)) := by
  exact Eval_INT_CMP env x1 x2 Gt

/- HOL4: ∀n1 n2.
    Eval env x1 (INT n1) ⇒ Eval env x2 (INT n2) ⇒ Eval env (App (Test (Compare Geq) IntT) [x1; x2]) (BOOL (n1 ≥ n2)) -/
theorem Eval_INT_GREATER_EQ (env : sem_env v) (x1 x2 : exp) :
    ∀ n1 n2,
    Eval env x1 (INT n1) → Eval env x2 (INT n2) → Eval env (App (Test (Compare Geq) IntT) [x1, x2]) (BOOL (n1 ≥ n2)) := by
  exact Eval_INT_CMP env x1 x2 Geq

/- HOL4: Eval env x1 (INT i1) ==>
  Eval env x2 (INT i2) ==>
  Eval env (App (Test Equal IntT) [x1; x2]) (BOOL (i1 = i2)) -/
theorem Eval_INT_EQ (env : sem_env v) (x1 x2 : exp) (i1 i2 : Int) :
    Eval env x1 (INT i1) → Eval env x2 (INT i2) → Eval env (App (Test ast.Equal IntT) [x1, x2]) (BOOL (i1 = i2)) := by
  intro h g
  apply binary h g (by simp [Regular])
  rintro _ _ rfl rfl
  refine ⟨_,rfl,?_⟩
  intro rs f'
  rw [testApp]
  simp [INT_v, BOOL_v, check_type, do_test, do_eq, lit_same_type]

/- HOL4: Eval env x1 (NUM n1) ==>
  Eval env x2 (NUM n2) ==>
  Eval env (App (Test Equal IntT) [x1; x2]) (BOOL (n1 = n2)) -/
theorem Eval_NUM_EQ (env : sem_env v) (x1 x2 : exp) (n1 n2 : Nat) :
    Eval env x1 (NUM n1) → Eval env x2 (NUM n2) → Eval env (App (Test ast.Equal IntT) [x1, x2]) (BOOL (n1 = n2)) := by
  intro h g
  simpa only [Int.ofNat_inj] using Eval_INT_EQ env x1 x2 n1 n2 h g

/- HOL4: Eval env x1 (INT i) ==> PRECONDITION (0 <= i) ==>
   Eval env x1 (NUM (Num i)) -/
theorem Eval_Num (env : sem_env v) (x1 : exp) (i : Int) :
    Eval env x1 (INT i) → PRECONDITION (0 ≤ i) → Eval env x1 (NUM (Num i)) := by
  intro h hi
  have hp : 0 ≤ i := hi
  have he : i = (Num i : Int) := by
    have h' := Classical.epsilon_spec (p := fun n : Nat => if 0 ≤ i then i = (n : Int) else i = -(n : Int))
      ⟨i.toNat, by simp only [if_pos hp]; omega⟩
    simp only [if_pos hp] at h'
    unfold Num; simp only [if_pos hp]; exact h'
  show Eval env x1 (INT ↑(Num i))
  rwa [← he]

/- HOL4: Eval env x1 (INT i) ==>
   Eval env ^code (NUM (Num (ABS i))) -/
theorem Eval_Num_ABS (env : sem_env v) (x1 : exp) (i : Int) :
    Eval env x1 (INT i) →
    Eval env
    (Let (some (mlit "k")) x1
    (If (App (Test (Compare Lt) IntT) [Var (Short (mlit "k")), Lit (IntLit 0)])
    (App (Arith ast.Sub IntT) [Lit (IntLit 0), Var (Short (mlit "k"))]) (Var (Short (mlit "k"))))) (NUM (Num (ABS i))) := by
  intro h
  apply letEval h
  rintro _ rfl
  have g := localInt (mlit "k") env i
  apply ifBool (Eval_INT_LESS _ _ _ i 0 g (Eval_Val_INT _ 0))
  · intro hi
    have hn : i ≤ 0 := by omega
    simp only [ABS,if_pos hi]
    apply Eval_Num _ _ _ _ (by unfold PRECONDITION; omega)
    simpa using Eval_INT_SUB _ _ _ 0 i (Eval_Val_INT _ 0) g
  · intro hi
    simp only [ABS,if_neg hi]
    exact Eval_Num _ _ _ g (by unfold PRECONDITION; omega)

/- HOL4: num_of_int (& n) = n /\ num_of_int (- & n) = n -/
theorem num_of_int_num (n : Nat) :
    num_of_int (int_of_num n) = n ∧ num_of_int (-int_of_num n) = n := by
  simp [num_of_int, int_of_num]

/- HOL4: Eval env x1 (INT i) ⇒
  Eval env
    (Let (SOME «k») x1
       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
          (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»)))) (NUM (num_of_int i)) -/
theorem Eval_num_of_int (env : sem_env v) (x1 : exp) (i : Int) :
    Eval env x1 (INT i) →
    Eval env
    (Let (some (mlit "k")) x1
    (If (App (Test (Compare Lt) IntT) [Var (Short (mlit "k")), Lit (IntLit 0)])
    (App (Arith ast.Sub IntT) [Lit (IntLit 0), Var (Short (mlit "k"))]) (Var (Short (mlit "k"))))) (NUM (num_of_int i)) := by
  have hp : 0 ≤ ABS i := by unfold ABS; split <;> omega
  have hn : ABS i = ↑(Num (ABS i)) := by
    have h' := Classical.epsilon_spec (p := fun n : Nat => if 0 ≤ ABS i then ABS i = (n : Int) else ABS i = -(n : Int))
      ⟨i.natAbs, by simp only [if_pos hp]; unfold ABS; split <;> omega⟩
    simp only [if_pos hp] at h'
    unfold Num; simp only [if_pos hp]; exact h'
  have he : num_of_int i = Num (ABS i) := by
    unfold num_of_int
    have hg : ABS i = ↑i.natAbs := by unfold ABS; split <;> omega
    omega
  rw [he]
  exact Eval_Num_ABS env x1 i

/- HOL4: Eval env x1 (NUM n) ==>
   Eval env x1 (INT (int_of_num n)) -/
theorem Eval_int_of_num (env : sem_env v) (x1 : exp) (n : Nat) :
    Eval env x1 (NUM n) → Eval env x1 (INT (int_of_num n)) := by
  exact id

/- HOL4: Eval env x1 ((A --> NUM) f) ==>
   Eval env x1 ((A --> INT) (int_of_num o f)) -/
theorem Eval_int_of_num_o (env : sem_env v) (x1 : exp) (A : α → v → Prop) (f : α → Nat) :
    Eval env x1 ((Arrow A NUM) f) → Eval env x1 ((Arrow A INT) (int_of_num ∘ f)) := by
  exact id

/- HOL4: Eval env x1 ((INT --> A) f) ==>
   Eval env x1 ((NUM --> A) (f o int_of_num)) -/
theorem Eval_o_int_of_num (env : sem_env v) (x1 : exp) (A : α → v → Prop) (f : Int → α) :
    Eval env x1 ((Arrow INT A) f) → Eval env x1 ((Arrow NUM A) (f ∘ int_of_num)) := by
  intro h
  exact weaken h fun u hu n => hu (int_of_num n)

/- HOL4: Eval env x1 (INT i) ==>
   Eval env (App (Arith Sub IntT) [Lit (IntLit 0); x1]) (INT (-i)) -/
theorem Eval_int_negate (env : sem_env v) (x1 : exp) (i : Int) :
    Eval env x1 (INT i) → Eval env (App (Arith ast.Sub IntT) [Lit (IntLit 0), x1]) (INT (-i)) := by
  intro h
  simpa using Eval_INT_SUB env _ _ 0 i (Eval_Val_INT env 0) h

/- HOL4: Eval env x1 (NUM n) ⇒
  Eval env x2 (NUM m) ⇒
  PRECONDITION (m ≤ n) ⇒
  Eval env (App (Arith Sub IntT) [x1; x2]) (NUM (n − m)) -/
theorem Eval_NUM_SUB (env : sem_env v) (x1 x2 : exp) (m n : Nat) :
    Eval env x1 (NUM n) →
    Eval env x2 (NUM m) →
    PRECONDITION (m ≤ n) →
    Eval env (App (Arith ast.Sub IntT) [x1, x2]) (NUM (n - m)) := by
  intro h g hle
  change Eval env _ (INT ↑(n - m))
  rw [Int.ofNat_sub hle]
  exact Eval_INT_SUB env _ _ _ _ h g

/- HOL4: Eval env x1 (NUM n1) ⇒ Eval env x2 (NUM n2) ⇒ Eval env (App (Arith Add IntT) [x1; x2]) (NUM (n1 + n2)) -/
theorem Eval_NUM_ADD (env : sem_env v) (x1 x2 : exp) (n1 n2 : Nat) :
    Eval env x1 (NUM n1) → Eval env x2 (NUM n2) → Eval env (App (Arith ast.Add IntT) [x1, x2]) (NUM (n1 + n2)) := by
  intro h g
  change Eval env _ (INT ↑(n1 + n2))
  rw [Int.natCast_add]
  exact Eval_INT_ADD env _ _ _ _ h g

/- HOL4: Eval env x1 (NUM n1) ⇒ Eval env x2 (NUM n2) ⇒ Eval env (App (Arith Mul IntT) [x1; x2]) (NUM (n1 * n2)) -/
theorem Eval_NUM_MULT (env : sem_env v) (x1 x2 : exp) (n1 n2 : Nat) :
    Eval env x1 (NUM n1) → Eval env x2 (NUM n2) → Eval env (App (Arith ast.Mul IntT) [x1, x2]) (NUM (n1 * n2)) := by
  intro h g
  change Eval env _ (INT ↑(n1 * n2))
  rw [Int.natCast_mul]
  exact Eval_INT_MULT env _ _ _ _ h g

/- HOL4: Eval env x1 (NUM n1) ⇒
  Eval env x2 (NUM n2) ⇒
  PRECONDITION (n2 ≠ 0) ⇒
  Eval env (App (Arith (Div RoundDown) IntT) [x1; x2]) (NUM (n1 DIV n2)) -/
theorem Eval_NUM_DIV (env : sem_env v) (x1 x2 : exp) (n1 n2 : Nat) :
    Eval env x1 (NUM n1) →
    Eval env x2 (NUM n2) →
    PRECONDITION (n2 ≠ 0) →
    Eval env (App (Arith (ast.Div RoundDown) IntT) [x1, x2]) (NUM (n1 / n2)) := by
  intro h g hp
  have hn : (n2 : Int) ≠ 0 := Int.ofNat_ne_zero.mpr hp
  change Eval env _ (INT ↑(n1 / n2))
  simpa [int_div, hp, PRECONDITION, Int.fdiv_eq_ediv_of_nonneg, show n2 ≠ 0 from hp] using
    Eval_INT_DIV env x1 x2 n1 n2 h g hn

/- HOL4: Eval env x1 (NUM n1) ⇒
  Eval env x2 (NUM n2) ⇒
  PRECONDITION (n2 ≠ 0) ⇒
  Eval env (App (Arith (Mod RoundDown) IntT) [x1; x2]) (NUM (n1 MOD n2)) -/
theorem Eval_NUM_MOD (env : sem_env v) (x1 x2 : exp) (n1 n2 : Nat) :
    Eval env x1 (NUM n1) →
    Eval env x2 (NUM n2) →
    PRECONDITION (n2 ≠ 0) →
    Eval env (App (Arith (ast.Mod RoundDown) IntT) [x1, x2]) (NUM (n1 % n2)) := by
  intro h g hp
  have hn : (n2 : Int) ≠ 0 := Int.ofNat_ne_zero.mpr hp
  change Eval env _ (INT ↑(n1 % n2))
  simpa [int_mod, hp, PRECONDITION, Int.fmod_eq_emod_of_nonneg, show n2 ≠ 0 from hp] using
    Eval_INT_MOD env x1 x2 n1 n2 h g hn

/- HOL4: Eval env x1 (NUM m) ==>
  Eval env x2 (NUM n) ==>
  Eval env ^code (NUM (sub_check m n)) -/
theorem Eval_NUM_SUB_check (env : sem_env v) (x1 x2 : exp) (m n : Nat) :
    Eval env x1 (NUM m) →
    Eval env x2 (NUM n) →
    Eval env
    (Let (some (mlit "k")) (App (Arith ast.Sub IntT) [x1, x2])
    (If (App (Test (Compare Lt) IntT) [Var (Short (mlit "k")), Lit (IntLit 0)]) (Lit (IntLit 0)) (Var (Short (mlit "k")))))
    (NUM (sub_check m n)) := by
  intro h g
  apply letEval (Eval_INT_SUB env x1 x2 m n h g)
  rintro _ rfl
  have f := localInt (mlit "k") env (↑m - ↑n)
  apply ifBool (Eval_INT_LESS _ _ _ _ 0 f (Eval_Val_INT _ 0))
  · intro hi
    rw [show sub_check m n = 0 by unfold sub_check; omega]
    exact Eval_Val_NUM _ 0
  · intro hi
    change Eval _ _ (INT ↑(m - n))
    rw [Int.ofNat_sub (by omega : n ≤ m)]
    exact f

/- HOL4: Eval env x1 (NUM m) ==>
  Eval env x2 (NUM n) ==>
  Eval env ^code (NUM (m - n)) -/
theorem Eval_NUM_SUB_check' (env : sem_env v) (x1 x2 : exp) (m n : Nat) :
    Eval env x1 (NUM m) →
    Eval env x2 (NUM n) →
    Eval env
    (Let (some (mlit "k")) (App (Arith ast.Sub IntT) [x1, x2])
    (If (App (Test (Compare Lt) IntT) [Var (Short (mlit "k")), Lit (IntLit 0)]) (Lit (IntLit 0)) (Var (Short (mlit "k")))))
    (NUM (m - n)) := by
  exact Eval_NUM_SUB_check env x1 x2 m n

/- HOL4: Eval env x1 (NUM n1) ⇒ Eval env x2 (NUM n2) ⇒ Eval env (App (Test (Compare Lt) IntT) [x1; x2]) (BOOL (n1 < n2)) -/
theorem Eval_NUM_LESS (env : sem_env v) (x1 x2 : exp) (n1 n2 : Nat) :
    Eval env x1 (NUM n1) → Eval env x2 (NUM n2) → Eval env (App (Test (Compare Lt) IntT) [x1, x2]) (BOOL (n1 < n2)) := by
  intro h g
  simpa using Eval_INT_LESS env x1 x2 n1 n2 h g

/- HOL4: Eval env x1 (NUM n1) ⇒ Eval env x2 (NUM n2) ⇒ Eval env (App (Test (Compare Leq) IntT) [x1; x2]) (BOOL (n1 ≤ n2)) -/
theorem Eval_NUM_LESS_EQ (env : sem_env v) (x1 x2 : exp) (n1 n2 : Nat) :
    Eval env x1 (NUM n1) → Eval env x2 (NUM n2) → Eval env (App (Test (Compare Leq) IntT) [x1, x2]) (BOOL (n1 ≤ n2)) := by
  intro h g
  simpa using Eval_INT_LESS_EQ env x1 x2 n1 n2 h g

/- HOL4: Eval env x1 (NUM n1) ⇒ Eval env x2 (NUM n2) ⇒ Eval env (App (Test (Compare Gt) IntT) [x1; x2]) (BOOL (n1 > n2)) -/
theorem Eval_NUM_GREATER (env : sem_env v) (x1 x2 : exp) (n1 n2 : Nat) :
    Eval env x1 (NUM n1) → Eval env x2 (NUM n2) → Eval env (App (Test (Compare Gt) IntT) [x1, x2]) (BOOL (n1 > n2)) := by
  intro h g
  simpa using Eval_INT_GREATER env x1 x2 n1 n2 h g

/- HOL4: Eval env x1 (NUM n1) ⇒ Eval env x2 (NUM n2) ⇒ Eval env (App (Test (Compare Geq) IntT) [x1; x2]) (BOOL (n1 ≥ n2)) -/
theorem Eval_NUM_GREATER_EQ (env : sem_env v) (x1 x2 : exp) (n1 n2 : Nat) :
    Eval env x1 (NUM n1) → Eval env x2 (NUM n2) → Eval env (App (Test (Compare Geq) IntT) [x1, x2]) (BOOL (n1 ≥ n2)) := by
  intro h g
  simpa using Eval_INT_GREATER_EQ env x1 x2 n1 n2 h g

/- HOL4: !n. Eval env x (NUM n) ==>
        Eval env (App (Test Equal IntT) [x; Lit (IntLit 0)]) (BOOL (n = 0)) -/
theorem Eval_NUM_EQ_0 (env : sem_env v) (x : exp) :
    ∀ n, Eval env x (NUM n) → Eval env (App (Test ast.Equal IntT) [x, Lit (IntLit 0)]) (BOOL (n = 0)) := by
  intro n h
  exact Eval_NUM_EQ env _ _ _ _ h (Eval_Val_NUM env 0)

/- HOL4: Eval env x1 (WORD (w1:'a word)) /\
  Eval env x2 (WORD (w2:'a word)) ==>
  Eval env
       (App (Arith And (if dimindex (:'a) <= 8 then WordT W8 else WordT W64)) [x1;x2])
       (WORD (word_and w1 w2)) -/
theorem Eval_word_and (env : sem_env v) (x1 x2 : exp) (w1 w2 : word α) :
    Eval env x1 (WORD w1) ∧ Eval env x2 (WORD w2) →
    Eval env (App (Arith ast.And (if dimindex α ≤ 8 then WordT W8 else WordT W64)) [x1, x2]) (WORD (word_and w1 w2)) := by
  rintro ⟨h,g⟩
  apply binary h g (by simp [Regular])
  rintro _ _ ⟨hw,rfl⟩ ⟨_,rfl⟩
  refine ⟨_,⟨hw,rfl⟩,?_⟩
  intro r f
  rw [arithApp]
  by_cases he : dimindex α ≤ 8
  · have ht : word_and (word_lsl (w2w w1 : word8) (dimindex (Fin 8) - dimindex α))
        (word_lsl (w2w w2 : word8) (dimindex (Fin 8) - dimindex α)) =
        word_lsl (w2w (w1 &&& w2) : word8) (dimindex (Fin 8) - dimindex α) :=
      alignAnd (by rw [Aux.dimindex_8]; omega) w1 w2
    simp only [Aux.dimindex_8,word_lsl,word_and] at ht
    simp [WORD_v,he,do_arith,check_type,EVERY,MAP,the_Litv_Word8,word_and,ht]
  · have ht : word_and (word_lsl (w2w w1 : word64) (dimindex (Fin 64) - dimindex α))
        (word_lsl (w2w w2 : word64) (dimindex (Fin 64) - dimindex α)) =
        word_lsl (w2w (w1 &&& w2) : word64) (dimindex (Fin 64) - dimindex α) :=
      alignAnd (by rw [Aux.dimindex_64]; omega) w1 w2
    simp only [Aux.dimindex_64,word_lsl,word_and] at ht
    simp [WORD_v,he,hw,do_arith,check_type,EVERY,MAP,the_Litv_Word64,word_and,ht]

/- HOL4: Eval env x1 (WORD (w1:'a word)) /\
  Eval env x2 (WORD (w2:'a word)) ==>
  Eval env
       (App (Arith Or (if dimindex (:'a) <= 8 then WordT W8 else WordT W64)) [x1;x2])
       (WORD (word_or w1 w2)) -/
theorem Eval_word_or (env : sem_env v) (x1 x2 : exp) (w1 w2 : word α) :
    Eval env x1 (WORD w1) ∧ Eval env x2 (WORD w2) →
    Eval env (App (Arith ast.Or (if dimindex α ≤ 8 then WordT W8 else WordT W64)) [x1, x2]) (WORD (word_or w1 w2)) := by
  rintro ⟨h,g⟩
  apply binary h g (by simp [Regular])
  rintro _ _ ⟨hw,rfl⟩ ⟨_,rfl⟩
  refine ⟨_,⟨hw,rfl⟩,?_⟩
  intro r f
  rw [arithApp]
  by_cases he : dimindex α ≤ 8
  · have ht : word_or (word_lsl (w2w w1 : word8) (dimindex (Fin 8) - dimindex α))
        (word_lsl (w2w w2 : word8) (dimindex (Fin 8) - dimindex α)) =
        word_lsl (w2w (w1 ||| w2) : word8) (dimindex (Fin 8) - dimindex α) :=
      alignOr (by rw [Aux.dimindex_8]; omega) w1 w2
    simp only [Aux.dimindex_8,word_lsl,word_or] at ht
    simp [WORD_v,he,do_arith,check_type,EVERY,MAP,the_Litv_Word8,word_or,ht]
  · have ht : word_or (word_lsl (w2w w1 : word64) (dimindex (Fin 64) - dimindex α))
        (word_lsl (w2w w2 : word64) (dimindex (Fin 64) - dimindex α)) =
        word_lsl (w2w (w1 ||| w2) : word64) (dimindex (Fin 64) - dimindex α) :=
      alignOr (by rw [Aux.dimindex_64]; omega) w1 w2
    simp only [Aux.dimindex_64,word_lsl,word_or] at ht
    simp [WORD_v,he,hw,do_arith,check_type,EVERY,MAP,the_Litv_Word64,word_or,ht]

/- HOL4: Eval env x1 (WORD (w1:'a word)) /\
  Eval env x2 (WORD (w2:'a word)) ==>
  Eval env
       (App (Arith Xor (if dimindex (:'a) <= 8 then WordT W8 else WordT W64)) [x1;x2])
       (WORD (word_xor w1 w2)) -/
theorem Eval_word_xor (env : sem_env v) (x1 x2 : exp) (w1 w2 : word α) :
    Eval env x1 (WORD w1) ∧ Eval env x2 (WORD w2) →
    Eval env (App (Arith ast.Xor (if dimindex α ≤ 8 then WordT W8 else WordT W64)) [x1, x2]) (WORD (word_xor w1 w2)) := by
  rintro ⟨h,g⟩
  apply binary h g (by simp [Regular])
  rintro _ _ ⟨hw,rfl⟩ ⟨_,rfl⟩
  refine ⟨_,⟨hw,rfl⟩,?_⟩
  intro r f
  rw [arithApp]
  by_cases he : dimindex α ≤ 8
  · have ht : word_xor (word_lsl (w2w w1 : word8) (dimindex (Fin 8) - dimindex α))
        (word_lsl (w2w w2 : word8) (dimindex (Fin 8) - dimindex α)) =
        word_lsl (w2w (w1 ^^^ w2) : word8) (dimindex (Fin 8) - dimindex α) :=
      alignXor (by rw [Aux.dimindex_8]; omega) w1 w2
    simp only [Aux.dimindex_8,word_lsl,word_xor] at ht
    simp [WORD_v,he,do_arith,check_type,EVERY,MAP,the_Litv_Word8,word_xor,ht]
  · have ht : word_xor (word_lsl (w2w w1 : word64) (dimindex (Fin 64) - dimindex α))
        (word_lsl (w2w w2 : word64) (dimindex (Fin 64) - dimindex α)) =
        word_lsl (w2w (w1 ^^^ w2) : word64) (dimindex (Fin 64) - dimindex α) :=
      alignXor (by rw [Aux.dimindex_64]; omega) w1 w2
    simp only [Aux.dimindex_64,word_lsl,word_xor] at ht
    simp [WORD_v,he,hw,do_arith,check_type,EVERY,MAP,the_Litv_Word64,word_xor,ht]

/- HOL4: (p * m + p * n = p * (m + n)) /\
    (p * m + n * p = p * (m + n)) /\
    (m * p + p * n = p * (m + n)) /\
    (m * p + n * p = p * (m + n:num)) /\
    (p * m - p * n = p * (m - n)) /\
    (p * m - n * p = p * (m - n)) /\
    (m * p - p * n = p * (m - n)) /\
    (m * p - n * p = p * (m - n:num)) -/
theorem DISTRIB_ANY (p m n : Nat) :
    (p * m + p * n = p * (m + n)) ∧
    (p * m + n * p = p * (m + n)) ∧
    (m * p + p * n = p * (m + n)) ∧
    (m * p + n * p = p * (m + n : Nat)) ∧
    (p * m - p * n = p * (m - n)) ∧
    (p * m - n * p = p * (m - n)) ∧
    (m * p - p * n = p * (m - n)) ∧
    (m * p - n * p = p * (m - n : Nat)) := by
  simp [Nat.add_mul, Nat.sub_mul, Nat.mul_comm p]

/- HOL4: !n p q. 0 < n ∧ 0 < q ==>
            ((n * p) MOD (n * q) = n * (p MOD q)) /\
            ((p * n) MOD (n * q) = n * (p MOD q)) /\
            ((n * p) MOD (q * n) = n * (p MOD q)) /\
            ((p * n) MOD (q * n) = n * (p MOD q)) -/
theorem MOD_COMMON_FACTOR_ANY :
    ∀ n p q : Nat, 0 < n ∧ 0 < q →
    ((n * p) % (n * q) = n * (p % q)) ∧
    ((p * n) % (n * q) = n * (p % q)) ∧
    ((n * p) % (q * n) = n * (p % q)) ∧
    ((p * n) % (q * n) = n * (p % q)) := by
  rintro n p q _
  simp only [Nat.mul_comm p n,Nat.mul_comm q n,Nat.mul_mod_mul_left,and_self]

/- HOL4: dimindex (:'a) <= k ==>
    (2 ** (k − dimindex (:α)) * (q MOD dimword (:α))) MOD 2 ** k =
    (2 ** (k − dimindex (:α)) * q) MOD 2 ** k -/
theorem Eval_word_add_lemma (k q : Nat) :
    dimindex α ≤ k →
    (2 ^ (k - dimindex α) * (q % dimword α)) % 2 ^ k =
    (2 ^ (k - dimindex α) * q) % 2 ^ k := by
  intro h
  have he : 2^k = 2^(k - dimindex α) * dimword α := by
    rw [dimword, ← Nat.pow_add, Nat.sub_add_cancel h]
  rw [he,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,Nat.mod_mod]

/- HOL4: Eval env x1 (WORD (w1:'a word)) /\
  Eval env x2 (WORD (w2:'a word)) ==>
  Eval env
       (App (Arith Add (if dimindex (:'a) <= 8 then WordT W8 else WordT W64)) [x1;x2])
       (WORD (word_add w1 w2)) -/
theorem Eval_word_add (env : sem_env v) (x1 x2 : exp) (w1 w2 : word α) :
    Eval env x1 (WORD w1) ∧ Eval env x2 (WORD w2) →
    Eval env (App (Arith ast.Add (if dimindex α ≤ 8 then WordT W8 else WordT W64)) [x1, x2]) (WORD (w1 + w2)) := by
  rintro ⟨h,g⟩
  apply binary h g (by simp [Regular])
  rintro _ _ ⟨hw,rfl⟩ ⟨_,rfl⟩
  refine ⟨_,⟨hw,rfl⟩,?_⟩
  intro r f
  rw [arithApp]
  by_cases he : dimindex α ≤ 8
  · have ht : word_add (word_lsl (w2w w1 : word8) (dimindex (Fin 8) - dimindex α))
        (word_lsl (w2w w2 : word8) (dimindex (Fin 8) - dimindex α)) =
        word_lsl (w2w (w1 + w2) : word8) (dimindex (Fin 8) - dimindex α) :=
      alignAdd (by rw [Aux.dimindex_8]; omega) w1 w2
    simp only [Aux.dimindex_8,word_lsl,word_add] at ht
    simp [WORD_v,he,do_arith,check_type,EVERY,MAP,the_Litv_Word8,word_add,ht]
  · have ht : word_add (word_lsl (w2w w1 : word64) (dimindex (Fin 64) - dimindex α))
        (word_lsl (w2w w2 : word64) (dimindex (Fin 64) - dimindex α)) =
        word_lsl (w2w (w1 + w2) : word64) (dimindex (Fin 64) - dimindex α) :=
      alignAdd (by rw [Aux.dimindex_64]; omega) w1 w2
    simp only [Aux.dimindex_64,word_lsl,word_add] at ht
    simp [WORD_v,he,hw,do_arith,check_type,EVERY,MAP,the_Litv_Word64,word_add,ht]

/- HOL4: dimindex (:'a) <= k /\ n' < dimword (:α) ==>
    (n * 2 ** (k − dimindex (:α)) +
      (2 ** k − (n' * 2 ** (k − dimindex (:α))) MOD 2 ** k) MOD 2 ** k) MOD 2 ** k =
    ((n + dimword (:α) − n') * 2 ** (k − dimindex (:α))) MOD 2 ** k -/
theorem Eval_word_sub_lemma (k n n' : Nat) :
    dimindex α ≤ k ∧ n' < dimword α →
    (n * 2 ^ (k - dimindex α) +
    (2 ^ k - (n' * 2 ^ (k - dimindex α)) % 2 ^ k) % 2 ^ k) % 2 ^ k =
    ((n + dimword α - n') * 2 ^ (k - dimindex α)) % 2 ^ k := by
  rintro ⟨h,h'⟩
  have hp : 2 ^ k = dimword α * 2 ^ (k - dimindex α) := by
    rw [dimword,← Nat.pow_add,Nat.add_sub_of_le h]
  have hl := Nat.mul_lt_mul_of_pos_right h' (Nat.two_pow_pos (k-dimindex α))
  rw [hp,Nat.mod_eq_of_lt hl,Nat.add_mod_mod,Nat.sub_mul,Nat.add_mul,
    Nat.add_sub_assoc (Nat.le_of_lt hl)]

/- HOL4: Eval env x1 (WORD (w1:'a word)) /\
  Eval env x2 (WORD (w2:'a word)) ==>
  Eval env
       (App (Arith Sub (if dimindex (:'a) <= 8 then WordT W8 else WordT W64)) [x1;x2])
       (WORD (word_sub w1 w2)) -/
theorem Eval_word_sub (env : sem_env v) (x1 x2 : exp) (w1 w2 : word α) :
    Eval env x1 (WORD w1) ∧ Eval env x2 (WORD w2) →
    Eval env (App (Arith ast.Sub (if dimindex α ≤ 8 then WordT W8 else WordT W64)) [x1, x2]) (WORD (w1 - w2)) := by
  rintro ⟨h,g⟩
  apply binary h g (by simp [Regular])
  rintro _ _ ⟨hw,rfl⟩ ⟨_,rfl⟩
  refine ⟨_,⟨hw,rfl⟩,?_⟩
  intro r f
  rw [arithApp]
  by_cases he : dimindex α ≤ 8
  · have ht : word_sub (word_lsl (w2w w1 : word8) (dimindex (Fin 8) - dimindex α))
        (word_lsl (w2w w2 : word8) (dimindex (Fin 8) - dimindex α)) =
        word_lsl (w2w (w1 - w2) : word8) (dimindex (Fin 8) - dimindex α) :=
      alignSub (by rw [Aux.dimindex_8]; omega) w1 w2
    simp only [Aux.dimindex_8,word_lsl,word_sub] at ht
    simp [WORD_v,he,do_arith,check_type,EVERY,MAP,the_Litv_Word8,word_sub,ht]
  · have ht : word_sub (word_lsl (w2w w1 : word64) (dimindex (Fin 64) - dimindex α))
        (word_lsl (w2w w2 : word64) (dimindex (Fin 64) - dimindex α)) =
        word_lsl (w2w (w1 - w2) : word64) (dimindex (Fin 64) - dimindex α) :=
      alignSub (by rw [Aux.dimindex_64]; omega) w1 w2
    simp only [Aux.dimindex_64,word_lsl,word_sub] at ht
    simp [WORD_v,he,hw,do_arith,check_type,EVERY,MAP,the_Litv_Word64,word_sub,ht]

/- HOL4: Eval env x1 (WORD (w1:'a word)) /\
  Eval env x2 (WORD (w2:'a word)) ==>
  Eval env
    (App (Test Equal (WordT (if dimindex (:'a) <= 8 then W8 else W64))) [x1;x2])
    (BOOL (w1 = w2)) -/
theorem Eval_word_eq (env : sem_env v) (x1 x2 : exp) (w1 w2 : word α) :
    Eval env x1 (WORD w1) ∧ Eval env x2 (WORD w2) →
    Eval env (App (Test ast.Equal (WordT (if dimindex α ≤ 8 then W8 else W64))) [x1, x2]) (BOOL (w1 = w2)) := by
  rintro ⟨h,g⟩
  apply binary h g (by simp [Regular])
  rintro _ _ ⟨hw,rfl⟩ ⟨_,rfl⟩
  refine ⟨_,rfl,?_⟩
  intro r f
  rw [testApp]
  by_cases he : dimindex α ≤ 8
  · have hi := packInj w1 w2 (show dimindex α ≤ dimindex (Fin 8) by rwa [Aux.dimindex_8])
    simp only [Aux.dimindex_8] at hi
    simp [WORD_v,he,do_test,do_eq,lit_same_type,check_type,BOOL_v]
    exact congrArg Boolv (propext hi)
  · have hi := packInj w1 w2 (show dimindex α ≤ dimindex (Fin 64) by rwa [Aux.dimindex_64])
    simp only [Aux.dimindex_64] at hi
    simp [WORD_v,he,hw,do_test,do_eq,lit_same_type,check_type,BOOL_v]
    exact congrArg Boolv (propext hi)

/- HOL4: (n:num) < 2 ** k ∧ k ≤ d ⇒ n * 2 ** (d - k) < 2 ** d -/
theorem less_two_pow_lemma (n k d : Nat) :
    (n : Nat) < 2 ^ k ∧ k ≤ d → n * 2 ^ (d - k) < 2 ^ d := by
  rintro ⟨h,g⟩
  calc
    _ < 2^k * 2^(d-k) := Nat.mul_lt_mul_of_pos_right h (by exact Nat.two_pow_pos _)
    _ = _ := by rw [← Nat.pow_add, Nat.add_sub_of_le g]

/- HOL4: Eval env x1 (WORD (w1:'a word)) /\
  Eval env x2 (WORD (w2:'a word)) ==>
  Eval env
    (if dimindex (:'a) <= 8 then
       App (Test (Compare Lt) (WordT W8)) [x1;x2]
     else
       App (Test (Compare Lt) IntT) [App (FromTo (WordT W64) IntT) [x1];
                                     App (FromTo (WordT W64) IntT) [x2]])
    (BOOL (w1 <+ w2)) -/
theorem Eval_word_lo (env : sem_env v) (x1 x2 : exp) (w1 w2 : word α) :
    Eval env x1 (WORD w1) ∧ Eval env x2 (WORD w2) →
    Eval env
    (if dimindex α ≤ 8 then App (Test (Compare Lt) (WordT W8)) [x1, x2]
    else App (Test (Compare Lt) IntT) [App (FromTo (WordT W64) IntT) [x1], App (FromTo (WordT W64) IntT) [x2]])
    (BOOL (word_lo w1 w2)) := by
  rintro ⟨h,g⟩
  by_cases he : dimindex α ≤ 8
  · rw [if_pos he]
    apply binary h g (by simp [Regular])
    rintro _ _ ⟨_,rfl⟩ ⟨_,rfl⟩
    refine ⟨_,rfl,?_⟩
    intro r f
    have ht := fun w : word α => packNat w (show dimindex α ≤ dimindex (Fin 8) by rwa [Aux.dimindex_8])
    simp only [Aux.dimindex_8,word_lsl] at ht
    rw [testApp]
    simp [WORD_v,he,do_test,dest_Litv,semanticPrimitives.num_cmp,BOOL_v,ht,
      word_lo, Nat.mul_lt_mul_right (Nat.two_pow_pos _)]
  · rw [if_neg he]
    have hs := Eval_NUM_LESS env _ _ _ _ (read64 h he) (read64 g he)
    simpa [word_lo, Nat.mul_lt_mul_right (Nat.two_pow_pos _)] using hs

/- HOL4: Eval env x1 (WORD (w1:'a word)) /\
  Eval env x2 (WORD (w2:'a word)) ==>
  Eval env
    (if dimindex (:'a) <= 8 then
       App (Test (Compare Leq) (WordT W8)) [x1;x2]
     else
       App (Test (Compare Leq) IntT) [App (FromTo (WordT W64) IntT) [x1];
                                      App (FromTo (WordT W64) IntT) [x2]])
    (BOOL (w1 <=+ w2)) -/
theorem Eval_word_ls (env : sem_env v) (x1 x2 : exp) (w1 w2 : word α) :
    Eval env x1 (WORD w1) ∧ Eval env x2 (WORD w2) →
    Eval env
    (if dimindex α ≤ 8 then App (Test (Compare Leq) (WordT W8)) [x1, x2]
    else App (Test (Compare Leq) IntT) [App (FromTo (WordT W64) IntT) [x1], App (FromTo (WordT W64) IntT) [x2]])
    (BOOL (word_ls w1 w2)) := by
  rintro ⟨h,g⟩
  by_cases he : dimindex α ≤ 8
  · rw [if_pos he]
    apply binary h g (by simp [Regular])
    rintro _ _ ⟨_,rfl⟩ ⟨_,rfl⟩
    refine ⟨_,rfl,?_⟩
    intro r f
    have ht := fun w : word α => packNat w (show dimindex α ≤ dimindex (Fin 8) by rwa [Aux.dimindex_8])
    simp only [Aux.dimindex_8,word_lsl] at ht
    rw [testApp]
    simp [WORD_v,he,do_test,dest_Litv,semanticPrimitives.num_cmp,BOOL_v,ht,
      word_ls, Nat.mul_le_mul_right_iff (Nat.two_pow_pos _)]
  · rw [if_neg he]
    have hs := Eval_NUM_LESS_EQ env _ _ _ _ (read64 h he) (read64 g he)
    simpa [word_ls, Nat.mul_le_mul_right_iff (Nat.two_pow_pos _)] using hs

/- HOL4: Eval env x1 (WORD w1) ∧ Eval env x2 (WORD w2) ⇒
  Eval env
    (if dimindex (:α) ≤ 8 then App (Test (Compare Lt) (WordT W8)) [x2; x1]
     else App (Test (Compare Lt) IntT) [App (FromTo (WordT W64) IntT) [x2]; App (FromTo (WordT W64) IntT) [x1]])
    (BOOL (w1 >₊ w2)) -/
theorem Eval_word_hi (env : sem_env v) (x1 x2 : exp) (w1 w2 : word α) :
    Eval env x1 (WORD w1) ∧ Eval env x2 (WORD w2) →
    Eval env
    (if dimindex α ≤ 8 then App (Test (Compare Lt) (WordT W8)) [x2, x1]
    else App (Test (Compare Lt) IntT) [App (FromTo (WordT W64) IntT) [x2], App (FromTo (WordT W64) IntT) [x1]])
    (BOOL (word_hi w1 w2)) := by
  exact fun h => Eval_word_lo env x2 x1 w2 w1 ⟨h.2,h.1⟩

/- HOL4: Eval env x1 (WORD w1) ∧ Eval env x2 (WORD w2) ⇒
  Eval env
    (if dimindex (:α) ≤ 8 then App (Test (Compare Leq) (WordT W8)) [x2; x1]
     else App (Test (Compare Leq) IntT) [App (FromTo (WordT W64) IntT) [x2]; App (FromTo (WordT W64) IntT) [x1]])
    (BOOL (w1 ≥₊ w2)) -/
theorem Eval_word_hs (env : sem_env v) (x1 x2 : exp) (w1 w2 : word α) :
    Eval env x1 (WORD w1) ∧ Eval env x2 (WORD w2) →
    Eval env
    (if dimindex α ≤ 8 then App (Test (Compare Leq) (WordT W8)) [x2, x1]
    else App (Test (Compare Leq) IntT) [App (FromTo (WordT W64) IntT) [x2], App (FromTo (WordT W64) IntT) [x1]])
    (BOOL (word_hs w1 w2)) := by
  exact fun h => Eval_word_ls env x2 x1 w2 w1 ⟨h.2,h.1⟩

/- HOL4: dimindex (:α) < 8 ==>
    w2n ((w2w:'a word ->word8) w << (8 − dimindex (:α)) >>>
            (8 − dimindex (:α))) = w2n w -/
theorem w2n_w2w_8 (w : word α) :
    dimindex α < 8 →
    w2n (word_lsr (word_lsl (w2w w : word8) (8 - dimindex α)) (8 - dimindex α)) = w2n w := by
  intro h
  simpa only [Aux.dimindex_8] using unpackNat w (show dimindex α ≤ dimindex (Fin 8) by rw [Aux.dimindex_8]; omega)

/- HOL4: dimindex (:α) < 64 ==>
    w2n ((w2w:'a word ->word64) w << (64 − dimindex (:α)) >>>
            (64 − dimindex (:α))) = w2n w -/
theorem w2n_w2w_64 (w : word α) :
    dimindex α < 64 →
    w2n (word_lsr (word_lsl (w2w w : word64) (64 - dimindex α)) (64 - dimindex α)) = w2n w := by
  intro h
  simpa only [Aux.dimindex_64] using unpackNat w (show dimindex α ≤ dimindex (Fin 64) by rw [Aux.dimindex_64]; omega)

/- HOL4: do_arith (Shift sh) (WordT W8)
    [Litv (Word8 w); Litv (Word8 (shift_count8 sh n))] =
  SOME (INR (Litv (Word8 (shift8_lookup sh w n)))) -/
theorem do_arith_shift_count8 (sh : shift) (n : Nat) (w : word8) :
    do_arith (Shift sh) (WordT W8)
    [Litv (Word8 w), Litv (Word8 (shift_count8 sh n))] =
    some (Sum.inr (Litv (Word8 (shift8_lookup sh w n)))) := by
  have hd := Aux.dimindex_8
  have hc : w2n (shift_count8 sh n) =
      (if sh = Ror then n % dimindex (Fin 8) else min n (dimindex (Fin 8))) := by
    simp only [shift_count8,w2n,n2w,BitVec.toNat_ofNat,hd]
    apply Nat.mod_eq_of_lt
    split <;> omega
  simp only [do_arith,MAP,List.map_cons,List.map_nil,the_Litv_Word8,hc]
  cases sh <;> simp [shift8_lookup,word_lsl,word_lsr,word_asr,word_ror,
    lslMin,lsrMin,asrMin,BitVec.rotateRight_mod_eq_rotateRight]

/- HOL4: do_arith (Shift sh) (WordT W64)
    [Litv (Word64 w); Litv (Word64 (shift_count64 sh n))] =
  SOME (INR (Litv (Word64 (shift64_lookup sh w n)))) -/
theorem do_arith_shift_count64 (sh : shift) (n : Nat) (w : word64) :
    do_arith (Shift sh) (WordT W64)
    [Litv (Word64 w), Litv (Word64 (shift_count64 sh n))] =
    some (Sum.inr (Litv (Word64 (shift64_lookup sh w n)))) := by
  have hd := Aux.dimindex_64
  have hc : w2n (shift_count64 sh n) =
      (if sh = Ror then n % dimindex (Fin 64) else min n (dimindex (Fin 64))) := by
    simp only [shift_count64,w2n,n2w,BitVec.toNat_ofNat,hd]
    apply Nat.mod_eq_of_lt
    split <;> omega
  simp only [do_arith,MAP,List.map_cons,List.map_nil,the_Litv_Word64,hc]
  cases sh <;> simp [shift64_lookup,word_lsl,word_lsr,word_asr,word_ror,
    lslMin,lsrMin,asrMin,BitVec.rotateRight_mod_eq_rotateRight]

/- HOL4: do_app st (Arith (Shift sh) (WordT W8))
    [Litv (Word8 w8); Litv (Word8 (shift_count8 sh n))] =
    SOME (st, Rval (Litv (Word8 (shift8_lookup sh w8 n)))) /\
  do_app st (Arith (Shift sh) (WordT W64))
    [Litv (Word64 w64); Litv (Word64 (shift_count64 sh n))] =
    SOME (st, Rval (Litv (Word64 (shift64_lookup sh w64 n)))) -/
theorem do_app_shift_counts (st : store v × ffi_state α) (sh : shift) (n : Nat) (w8 : word8) (w64 : word64) :
    do_app st (Arith (Shift sh) (WordT W8))
    [Litv (Word8 w8), Litv (Word8 (shift_count8 sh n))] =
    some (st, Rval (Litv (Word8 (shift8_lookup sh w8 n)))) ∧
    do_app st (Arith (Shift sh) (WordT W64))
    [Litv (Word64 w64), Litv (Word64 (shift_count64 sh n))] =
    some (st, Rval (Litv (Word64 (shift64_lookup sh w64 n)))) := by
  obtain ⟨rs,f⟩ := st
  simp [arithApp,check_type,EVERY,do_arith_shift_count8,do_arith_shift_count64]

/- HOL4: Eval env x1 (WORD (w:word8)) /\
  Eval env x2 (WORD (shift_count8 sh n)) ==>
  Eval env (App (Arith (Shift sh) (WordT W8)) [x1; x2])
    (WORD (shift8_lookup sh w n)) -/
theorem Eval_word_shift8 (env : sem_env v) (x1 x2 : exp) (sh : shift) (n : Nat) (w : word8) :
    Eval env x1 (WORD w) ∧ Eval env x2 (WORD (shift_count8 sh n)) →
    Eval env (App (Arith (Shift sh) (WordT W8)) [x1, x2]) (WORD (shift8_lookup sh w n)) := by
  rintro ⟨h,g⟩
  apply binary h g (by simp [Regular])
  simp only [word8Eq]
  rintro _ _ rfl rfl
  refine ⟨_,(word8Eq _ _).mpr rfl,?_⟩
  intro r f
  exact (do_app_shift_counts (r,f) sh n w 0).1

/- HOL4: Eval env x1 (WORD (w:word64)) /\
  Eval env x2 (WORD (shift_count64 sh n)) ==>
  Eval env (App (Arith (Shift sh) (WordT W64)) [x1; x2])
    (WORD (shift64_lookup sh w n)) -/
theorem Eval_word_shift64 (env : sem_env v) (x1 x2 : exp) (sh : shift) (n : Nat) (w : word64) :
    Eval env x1 (WORD w) ∧ Eval env x2 (WORD (shift_count64 sh n)) →
    Eval env (App (Arith (Shift sh) (WordT W64)) [x1, x2]) (WORD (shift64_lookup sh w n)) := by
  rintro ⟨h,g⟩
  apply binary h g (by simp [Regular])
  simp only [word64Eq]
  rintro _ _ rfl rfl
  refine ⟨_,(word64Eq _ _).mpr rfl,?_⟩
  intro r f
  exact (do_app_shift_counts (r,f) sh n 0 w).2

/- HOL4: Eval env x1 (WORD (w:'a word)) ==>
    Eval env
      (if dimindex (:'a) = 8 then
         App (FromTo (WordT W8) IntT) [x1]
       else if dimindex (:'a) = 64 then
         App (FromTo (WordT W64) IntT) [x1]
       else if dimindex (:'a) < 8 then
         App (FromTo (WordT W8) IntT) [ShiftExp W8 Lsr (8 - dimindex (:'a)) x1]
       else
         App (FromTo (WordT W64) IntT) [ShiftExp W64 Lsr (64 - dimindex (:'a)) x1])
      (NUM (w2n w)) -/
theorem Eval_w2n (env : sem_env v) (x1 : exp) (w : word α) :
    Eval env x1 (WORD (w : word α)) →
    Eval env
    (if dimindex α = 8 then
    App (FromTo (WordT W8) IntT) [x1]
    else if dimindex α = 64 then
    App (FromTo (WordT W64) IntT) [x1]
    else if dimindex α < 8 then
    App (FromTo (WordT W8) IntT) [ShiftExp W8 Lsr (8 - dimindex α) x1]
    else
    App (FromTo (WordT W64) IntT) [ShiftExp W64 Lsr (64 - dimindex α) x1])
    (NUM (w2n w)) := by
  intro h
  have hw := wordBound h
  by_cases h8 : dimindex α = 8
  · rw [if_pos h8]
    have hd : dimindex α = dimindex (Fin 8) := by rw [Aux.dimindex_8]; omega
    rw [pack8 _ (by omega)] at h
    have g := readWord8 h
    unfold packed at g
    rw [packNat _ (Nat.le_of_eq hd)] at g
    simpa [hd] using g
  rw [if_neg h8]
  by_cases h64 : dimindex α = 64
  · rw [if_pos h64]
    have hd : dimindex α = dimindex (Fin 64) := by rw [Aux.dimindex_64]; omega
    rw [pack64 _ (by constructor <;> omega)] at h
    have g := readWord64 h
    unfold packed at g
    rw [packNat _ (Nat.le_of_eq hd)] at g
    simpa [hd] using g
  rw [if_neg h64]
  split
  · have hd : dimindex α ≤ dimindex (Fin 8) := by rw [Aux.dimindex_8]; omega
    rw [pack8 _ (by omega)] at h
    have g := readWord8 (sh8 Lsr (dimindex (Fin 8) - dimindex α) h)
    rw [show w2n (shift8_lookup Lsr (packed (Fin 8) w) (dimindex (Fin 8) - dimindex α)) = w2n w from unpackNat w hd,Aux.dimindex_8] at g
    exact g
  · have hd : dimindex α ≤ dimindex (Fin 64) := by rw [Aux.dimindex_64]; omega
    rw [pack64 _ (by constructor <;> omega)] at h
    have g := readWord64 (sh64 Lsr (dimindex (Fin 64) - dimindex α) h)
    rw [show w2n (shift64_lookup Lsr (packed (Fin 64) w) (dimindex (Fin 64) - dimindex α)) = w2n w from unpackNat w hd,Aux.dimindex_64] at g
    exact g

/- HOL4: Eval env x1 (WORD w) ⇒
  Eval env
    (Let (SOME «x»)
       (if dimindex (:α) = 8 then App (FromTo (WordT W8) IntT) [x1]
        else if dimindex (:α) = 64 then App (FromTo (WordT W64) IntT) [x1]
        else if dimindex (:α) < 8 then
          App (FromTo (WordT W8) IntT)
            [App (Arith (Shift Lsr) (WordT W8)) [x1; Lit (Word8 (shift_count8 Lsr (8 − dimindex (:α))))]]
        else
          App (FromTo (WordT W64) IntT)
            [App (Arith (Shift Lsr) (WordT W64))
               [x1;
                Lit
                  (if W64 = W8 then Word8 (shift_count8 Lsr (64 − dimindex (:α)))
                   else Word64 (shift_count64 Lsr (64 − dimindex (:α))))]])
       (If (App (Test (Compare Lt) IntT) [Var (Short «x»); Lit (IntLit (&(2 ** (dimindex (:α) − 1))))])
          (Var (Short «x»)) (App (Arith Sub IntT) [Var (Short «x»); Lit (IntLit (&(2 ** dimindex (:α))))])))
    (INT (w2i w)) -/
theorem Eval_w2i (env : sem_env v) (x1 : exp) (w : word α) :
    Eval env x1 (WORD w) →
    Eval env
    (Let (some (mlit "x"))
    (if dimindex α = 8 then App (FromTo (WordT W8) IntT) [x1]
    else if dimindex α = 64 then App (FromTo (WordT W64) IntT) [x1]
    else if dimindex α < 8 then
    App (FromTo (WordT W8) IntT)
    [App (Arith (Shift Lsr) (WordT W8)) [x1, Lit (Word8 (shift_count8 Lsr (8 - dimindex α)))]]
    else
    App (FromTo (WordT W64) IntT)
    [App (Arith (Shift Lsr) (WordT W64))
    [x1,
    Lit
    (if W64 = W8 then Word8 (shift_count8 Lsr (64 - dimindex α))
    else Word64 (shift_count64 Lsr (64 - dimindex α)))]])
    (If (App (Test (Compare Lt) IntT) [Var (Short (mlit "x")), Lit (IntLit (int_of_num (2 ^ (dimindex α - 1))))])
    (Var (Short (mlit "x"))) (App (Arith ast.Sub IntT) [Var (Short (mlit "x")), Lit (IntLit (int_of_num (2 ^ dimindex α)))])))
    (INT (w2i w)) := by
  intro h
  apply letEval (Eval_w2n env x1 w h)
  rintro _ rfl
  have g := localInt (mlit "x") env (w2n w)
  apply ifBool (Eval_INT_LESS _ _ _ _ _ g (Eval_Val_INT _ (int_of_num (2^(dimindex α-1)))))
  have hm : word_msb w ↔ 2^(dimindex α-1) ≤ w2n w := by
    unfold word_msb fcp_index
    rw [if_pos (by have := Aux.dimindex_pos α; omega),← BitVec.msb_eq_getLsbD_last,BitVec.msb_eq_decide]
    simp [w2n]
  · intro hl
    rw [w2i,if_neg (fun hf => (by unfold int_of_num at hl; have := hm.mp hf; omega : False))]
    exact g
  · intro hl
    have hm : word_msb w := by
      unfold word_msb fcp_index
      rw [if_pos (by have := Aux.dimindex_pos α; omega),← BitVec.msb_eq_getLsbD_last,BitVec.msb_eq_decide]
      simp only [decide_eq_true_eq]
      unfold int_of_num w2n at hl
      omega
    have hp := Nat.two_pow_pos (dimindex α - 1)
    have hw := w.isLt
    unfold int_of_num w2n at hl
    have he : w2i w = (w2n w : Int) - int_of_num (2^dimindex α) := by
      rw [w2i,if_pos hm,w2n,BitVec.toNat_neg,Nat.mod_eq_of_lt (by omega)]
      unfold int_of_num w2n
      omega
    rw [he]
    exact Eval_INT_SUB _ _ _ _ _ g (Eval_Val_INT _ _)

/- HOL4: dimindex (:'a) <= 64 ==>
    Eval env x1 (INT n) ==>
    Eval env
      (if dimindex (:'a) = 8 then
         App (FromTo IntT (WordT W8)) [x1]
       else if dimindex (:'a) = 64 then
         App (FromTo IntT (WordT W64)) [x1]
       else if dimindex (:'a) < 8 then
         ShiftExp W8 Lsl (8 - dimindex (:'a)) (App (FromTo IntT (WordT W8)) [x1])
       else
         ShiftExp W64 Lsl (64 - dimindex (:'a)) (App (FromTo IntT (WordT W64)) [x1]))
      (WORD ((i2w n):'a word)) -/
theorem Eval_i2w (env : sem_env v) (x1 : exp) (n : Int) :
    dimindex α ≤ 64 →
    Eval env x1 (INT n) →
    Eval env
    (if dimindex α = 8 then
    App (FromTo IntT (WordT W8)) [x1]
    else if dimindex α = 64 then
    App (FromTo IntT (WordT W64)) [x1]
    else if dimindex α < 8 then
    ShiftExp W8 Lsl (8 - dimindex α) (App (FromTo IntT (WordT W8)) [x1])
    else
    ShiftExp W64 Lsl (64 - dimindex α) (App (FromTo IntT (WordT W64)) [x1]))
    (WORD ((i2w n) : word α)) := by
  intro hw h
  by_cases h8 : dimindex α = 8
  · rw [if_pos h8]
    have hd : dimindex α = dimindex (Fin 8) := by rw [Aux.dimindex_8]; omega
    rw [pack8 _ (by omega)]
    rw [← packI (Nat.le_of_eq hd)]
    simpa [hd,word_lsl] using makeWord8 h
  rw [if_neg h8]
  by_cases h64 : dimindex α = 64
  · rw [if_pos h64]
    have hd : dimindex α = dimindex (Fin 64) := by rw [Aux.dimindex_64]; omega
    rw [pack64 _ (by constructor <;> omega)]
    rw [← packI (Nat.le_of_eq hd)]
    simpa [hd,word_lsl] using makeWord64 h
  rw [if_neg h64]
  split
  · have hd : dimindex α ≤ dimindex (Fin 8) := by rw [Aux.dimindex_8]; omega
    rw [pack8 _ (by omega)]
    rw [← packI hd]
    rw [Aux.dimindex_8]
    exact sh8 Lsl _ (makeWord8 h)
  · have hd : dimindex α ≤ dimindex (Fin 64) := by rw [Aux.dimindex_64]; omega
    rw [pack64 _ (by constructor <;> omega)]
    rw [← packI hd]
    rw [Aux.dimindex_64]
    exact sh64 Lsl _ (makeWord64 h)

/- HOL4: dimindex (:'a) <= 64 ==>
    Eval env x1 (NUM n) ==>
    Eval env
      (if dimindex (:'a) = 8 then
         App (FromTo IntT (WordT W8)) [x1]
       else if dimindex (:'a) = 64 then
         App (FromTo IntT (WordT W64)) [x1]
       else if dimindex (:'a) < 8 then
         ShiftExp W8 Lsl (8 - dimindex (:'a)) (App (FromTo IntT (WordT W8)) [x1])
       else
         ShiftExp W64 Lsl (64 - dimindex (:'a)) (App (FromTo IntT (WordT W64)) [x1]))
      (WORD ((n2w n):'a word)) -/
theorem Eval_n2w (env : sem_env v) (x1 : exp) (n : Nat) :
    dimindex α ≤ 64 →
    Eval env x1 (NUM n) →
    Eval env
    (if dimindex α = 8 then
    App (FromTo IntT (WordT W8)) [x1]
    else if dimindex α = 64 then
    App (FromTo IntT (WordT W64)) [x1]
    else if dimindex α < 8 then
    ShiftExp W8 Lsl (8 - dimindex α) (App (FromTo IntT (WordT W8)) [x1])
    else
    ShiftExp W64 Lsl (64 - dimindex α) (App (FromTo IntT (WordT W64)) [x1]))
    (WORD ((n2w n) : word α)) := by
  intro h g
  have he : (i2w (n : Int) : word α) = n2w n := by
    simp [i2w,show ¬ (n : Int) < 0 by omega,numCast]
  rw [← he]
  exact Eval_i2w _ _ _ h g

/- HOL4: dimindex (:'a) <= 64 /\ dimindex (:'b) <= 64 ==>
    Eval env x1 (WORD (w:'b word)) ==>
    Eval env
      (if (dimindex (:'a) <= 8 <=> dimindex (:'b) <= 8) then
         let w = if dimindex (:'a) <= 8 then W8 else W64 in
           if dimindex (:'b) <= dimindex (:'a) then
             ShiftExp w Lsr (dimindex (:'a) - dimindex (:'b)) x1
           else
             ShiftExp w Lsl (dimindex (:'b) - dimindex (:'a)) x1
       else if dimindex (:'b) <= 8 then
         ShiftExp W64 Lsl (64 - dimindex (:'a))
           (ShiftExp W64 Lsr (8 - dimindex (:'b))
             (App (FromTo IntT (WordT W64)) [App (FromTo (WordT W8) IntT) [x1]]))
       else
         ShiftExp W8 Lsl (8 - dimindex (:'a))
           (App (FromTo IntT (WordT W8)) [App (FromTo (WordT W64) IntT)
              [ShiftExp W64 Lsr (64 - dimindex (:'b)) x1]]))
      (WORD ((w2w w):'a word)) -/
theorem Eval_w2w (env : sem_env v) (x1 : exp) (w : word β) :
    dimindex α ≤ 64 ∧ dimindex β ≤ 64 →
    Eval env x1 (WORD (w : word β)) →
    Eval env
    (if (dimindex α ≤ 8 ↔ dimindex β ≤ 8) then
    let w := if dimindex α ≤ 8 then W8 else W64;
    if dimindex β ≤ dimindex α then
    ShiftExp w Lsr (dimindex α - dimindex β) x1
    else
    ShiftExp w Lsl (dimindex β - dimindex α) x1
    else if dimindex β ≤ 8 then
    ShiftExp W64 Lsl (64 - dimindex α)
    (ShiftExp W64 Lsr (8 - dimindex β)
    (App (FromTo IntT (WordT W64)) [App (FromTo (WordT W8) IntT) [x1]]))
    else
    ShiftExp W8 Lsl (8 - dimindex α)
    (App (FromTo IntT (WordT W8)) [App (FromTo (WordT W64) IntT)
    [ShiftExp W64 Lsr (64 - dimindex β) x1]]))
    (WORD ((w2w w) : word α)) := by
  rintro ⟨ha,hb⟩ h
  by_cases ia : dimindex α ≤ 8 <;> by_cases ib : dimindex β ≤ 8
  · rw [pack8 _ ia]
    rw [pack8 _ ib] at h
    simp only [ia,ib,if_true]
    have hm : dimindex α ≤ dimindex (Fin 8) := by rw [Aux.dimindex_8]; omega
    have hn : dimindex β ≤ dimindex (Fin 8) := by rw [Aux.dimindex_8]; omega
    split
    · rename_i he
      rw [← wordWiden w hm he]
      exact sh8 Lsr _ h
    · rename_i he
      rw [← wordNarrow w hn (Nat.le_of_not_le he)]
      exact sh8 Lsl _ h
  · rw [pack8 _ ia]
    rw [pack64 _ ⟨ib,hb⟩] at h
    simp only [ia,ib,iff_false,not_true,
      if_true,if_false]
    have hx := makeWord8 (i := ↑(w2n _)) (readWord64 (sh64 Lsr (64-dimindex β) h))
    rw [castNat] at hx
    have ht : word_lsl (n2w (w2n (shift64_lookup Lsr (packed (Fin 64) w) (dimindex (Fin 64)-dimindex β))) : word8)
        (dimindex (Fin 8)-dimindex α) = packed (Fin 8) (w2w w : word α) :=
      castDown w (by rw [Aux.dimindex_64]; omega) (by rw [Aux.dimindex_8]; omega)
    rw [← ht,Aux.dimindex_8,Aux.dimindex_64]
    exact sh8 Lsl _ hx
  · rw [pack64 _ ⟨ia,ha⟩]
    rw [pack8 _ ib] at h
    simp only [ia,ib,iff_true,if_true,if_false]
    have hx := makeWord64 (i := ↑(w2n _)) (readWord8 h)
    rw [castNat] at hx
    have ht : word_lsl (word_lsr (n2w (w2n (packed (Fin 8) w)) : word64)
        (dimindex (Fin 8)-dimindex β)) (dimindex (Fin 64)-dimindex α) = packed (Fin 64) (w2w w : word α) :=
      castUp w (by rw [Aux.dimindex_8]; omega) (by rw [Aux.dimindex_8,Aux.dimindex_64]; omega)
        (by rw [Aux.dimindex_64]; omega)
    rw [← ht,Aux.dimindex_8,Aux.dimindex_64]
    exact sh64 Lsl _ (sh64 Lsr _ hx)
  · rw [pack64 _ ⟨ia,ha⟩]
    rw [pack64 _ ⟨ib,hb⟩] at h
    simp only [ia,ib,if_true,if_false]
    have hm : dimindex α ≤ dimindex (Fin 64) := by rw [Aux.dimindex_64]; omega
    have hn : dimindex β ≤ dimindex (Fin 64) := by rw [Aux.dimindex_64]; omega
    split
    · rename_i he
      rw [← wordWiden w hm he]
      exact sh64 Lsr _ h
    · rename_i he
      rw [← wordNarrow w hn (Nat.le_of_not_le he)]
      exact sh64 Lsl _ h

/- HOL4: !n.
      Eval env x1 (WORD (w1:'a word)) ==>
      Eval env (ShiftExp (if dimindex (:'a) <= 8 then W8 else W64) Lsl n x1)
        (WORD (word_lsl w1 n)) -/
theorem Eval_word_lsl (env : sem_env v) (x1 : exp) (w1 : word α) :
    ∀ n,
    Eval env x1 (WORD (w1 : word α)) →
    Eval env (ShiftExp (if dimindex α ≤ 8 then W8 else W64) Lsl n x1)
    (WORD (word_lsl w1 n)) := by
  intro n h
  have hw := wordBound h
  by_cases he : dimindex α ≤ 8
  · have hd : dimindex α ≤ dimindex (Fin 8) := by rw [Aux.dimindex_8]; omega
    rw [pack8 _ (by omega)] at h ⊢
    simp only [if_pos,he]
    rw [← packedLsl hd]
    exact sh8 Lsl _ h
  · have hd : dimindex α ≤ dimindex (Fin 64) := by rw [Aux.dimindex_64]; omega
    rw [pack64 _ (by constructor <;> omega)] at h ⊢
    simp only [he,if_false]
    rw [← packedLsl hd]
    exact sh64 Lsl _ h

/- HOL4: !n.
      Eval env x1 (WORD (w1:'a word)) ==>
      Eval env (let w = (if dimindex (:'a) <= 8 then W8 else W64) in
                let k = (if dimindex (:'a) <= 8 then 8 else 64) - dimindex(:'a) in
                  if dimindex (:'a) = 8 \/ dimindex (:'a) = 64 then
                    ShiftExp w Lsr n x1
                  else
                    ShiftExp w Lsl k (ShiftExp w Lsr (n+k) x1))
        (WORD (word_lsr w1 n)) -/
theorem Eval_word_lsr (env : sem_env v) (x1 : exp) (w1 : word α) :
    ∀ n,
    Eval env x1 (WORD (w1 : word α)) →
    Eval env (let w := (if dimindex α ≤ 8 then W8 else W64);
    let k := (if dimindex α ≤ 8 then 8 else 64) - dimindex α;
    if dimindex α = 8 ∨ dimindex α = 64 then
    ShiftExp w Lsr n x1
    else
    ShiftExp w Lsl k (ShiftExp w Lsr (n+k) x1))
    (WORD (word_lsr w1 n)) := by
  intro n h
  have hw := wordBound h
  by_cases he : dimindex α ≤ 8
  · have hd : dimindex α ≤ dimindex (Fin 8) := by rw [Aux.dimindex_8]; omega
    rw [pack8 _ (by omega)] at h ⊢
    simp only [if_pos,he]
    rw [← packedLsr hd]
    rw [Aux.dimindex_8]
    split
    · have hk : 8 - dimindex α = 0 := by omega
      rw [hk]
      simpa [word_lsl,shift8_lookup] using sh8 Lsr n h
    · exact sh8 Lsl _ (sh8 Lsr _ h)
  · have hd : dimindex α ≤ dimindex (Fin 64) := by rw [Aux.dimindex_64]; omega
    rw [pack64 _ (by constructor <;> omega)] at h ⊢
    simp only [he,if_false]
    rw [← packedLsr hd]
    rw [Aux.dimindex_64]
    split
    · have hk : 64 - dimindex α = 0 := by omega
      rw [hk]
      simpa [word_lsl,shift64_lookup] using sh64 Lsr n h
    · exact sh64 Lsl _ (sh64 Lsr _ h)

/- HOL4: !n.
      Eval env x1 (WORD (w1:'a word)) ==>
      Eval env (let w = (if dimindex (:'a) <= 8 then W8 else W64) in
                let k = (if dimindex (:'a) <= 8 then 8 else 64) - dimindex(:'a) in
                  if dimindex (:'a) = 8 \/ dimindex (:'a) = 64 then
                    ShiftExp w Asr n x1
                  else
                    ShiftExp w Lsl k (ShiftExp w Asr (n+k) x1))
        (WORD (word_asr w1 n)) -/
theorem Eval_word_asr (env : sem_env v) (x1 : exp) (w1 : word α) :
    ∀ n,
    Eval env x1 (WORD (w1 : word α)) →
    Eval env (let w := (if dimindex α ≤ 8 then W8 else W64);
    let k := (if dimindex α ≤ 8 then 8 else 64) - dimindex α;
    if dimindex α = 8 ∨ dimindex α = 64 then
    ShiftExp w Asr n x1
    else
    ShiftExp w Lsl k (ShiftExp w Asr (n+k) x1))
    (WORD (word_asr w1 n)) := by
  intro n h
  have hw := wordBound h
  by_cases he : dimindex α ≤ 8
  · have hd : dimindex α ≤ dimindex (Fin 8) := by rw [Aux.dimindex_8]; omega
    rw [pack8 _ (by omega)] at h ⊢
    simp only [if_pos,he]
    rw [← packedAsr hd]
    rw [Aux.dimindex_8]
    split
    · have hk : 8 - dimindex α = 0 := by omega
      rw [hk]
      simpa [word_lsl,shift8_lookup] using sh8 Asr n h
    · exact sh8 Lsl _ (sh8 Asr _ h)
  · have hd : dimindex α ≤ dimindex (Fin 64) := by rw [Aux.dimindex_64]; omega
    rw [pack64 _ (by constructor <;> omega)] at h ⊢
    simp only [he,if_false]
    rw [← packedAsr hd]
    rw [Aux.dimindex_64]
    split
    · have hk : 64 - dimindex α = 0 := by omega
      rw [hk]
      simpa [word_lsl,shift64_lookup] using sh64 Asr n h
    · exact sh64 Lsl _ (sh64 Asr _ h)

/- HOL4: !n.
      Eval env x1 (WORD (w1:'a word)) ==>
      (dimindex (:'a) <> 8 ==> dimindex (:'a) = 64) ==>
      Eval env (ShiftExp (if dimindex (:'a) <= 8 then W8 else W64) Ror n x1)
        (WORD (word_ror w1 n)) -/
theorem Eval_word_ror (env : sem_env v) (x1 : exp) (w1 : word α) :
    ∀ n,
    Eval env x1 (WORD (w1 : word α)) →
    (dimindex α ≠ 8 → dimindex α = 64) →
    Eval env (ShiftExp (if dimindex α ≤ 8 then W8 else W64) Ror n x1)
    (WORD (word_ror w1 n)) := by
  intro n h hn
  have hw := wordBound h
  by_cases he : dimindex α ≤ 8
  · have hd : dimindex α = dimindex (Fin 8) := by rw [Aux.dimindex_8]; grind
    rw [pack8 _ (by omega)] at h ⊢
    simp only [if_pos,he]
    rw [← packedRor hd]
    exact sh8 Ror _ h
  · have hd : dimindex α = dimindex (Fin 64) := by rw [Aux.dimindex_64]; grind
    rw [pack64 _ (by constructor <;> omega)] at h ⊢
    simp only [he,if_false]
    rw [← packedRor hd]
    exact sh64 Ror _ h

/- HOL4: dimindex (:'a) <= 8 ==>
  WORD (w:'a word) = WORD ((w2w w << (8 - dimindex (:'a))):word8) -/
theorem WORD_word8 (w : word α) :
    dimindex α ≤ 8 →
    WORD w = WORD (word_lsl (w2w w : word8) (8 - dimindex α)) := by
  intro h
  funext x
  apply propext
  rw [word8Eq]
  simp [WORD, WORD_v,h,show dimindex α ≤ 64 by omega,word_lsl]

/- HOL4: ~(dimindex (:'a) <= 8) /\ dimindex (:'a) <= 64 ==>
  WORD (w:'a word) = WORD ((w2w w << (64 - dimindex (:'a))):word64) -/
theorem WORD_word64 (w : word α) :
    ¬(dimindex α ≤ 8) ∧ dimindex α ≤ 64 →
    WORD w = WORD (word_lsl (w2w w : word64) (64 - dimindex α)) := by
  rintro ⟨h,g⟩
  funext x
  apply propext
  rw [word64Eq]
  simp [WORD, WORD_v,h,g,word_lsl]

/- HOL4: dimindex (:'a) <= 8 ==> Eval env x (WORD (w:'a word)) ==>
  Eval env x (WORD ((w2w w << (8 - dimindex (:'a))):word8)) -/
theorem Eval_WORD8_to (env : sem_env v) (x : exp) (w : word α) :
    dimindex α ≤ 8 → Eval env x (WORD w) →
    Eval env x (WORD (word_lsl (w2w w : word8) (8 - dimindex α))) := by
  intro h; rw [WORD_word8 w h]; exact id

/- HOL4: dimindex (:'a) <= 8 /\
  Eval env x (WORD ((w2w w << (8 - dimindex (:'a))):word8)) ==>
  Eval env x (WORD (w:'a word)) -/
theorem Eval_WORD8_from (env : sem_env v) (x : exp) (w : word α) :
    dimindex α ≤ 8 ∧
    Eval env x (WORD (word_lsl (w2w w : word8) (8 - dimindex α))) →
    Eval env x (WORD w) := by
  rintro ⟨h,g⟩; rwa [WORD_word8 w h]

/- HOL4: ~(dimindex (:'a) <= 8) ==> dimindex (:'a) <= 64 ==>
  Eval env x (WORD (w:'a word)) ==>
  Eval env x (WORD ((w2w w << (64 - dimindex (:'a))):word64)) -/
theorem Eval_WORD64_to (env : sem_env v) (x : exp) (w : word α) :
    ¬(dimindex α ≤ 8) → dimindex α ≤ 64 →
    Eval env x (WORD w) →
    Eval env x (WORD (word_lsl (w2w w : word64) (64 - dimindex α))) := by
  intro h g; rw [WORD_word64 w ⟨h,g⟩]; exact id

/- HOL4: ~(dimindex (:'a) <= 8) /\ dimindex (:'a) <= 64 /\
  Eval env x (WORD ((w2w w << (64 - dimindex (:'a))):word64)) ==>
  Eval env x (WORD (w:'a word)) -/
theorem Eval_WORD64_from (env : sem_env v) (x : exp) (w : word α) :
    ¬(dimindex α ≤ 8) ∧ dimindex α ≤ 64 ∧
    Eval env x (WORD (word_lsl (w2w w : word64) (64 - dimindex α))) →
    Eval env x (WORD w) := by
  rintro ⟨h,g,f⟩; rwa [WORD_word64 w ⟨h,g⟩]

/- HOL4: Eval env x (WORD (w:'a word)) ==> dimindex (:'a) <= 64 -/
theorem WORD_dimindex (env : sem_env v) (x : exp) (w : word α) :
    Eval env x (WORD w) → dimindex α ≤ 64 := by
  intro h
  obtain ⟨_,_,_,_,hw⟩ := h [] (fun _ _ => False)
  exact hw.1

/- HOL4: Eval env x (WORD (w:word8)) ==>
  Eval env (App (Arith (Shift sh) (WordT W8)) [x; Lit (Word8 (shift_count8 sh n))])
    (WORD (shift8_lookup sh w n)) -/
theorem Eval_ShiftExp8 (env : sem_env v) (x : exp) (sh : shift) (n : Nat) (w : word8) :
    Eval env x (WORD (w:word8)) →
    Eval env (App (Arith (Shift sh) (WordT W8)) [x, Lit (Word8 (shift_count8 sh n))])
    (WORD (shift8_lookup sh w n)) := by
  intro h
  exact Eval_word_shift8 env _ _ sh n w ⟨h,litEval ((word8Eq _ _).mpr rfl)⟩

/- HOL4: Eval env x (WORD (w:word64)) ==>
  Eval env (App (Arith (Shift sh) (WordT W64)) [x; Lit (Word64 (shift_count64 sh n))])
    (WORD (shift64_lookup sh w n)) -/
theorem Eval_ShiftExp64 (env : sem_env v) (x : exp) (sh : shift) (n : Nat) (w : word64) :
    Eval env x (WORD (w:word64)) →
    Eval env (App (Arith (Shift sh) (WordT W64)) [x, Lit (Word64 (shift_count64 sh n))])
    (WORD (shift64_lookup sh w n)) := by
  intro h
  exact Eval_word_shift64 env _ _ sh n w ⟨h,litEval ((word64Eq _ _).mpr rfl)⟩

/- HOL4: Eval env x1 (WORD (w1:word8)) /\ Eval env x2 (WORD (w2:word8)) ==>
  Eval env (App (Arith (Shift sh) (WordT W8)) [x1; x2])
    (WORD (shift8_lookup sh w1 (w2n w2))) -/
theorem Eval_var_shift8 (env : sem_env v) (x1 x2 : exp) (sh : shift) (w1 w2 : word8) :
    Eval env x1 (WORD (w1:word8)) ∧ Eval env x2 (WORD (w2:word8)) →
    Eval env (App (Arith (Shift sh) (WordT W8)) [x1, x2])
    (WORD (shift8_lookup sh w1 (w2n w2))) := by
  rintro ⟨h,g⟩
  apply binary h g (by simp [Regular])
  simp only [word8Eq]
  rintro _ _ rfl rfl
  refine ⟨_,(word8Eq _ _).mpr rfl,?_⟩
  intro r f
  simp [arithApp,check_type,EVERY,do_arith,MAP,the_Litv_Word8]

/- HOL4: Eval env x1 (WORD (w1:word64)) /\ Eval env x2 (WORD (w2:word64)) ==>
  Eval env (App (Arith (Shift sh) (WordT W64)) [x1; x2])
    (WORD (shift64_lookup sh w1 (w2n w2))) -/
theorem Eval_var_shift64 (env : sem_env v) (x1 x2 : exp) (sh : shift) (w1 w2 : word64) :
    Eval env x1 (WORD (w1:word64)) ∧ Eval env x2 (WORD (w2:word64)) →
    Eval env (App (Arith (Shift sh) (WordT W64)) [x1, x2])
    (WORD (shift64_lookup sh w1 (w2n w2))) := by
  rintro ⟨h,g⟩
  apply binary h g (by simp [Regular])
  simp only [word64Eq]
  rintro _ _ rfl rfl
  refine ⟨_,(word64Eq _ _).mpr rfl,?_⟩
  intro r f
  simp [arithApp,check_type,EVERY,do_arith,MAP,the_Litv_Word64]

/- HOL4: Eval env e (WORD a) /\ a = b ==> Eval env e (WORD b) -/
theorem Eval_WORD_eq (env : sem_env v) (e : exp) (a b : word α) :
    Eval env e (WORD a) ∧ a = b → Eval env e (WORD b) := by
  rintro ⟨h,rfl⟩; exact h

/- HOL4: dimindex (:'a) <= dimindex (:'b) ==>
  w2w (w1:'a word) << (dimindex (:'b) - dimindex (:'a)) << n =
  (w2w (w1 << n) << (dimindex (:'b) - dimindex (:'a))):'b word -/
theorem w2w_lsl_bv_lemma (w1 : word α) (n : Nat) :
    dimindex α ≤ dimindex β →
    word_lsl (word_lsl (w2w w1 : word β) (dimindex β - dimindex α)) n =
    word_lsl (w2w (word_lsl w1 n) : word β) (dimindex β - dimindex α) := by
  intro h
  exact alignLsl h w1 n

/- HOL4: dimindex (:'a) <= dimindex (:'b) ==>
  w2w (w1:'a word) << (dimindex (:'b) - dimindex (:'a)) >>> n
    [HOL4 proof text removed]
  (w2w (w1 >>> n) << (dimindex (:'b) - dimindex (:'a))):'b word -/
theorem w2w_lsr_bv_lemma (w1 : word α) (n : Nat) :
    dimindex α ≤ dimindex β →
    word_lsl (word_lsr (word_lsr (word_lsl (w2w w1 : word β) (dimindex β - dimindex α)) n) (dimindex β - dimindex α)) (dimindex β - dimindex α) =
    word_lsl (w2w (word_lsr w1 n) : word β) (dimindex β - dimindex α) := by
  intro h
  exact alignLsr h w1 n

/- HOL4: dimindex (:'a) <= dimindex (:'b) ==>
  w2w (w1:'a word) << (dimindex (:'b) - dimindex (:'a)) >> n
    [HOL4 proof text removed]
  (w2w (w1 >> n) << (dimindex (:'b) - dimindex (:'a))):'b word -/
theorem w2w_asr_bv_lemma (w1 : word α) (n : Nat) :
    dimindex α ≤ dimindex β →
    word_lsl (word_lsr (word_asr (word_lsl (w2w w1 : word β) (dimindex β - dimindex α)) n) (dimindex β - dimindex α)) (dimindex β - dimindex α) =
    word_lsl (w2w (word_asr w1 n) : word β) (dimindex β - dimindex α) := by
  intro h
  exact alignAsr h (Aux.dimindex_pos α) w1 n

/- HOL4: dimindex (:'a) <= dimindex (:'b) ==>
  w2n ((w2w (w:'a word) << (dimindex (:'b) - dimindex (:'a)) >>>
        (dimindex (:'b) - dimindex (:'a))):'b word) = w2n w -/
theorem w2n_shift_count_lemma (w : word α) :
    dimindex α ≤ dimindex β →
    w2n (word_lsr (word_lsl (w2w w : word β) (dimindex β - dimindex α)) (dimindex β - dimindex α)) = w2n w := by
  intro h
  exact unalign h w

/- HOL4: dimindex (:'a) = dimindex (:'b) ==>
  w2n ((w2w (w:'a word) << (dimindex (:'b) - dimindex (:'a))):'b word) = w2n w -/
theorem w2n_shift_count_eq_lemma (w : word α) :
    dimindex α = dimindex β →
    w2n (word_lsl (w2w w : word β) (dimindex β - dimindex α)) = w2n w := by
  intro h
  have g := w2n_shift_count_lemma (β := β) w (Nat.le_of_eq h)
  simpa [word_lsr,h] using g

/- HOL4: Eval env x1 (WORD (w1:'a word)) ==>
  Eval env x2 (WORD (w2:'a word)) ==>
  Eval env (let w = (if dimindex (:'a) <= 8 then W8 else W64) in
            let k = (if dimindex (:'a) <= 8 then 8 else 64) - dimindex(:'a) in
              if dimindex (:'a) = 8 \/ dimindex (:'a) = 64 then
                App (Arith (Shift Lsl) (WordT w)) [x1; x2]
              else
                App (Arith (Shift Lsl) (WordT w)) [x1; ShiftExp w Lsr k x2])
    (WORD (word_lsl_bv w1 w2)) -/
theorem Eval_word_lsl_bv (env : sem_env v) (x1 x2 : exp) (w1 w2 : word α) :
    Eval env x1 (WORD (w1 : word α)) →
    Eval env x2 (WORD (w2 : word α)) →
    Eval env (let w := (if dimindex α ≤ 8 then W8 else W64);
    let k := (if dimindex α ≤ 8 then 8 else 64) - dimindex α;
    if dimindex α = 8 ∨ dimindex α = 64 then
    App (Arith (Shift Lsl) (WordT w)) [x1, x2]
    else
    App (Arith (Shift Lsl) (WordT w)) [x1, ShiftExp w Lsr k x2])
    (WORD (word_lsl_bv w1 w2)) := by
  intro h g
  have hw := wordBound h
  by_cases he : dimindex α ≤ 8
  · have hd : dimindex α ≤ dimindex (Fin 8) := by rw [Aux.dimindex_8]; omega
    rw [pack8 _ (by omega)] at h g ⊢
    simp only [he,if_true,word_lsl_bv]
    split
    · have hd' : dimindex α = dimindex (Fin 8) := by rw [Aux.dimindex_8]; omega
      have hx := Eval_var_shift8 _ _ _ Lsl _ _ ⟨h,g⟩
      rw [show w2n (packed (Fin 8) w2) = w2n w2 from w2n_shift_count_eq_lemma w2 hd'] at hx
      have hz := packedLsl hd w1 (w2n w2)
      simp only [word_lsl] at hz
      rw [← hz]
      exact hx
    · have hh := sh8 Lsr (dimindex (Fin 8) - dimindex α) g
      have hx := Eval_var_shift8 _ _ _ Lsl _ _ ⟨h,hh⟩
      rw [show w2n (shift8_lookup Lsr (packed (Fin 8) w2) (dimindex (Fin 8) - dimindex α)) =
        w2n w2 from unpackNat w2 hd] at hx
      rw [Aux.dimindex_8] at hx
      rw [← packedLsl hd]
      exact hx
  · have hd : dimindex α ≤ dimindex (Fin 64) := by rw [Aux.dimindex_64]; omega
    rw [pack64 _ (by constructor <;> omega)] at h g ⊢
    simp only [he,if_false,word_lsl_bv]
    split
    · have hd' : dimindex α = dimindex (Fin 64) := by rw [Aux.dimindex_64]; omega
      have hx := Eval_var_shift64 _ _ _ Lsl _ _ ⟨h,g⟩
      rw [show w2n (packed (Fin 64) w2) = w2n w2 from w2n_shift_count_eq_lemma w2 hd'] at hx
      have hz := packedLsl hd w1 (w2n w2)
      simp only [word_lsl] at hz
      rw [← hz]
      exact hx
    · have hh := sh64 Lsr (dimindex (Fin 64) - dimindex α) g
      have hx := Eval_var_shift64 _ _ _ Lsl _ _ ⟨h,hh⟩
      rw [show w2n (shift64_lookup Lsr (packed (Fin 64) w2) (dimindex (Fin 64) - dimindex α)) =
        w2n w2 from unpackNat w2 hd] at hx
      rw [Aux.dimindex_64] at hx
      rw [← packedLsl hd]
      exact hx

/- HOL4: Eval env x1 (WORD (w1:'a word)) ==>
  Eval env x2 (WORD (w2:'a word)) ==>
  Eval env (let w = (if dimindex (:'a) <= 8 then W8 else W64) in
            let k = (if dimindex (:'a) <= 8 then 8 else 64) - dimindex(:'a) in
              if dimindex (:'a) = 8 \/ dimindex (:'a) = 64 then
                App (Arith (Shift Lsr) (WordT w)) [x1; x2]
              else
                ShiftExp w Lsl k (ShiftExp w Lsr k
                  (App (Arith (Shift Lsr) (WordT w)) [x1; ShiftExp w Lsr k x2])))
    (WORD (word_lsr_bv w1 w2)) -/
theorem Eval_word_lsr_bv (env : sem_env v) (x1 x2 : exp) (w1 w2 : word α) :
    Eval env x1 (WORD (w1 : word α)) →
    Eval env x2 (WORD (w2 : word α)) →
    Eval env (let w := (if dimindex α ≤ 8 then W8 else W64);
    let k := (if dimindex α ≤ 8 then 8 else 64) - dimindex α;
    if dimindex α = 8 ∨ dimindex α = 64 then
    App (Arith (Shift Lsr) (WordT w)) [x1, x2]
    else
    ShiftExp w Lsl k (ShiftExp w Lsr k
    (App (Arith (Shift Lsr) (WordT w)) [x1, ShiftExp w Lsr k x2])))
    (WORD (word_lsr_bv w1 w2)) := by
  intro h g
  have hw := wordBound h
  by_cases he : dimindex α ≤ 8
  · have hd : dimindex α ≤ dimindex (Fin 8) := by rw [Aux.dimindex_8]; omega
    rw [pack8 _ (by omega)] at h g ⊢
    simp only [he,if_true,word_lsr_bv]
    split
    · have hd' : dimindex α = dimindex (Fin 8) := by rw [Aux.dimindex_8]; omega
      have hx := Eval_var_shift8 _ _ _ Lsr _ _ ⟨h,g⟩
      rw [show w2n (packed (Fin 8) w2) = w2n w2 from w2n_shift_count_eq_lemma w2 hd'] at hx
      have hz := packedLsr hd w1 (w2n w2)
      simp only [← hd',Nat.sub_self,Nat.add_zero,word_lsl,BitVec.shiftLeft_zero] at hz
      rw [← hz]
      exact hx
    · have hh := sh8 Lsr (dimindex (Fin 8) - dimindex α) g
      have hx := Eval_var_shift8 _ _ _ Lsr _ _ ⟨h,hh⟩
      rw [show w2n (shift8_lookup Lsr (packed (Fin 8) w2) (dimindex (Fin 8) - dimindex α)) =
        w2n w2 from unpackNat w2 hd] at hx
      rw [Aux.dimindex_8] at hx
      have hz := w2w_lsr_bv_lemma w1 (w2n w2) hd
      change _ = packed (Fin 8) _ at hz
      unfold packed at hx
      rw [← hz, Aux.dimindex_8]
      rw [Aux.dimindex_8] at hx
      exact sh8 Lsl _ (sh8 Lsr _ hx)
  · have hd : dimindex α ≤ dimindex (Fin 64) := by rw [Aux.dimindex_64]; omega
    rw [pack64 _ (by constructor <;> omega)] at h g ⊢
    simp only [he,if_false,word_lsr_bv]
    split
    · have hd' : dimindex α = dimindex (Fin 64) := by rw [Aux.dimindex_64]; omega
      have hx := Eval_var_shift64 _ _ _ Lsr _ _ ⟨h,g⟩
      rw [show w2n (packed (Fin 64) w2) = w2n w2 from w2n_shift_count_eq_lemma w2 hd'] at hx
      have hz := packedLsr hd w1 (w2n w2)
      simp only [← hd',Nat.sub_self,Nat.add_zero,word_lsl,BitVec.shiftLeft_zero] at hz
      rw [← hz]
      exact hx
    · have hh := sh64 Lsr (dimindex (Fin 64) - dimindex α) g
      have hx := Eval_var_shift64 _ _ _ Lsr _ _ ⟨h,hh⟩
      rw [show w2n (shift64_lookup Lsr (packed (Fin 64) w2) (dimindex (Fin 64) - dimindex α)) =
        w2n w2 from unpackNat w2 hd] at hx
      rw [Aux.dimindex_64] at hx
      have hz := w2w_lsr_bv_lemma w1 (w2n w2) hd
      change _ = packed (Fin 64) _ at hz
      unfold packed at hx
      rw [← hz, Aux.dimindex_64]
      rw [Aux.dimindex_64] at hx
      exact sh64 Lsl _ (sh64 Lsr _ hx)

/- HOL4: Eval env x1 (WORD (w1:'a word)) ==>
  Eval env x2 (WORD (w2:'a word)) ==>
  Eval env (let w = (if dimindex (:'a) <= 8 then W8 else W64) in
            let k = (if dimindex (:'a) <= 8 then 8 else 64) - dimindex(:'a) in
              if dimindex (:'a) = 8 \/ dimindex (:'a) = 64 then
                App (Arith (Shift Asr) (WordT w)) [x1; x2]
              else
                ShiftExp w Lsl k (ShiftExp w Lsr k
                  (App (Arith (Shift Asr) (WordT w)) [x1; ShiftExp w Lsr k x2])))
    (WORD (word_asr_bv w1 w2)) -/
theorem Eval_word_asr_bv (env : sem_env v) (x1 x2 : exp) (w1 w2 : word α) :
    Eval env x1 (WORD (w1 : word α)) →
    Eval env x2 (WORD (w2 : word α)) →
    Eval env (let w := (if dimindex α ≤ 8 then W8 else W64);
    let k := (if dimindex α ≤ 8 then 8 else 64) - dimindex α;
    if dimindex α = 8 ∨ dimindex α = 64 then
    App (Arith (Shift Asr) (WordT w)) [x1, x2]
    else
    ShiftExp w Lsl k (ShiftExp w Lsr k
    (App (Arith (Shift Asr) (WordT w)) [x1, ShiftExp w Lsr k x2])))
    (WORD (word_asr_bv w1 w2)) := by
  intro h g
  have hw := wordBound h
  by_cases he : dimindex α ≤ 8
  · have hd : dimindex α ≤ dimindex (Fin 8) := by rw [Aux.dimindex_8]; omega
    rw [pack8 _ (by omega)] at h g ⊢
    simp only [he,if_true,word_asr_bv]
    split
    · have hd' : dimindex α = dimindex (Fin 8) := by rw [Aux.dimindex_8]; omega
      have hx := Eval_var_shift8 _ _ _ Asr _ _ ⟨h,g⟩
      rw [show w2n (packed (Fin 8) w2) = w2n w2 from w2n_shift_count_eq_lemma w2 hd'] at hx
      have hz := packedAsr hd w1 (w2n w2)
      simp only [← hd',Nat.sub_self,Nat.add_zero,word_lsl,BitVec.shiftLeft_zero] at hz
      rw [← hz]
      exact hx
    · have hh := sh8 Lsr (dimindex (Fin 8) - dimindex α) g
      have hx := Eval_var_shift8 _ _ _ Asr _ _ ⟨h,hh⟩
      rw [show w2n (shift8_lookup Lsr (packed (Fin 8) w2) (dimindex (Fin 8) - dimindex α)) =
        w2n w2 from unpackNat w2 hd] at hx
      rw [Aux.dimindex_8] at hx
      have hz := w2w_asr_bv_lemma w1 (w2n w2) hd
      change _ = packed (Fin 8) _ at hz
      unfold packed at hx
      rw [← hz, Aux.dimindex_8]
      rw [Aux.dimindex_8] at hx
      exact sh8 Lsl _ (sh8 Lsr _ hx)
  · have hd : dimindex α ≤ dimindex (Fin 64) := by rw [Aux.dimindex_64]; omega
    rw [pack64 _ (by constructor <;> omega)] at h g ⊢
    simp only [he,if_false,word_asr_bv]
    split
    · have hd' : dimindex α = dimindex (Fin 64) := by rw [Aux.dimindex_64]; omega
      have hx := Eval_var_shift64 _ _ _ Asr _ _ ⟨h,g⟩
      rw [show w2n (packed (Fin 64) w2) = w2n w2 from w2n_shift_count_eq_lemma w2 hd'] at hx
      have hz := packedAsr hd w1 (w2n w2)
      simp only [← hd',Nat.sub_self,Nat.add_zero,word_lsl,BitVec.shiftLeft_zero] at hz
      rw [← hz]
      exact hx
    · have hh := sh64 Lsr (dimindex (Fin 64) - dimindex α) g
      have hx := Eval_var_shift64 _ _ _ Asr _ _ ⟨h,hh⟩
      rw [show w2n (shift64_lookup Lsr (packed (Fin 64) w2) (dimindex (Fin 64) - dimindex α)) =
        w2n w2 from unpackNat w2 hd] at hx
      rw [Aux.dimindex_64] at hx
      have hz := w2w_asr_bv_lemma w1 (w2n w2) hd
      change _ = packed (Fin 64) _ at hz
      unfold packed at hx
      rw [← hz, Aux.dimindex_64]
      rw [Aux.dimindex_64] at hx
      exact sh64 Lsl _ (sh64 Lsr _ hx)

/- HOL4: Eval env x1 (WORD (w1:'a word)) ==>
  Eval env x2 (WORD (w2:'a word)) ==>
  (dimindex (:'a) = 8 \/ dimindex (:'a) = 64) ==>
  Eval env
    (App (Arith (Shift Ror) (if dimindex (:'a) <= 8 then WordT W8 else WordT W64))
       [x1; x2])
    (WORD (word_ror_bv w1 w2)) -/
theorem Eval_word_ror_bv (env : sem_env v) (x1 x2 : exp) (w1 w2 : word α) :
    Eval env x1 (WORD (w1 : word α)) →
    Eval env x2 (WORD (w2 : word α)) →
    (dimindex α = 8 ∨ dimindex α = 64) →
    Eval env
    (App (Arith (Shift Ror) (if dimindex α ≤ 8 then WordT W8 else WordT W64))
    [x1, x2])
    (WORD (word_ror_bv w1 w2)) := by
  intro h g hn
  have hw := wordBound h
  by_cases he : dimindex α ≤ 8
  · have hd : dimindex α ≤ dimindex (Fin 8) := by rw [Aux.dimindex_8]; omega
    rw [pack8 _ (by omega)] at h g ⊢
    simp only [he,if_true,word_ror_bv]
    have hd' : dimindex α = dimindex (Fin 8) := by rw [Aux.dimindex_8]; omega
    have hx := Eval_var_shift8 _ _ _ Ror _ _ ⟨h,g⟩
    rw [show w2n (packed (Fin 8) w2) = w2n w2 from w2n_shift_count_eq_lemma w2 hd'] at hx
    have hz := packedRor hd' w1 (w2n w2)
    rw [← hz]
    exact hx
  · have hd : dimindex α ≤ dimindex (Fin 64) := by rw [Aux.dimindex_64]; omega
    rw [pack64 _ (by constructor <;> omega)] at h g ⊢
    simp only [he,if_false,word_ror_bv]
    have hd' : dimindex α = dimindex (Fin 64) := by rw [Aux.dimindex_64]; omega
    have hx := Eval_var_shift64 _ _ _ Ror _ _ ⟨h,g⟩
    rw [show w2n (packed (Fin 64) w2) = w2n w2 from w2n_shift_count_eq_lemma w2 hd'] at hx
    have hz := packedRor hd' w1 (w2n w2)
    rw [← hz]
    exact hx

/- HOL4: ∀f1 f2 f3.
    Eval env x2 (FLOAT64 f2) ⇒
    Eval env x3 (FLOAT64 f3) ⇒
    Eval env x1 (FLOAT64 f1) ⇒
    Eval env
         (App (Arith FMA Float64T) [x1; x2; x3])
         (FLOAT64 (float64_fma f2 f3 f1)) -/
theorem Eval_FLOAT_FMA (env : sem_env v) (x1 x2 : exp) (x3 : exp) :
    ∀ f1 f2 f3,
    Eval env x2 (FLOAT64 f2) →
    Eval env x3 (FLOAT64 f3) →
    Eval env x1 (FLOAT64 f1) →
    Eval env (App (Arith FMA Float64T) [x1, x2, x3]) (FLOAT64 (float64_fma f2 f3 f1)) := by
  intro f1 f2 f3 g k h
  apply ternary h g k (by simp [Regular])
  rintro _ _ _ rfl rfl rfl
  refine ⟨_,rfl,?_⟩
  intro rs f
  rw [arithApp]
  simp [do_arith,EVERY,MAP,float64_fma,float64_fix_NaN,fp64_mul_add,floatRound,check_type,the_Litv_Float64,bitsRound]

/- HOL4: float64_add f1 f2 = float64_fix_NaN (SND (float_add roundTiesToEven f1 f2)) -/
theorem float64_add_thm (f1 f2 : F64) :
    float64_add f1 f2 = float64_fix_NaN (Prod.snd (float_add roundTiesToEven f1 f2)) := by
  simp [float64_add,lift_fp_bop,fp_bop_comp,float64_fix_NaN,fp64_add,floatRound]

/- HOL4: float64_sub f1 f2 = float64_fix_NaN (SND (float_sub roundTiesToEven f1 f2)) -/
theorem float64_sub_thm (f1 f2 : F64) :
    float64_sub f1 f2 = float64_fix_NaN (Prod.snd (float_sub roundTiesToEven f1 f2)) := by
  simp [float64_sub,lift_fp_bop,fp_bop_comp,float64_fix_NaN,fp64_sub,floatRound]

/- HOL4: float64_mul f1 f2 = float64_fix_NaN (SND (float_mul roundTiesToEven f1 f2)) -/
theorem float64_mul_thm (f1 f2 : F64) :
    float64_mul f1 f2 = float64_fix_NaN (Prod.snd (float_mul roundTiesToEven f1 f2)) := by
  simp [float64_mul,lift_fp_bop,fp_bop_comp,float64_fix_NaN,fp64_mul,floatRound]

/- HOL4: float64_div f1 f2 = float64_fix_NaN (SND (float_div roundTiesToEven f1 f2)) -/
theorem float64_div_thm (f1 f2 : F64) :
    float64_div f1 f2 = float64_fix_NaN (Prod.snd (float_div roundTiesToEven f1 f2)) := by
  simp [float64_div,lift_fp_bop,fp_bop_comp,float64_fix_NaN,fp64_div,floatRound]

/- HOL4: ∀f1 f2.
    Eval env x1 (FLOAT64 f1) ⇒
    Eval env x2 (FLOAT64 f2) ⇒
    Eval env (App (Arith Add Float64T) [x1; x2]) (FLOAT64 (float64_add f1 f2)) -/
theorem Eval_FLOAT_ADD (env : sem_env v) (x1 x2 : exp) :
    ∀ f1 f2,
    Eval env x1 (FLOAT64 f1) →
    Eval env x2 (FLOAT64 f2) →
    Eval env (App (Arith ast.Add Float64T) [x1, x2]) (FLOAT64 (float64_add f1 f2)) := by
  intro f1 f2 h g
  apply binary h g (by simp [Regular])
  rintro _ _ rfl rfl
  refine ⟨_,rfl,?_⟩
  intro rs f
  rw [arithApp]
  simp [do_arith,EVERY,MAP,float64_add,lift_fp_bop,fp_bop_comp,check_type,the_Litv_Float64,bitsRound]

/- HOL4: ∀f1 f2.
    Eval env x1 (FLOAT64 f1) ⇒
    Eval env x2 (FLOAT64 f2) ⇒
    Eval env (App (Arith Sub Float64T) [x1; x2]) (FLOAT64 (float64_sub f1 f2)) -/
theorem Eval_FLOAT_SUB (env : sem_env v) (x1 x2 : exp) :
    ∀ f1 f2,
    Eval env x1 (FLOAT64 f1) →
    Eval env x2 (FLOAT64 f2) →
    Eval env (App (Arith ast.Sub Float64T) [x1, x2]) (FLOAT64 (float64_sub f1 f2)) := by
  intro f1 f2 h g
  apply binary h g (by simp [Regular])
  rintro _ _ rfl rfl
  refine ⟨_,rfl,?_⟩
  intro rs f
  rw [arithApp]
  simp [do_arith,EVERY,MAP,float64_sub,lift_fp_bop,fp_bop_comp,check_type,the_Litv_Float64,bitsRound]

/- HOL4: ∀f1 f2.
    Eval env x1 (FLOAT64 f1) ⇒
    Eval env x2 (FLOAT64 f2) ⇒
    Eval env (App (Arith Mul Float64T) [x1; x2]) (FLOAT64 (float64_mul f1 f2)) -/
theorem Eval_FLOAT_MULT (env : sem_env v) (x1 x2 : exp) :
    ∀ f1 f2,
    Eval env x1 (FLOAT64 f1) →
    Eval env x2 (FLOAT64 f2) →
    Eval env (App (Arith ast.Mul Float64T) [x1, x2]) (FLOAT64 (float64_mul f1 f2)) := by
  intro f1 f2 h g
  apply binary h g (by simp [Regular])
  rintro _ _ rfl rfl
  refine ⟨_,rfl,?_⟩
  intro rs f
  rw [arithApp]
  simp [do_arith,EVERY,MAP,float64_mul,lift_fp_bop,fp_bop_comp,check_type,the_Litv_Float64,bitsRound]

/- HOL4: ∀f1 f2.
    Eval env x1 (FLOAT64 f1) ⇒
    Eval env x2 (FLOAT64 f2) ⇒
    Eval env (App (Arith (Div RoundDown) Float64T) [x1; x2]) (FLOAT64 (float64_div f1 f2)) -/
theorem Eval_FLOAT_DIV (env : sem_env v) (x1 x2 : exp) :
    ∀ f1 f2,
    Eval env x1 (FLOAT64 f1) →
    Eval env x2 (FLOAT64 f2) →
    Eval env (App (Arith (ast.Div RoundDown) Float64T) [x1, x2]) (FLOAT64 (float64_div f1 f2)) := by
  intro f1 f2 h g
  apply binary h g (by simp [Regular])
  rintro _ _ rfl rfl
  refine ⟨_,rfl,?_⟩
  intro rs f
  rw [arithApp]
  simp [do_arith,EVERY,MAP,float64_div,lift_fp_bop,fp_bop_comp,check_type,the_Litv_Float64,bitsRound]

/- HOL4: float64_less f1 f2 = float_less_than f1 f2 -/
theorem float64_less_thm (f1 f2 : F64) :
    float64_less f1 f2 ↔ float_less_than f1 f2 := by
  simp [float64_less,lift_fp_cmp,fp_cmp,fp64_lessThan,floatRound]

/- HOL4: float64_less_equal f1 f2 = float_less_equal f1 f2 -/
theorem float64_less_equal_thm (f1 f2 : F64) :
    float64_less_equal f1 f2 ↔ float_less_equal f1 f2 := by
  simp [float64_less_equal,lift_fp_cmp,fp_cmp,fp64_lessEqual,floatRound]

/- HOL4: float64_greater f1 f2 = float_greater_than f1 f2 -/
theorem float64_greater_thm (f1 f2 : F64) :
    float64_greater f1 f2 ↔ float_greater_than f1 f2 := by
  simp [float64_greater,lift_fp_cmp,fp_cmp,fp64_greaterThan,floatRound]

/- HOL4: float64_greater_equal f1 f2 = float_greater_equal f1 f2 -/
theorem float64_greater_equal_thm (f1 f2 : F64) :
    float64_greater_equal f1 f2 ↔ float_greater_equal f1 f2 := by
  simp [float64_greater_equal,lift_fp_cmp,fp_cmp,fp64_greaterEqual,floatRound]

/- HOL4: float64_equal f1 f2 = float_equal f1 f2 -/
theorem float64_equal_thm (f1 f2 : F64) :
    float64_equal f1 f2 ↔ float_equal f1 f2 := by
  simp [float64_equal,fp64_equal,floatRound]

/- HOL4: !cmp f1 f2.
    Eval env x1 (FLOAT64 f1) ==>
    Eval env x2 (FLOAT64 f2) ==>
    Eval env (App (Test (Compare cmp) Float64T) [x1;x2]) (BOOL (lift_fp_cmp cmp f1 f2)) -/
theorem Eval_FP_cmp (env : sem_env v) (x1 x2 : exp) :
    ∀ cmp f1 f2,
    Eval env x1 (FLOAT64 f1) →
    Eval env x2 (FLOAT64 f2) →
    Eval env (App (Test (Compare cmp) Float64T) [x1,x2]) (BOOL (lift_fp_cmp cmp f1 f2)) := by
  intro cmp f1 f2 h g
  apply binary h g (by simp [Regular])
  rintro _ _ rfl rfl
  refine ⟨_,rfl,?_⟩
  intro rs f
  rw [testApp]
  simp [do_test,dest_Litv,BOOL_v,lift_fp_cmp]

/- HOL4: Eval env x1 (FLOAT64 f1) ⇒
  Eval env x2 (FLOAT64 f2) ⇒
  Eval env (App (Test (Compare Lt) Float64T) [x1; x2]) (BOOL (float64_less f1 f2)) -/
theorem Eval_FLOAT_LESS (env : sem_env v) (x1 x2 : exp) (f1 f2 : F64) :
    Eval env x1 (FLOAT64 f1) →
    Eval env x2 (FLOAT64 f2) →
    Eval env (App (Test (Compare Lt) Float64T) [x1, x2]) (BOOL (float64_less f1 f2)) := by
  exact Eval_FP_cmp env x1 x2 Lt f1 f2

/- HOL4: Eval env x1 (FLOAT64 f1) ⇒
  Eval env x2 (FLOAT64 f2) ⇒
  Eval env (App (Test (Compare Leq) Float64T) [x1; x2]) (BOOL (float64_less_equal f1 f2)) -/
theorem Eval_FLOAT_LESS_EQ (env : sem_env v) (x1 x2 : exp) (f1 f2 : F64) :
    Eval env x1 (FLOAT64 f1) →
    Eval env x2 (FLOAT64 f2) →
    Eval env (App (Test (Compare Leq) Float64T) [x1, x2]) (BOOL (float64_less_equal f1 f2)) := by
  exact Eval_FP_cmp env x1 x2 Leq f1 f2

/- HOL4: Eval env x1 (FLOAT64 f1) ⇒
  Eval env x2 (FLOAT64 f2) ⇒
  Eval env (App (Test (Compare Gt) Float64T) [x1; x2]) (BOOL (float64_greater f1 f2)) -/
theorem Eval_FLOAT_GREATER (env : sem_env v) (x1 x2 : exp) (f1 f2 : F64) :
    Eval env x1 (FLOAT64 f1) →
    Eval env x2 (FLOAT64 f2) →
    Eval env (App (Test (Compare Gt) Float64T) [x1, x2]) (BOOL (float64_greater f1 f2)) := by
  exact Eval_FP_cmp env x1 x2 Gt f1 f2

/- HOL4: Eval env x1 (FLOAT64 f1) ⇒
  Eval env x2 (FLOAT64 f2) ⇒
  Eval env (App (Test (Compare Geq) Float64T) [x1; x2]) (BOOL (float64_greater_equal f1 f2)) -/
theorem Eval_FLOAT_GREATER_EQ (env : sem_env v) (x1 x2 : exp) (f1 f2 : F64) :
    Eval env x1 (FLOAT64 f1) →
    Eval env x2 (FLOAT64 f2) →
    Eval env (App (Test (Compare Geq) Float64T) [x1, x2]) (BOOL (float64_greater_equal f1 f2)) := by
  exact Eval_FP_cmp env x1 x2 Geq f1 f2

/- HOL4: Eval env x1 (FLOAT64 f1) ==>
  Eval env x2 (FLOAT64 f2) ==>
  Eval env (App (Test Equal Float64T) [x1;x2]) (BOOL (float64_equal f1 f2)) -/
theorem Eval_FLOAT_EQ (env : sem_env v) (x1 x2 : exp) (f1 f2 : F64) :
    Eval env x1 (FLOAT64 f1) →
    Eval env x2 (FLOAT64 f2) →
    Eval env (App (Test ast.Equal Float64T) [x1, x2]) (BOOL (float64_equal f1 f2)) := by
  intro h g
  apply binary h g (by simp [Regular])
  rintro _ _ rfl rfl
  refine ⟨_,rfl,?_⟩
  intro rs f
  rw [testApp]
  simp [do_test,BOOL_v,float64_equal,check_type,the_Litv_Float64]

/- HOL4: float64_abs f1 = float_abs f1 -/
theorem float64_abs_thm (f1 : F64) :
    float64_abs f1 = float_abs f1 := by
  simp [float64_abs,lift_fp_uop,fp_uop_comp,fp64_abs,floatRound]

/- HOL4: float64_neg f1 = float_negate f1 -/
theorem float64_neg_thm (f1 : F64) :
    float64_neg f1 = float_negate f1 := by
  simp [float64_neg,lift_fp_uop,fp_uop_comp,fp64_negate,floatRound]

/- HOL4: float64_sqrt f1 = float64_fix_NaN (SND (float_sqrt roundTiesToEven f1)) -/
theorem float64_sqrt_thm (f1 : F64) :
    float64_sqrt f1 = float64_fix_NaN (Prod.snd (float_sqrt roundTiesToEven f1)) := by
  simp [float64_sqrt,lift_fp_uop,fp_uop_comp,float64_fix_NaN,fp64_sqrt,floatRound]

/- HOL4: ∀f1.
    Eval env x1 (FLOAT64 f1) ⇒
    Eval env (App (Arith Absolute Float64T) [x1]) (FLOAT64 (float64_abs f1)) -/
theorem Eval_FLOAT_ABS (env : sem_env v) (x1 : exp) :
    ∀ f1, Eval env x1 (FLOAT64 f1) → Eval env (App (Arith Absolute Float64T) [x1]) (FLOAT64 (float64_abs f1)) := by
  intro u h
  apply unary h (by simp [Regular])
  rintro _ rfl
  refine ⟨_,rfl,?_⟩
  intro rs f
  rw [arithApp]
  simp [do_arith,EVERY,MAP,float64_abs,lift_fp_uop,fp_uop_comp,check_type,the_Litv_Float64,bitsRound]

/- HOL4: ∀f1.
    Eval env x1 (FLOAT64 f1) ⇒
    Eval env (App (Arith Neg Float64T) [x1]) (FLOAT64 (float64_neg f1)) -/
theorem Eval_FLOAT_NEG (env : sem_env v) (x1 : exp) :
    ∀ f1, Eval env x1 (FLOAT64 f1) → Eval env (App (Arith ast.Neg Float64T) [x1]) (FLOAT64 (float64_neg f1)) := by
  intro u h
  apply unary h (by simp [Regular])
  rintro _ rfl
  refine ⟨_,rfl,?_⟩
  intro rs f
  rw [arithApp]
  simp [do_arith,EVERY,MAP,float64_neg,lift_fp_uop,fp_uop_comp,check_type,the_Litv_Float64,bitsRound]

/- HOL4: ∀f1.
    Eval env x1 (FLOAT64 f1) ⇒
    Eval env (App (Arith Sqrt Float64T) [x1]) (FLOAT64 (float64_sqrt f1)) -/
theorem Eval_FLOAT_SQRT (env : sem_env v) (x1 : exp) :
    ∀ f1, Eval env x1 (FLOAT64 f1) → Eval env (App (Arith Sqrt Float64T) [x1]) (FLOAT64 (float64_sqrt f1)) := by
  intro u h
  apply unary h (by simp [Regular])
  rintro _ rfl
  refine ⟨_,rfl,?_⟩
  intro rs f
  rw [arithApp]
  simp [do_arith,EVERY,MAP,float64_sqrt,lift_fp_uop,fp_uop_comp,check_type,the_Litv_Float64,bitsRound]

/- HOL4: !w1.
    Eval env x1 (WORD (w1:word64)) ==>
    Eval env (App (FromTo (WordT W64) Float64T) [x1]) (FLOAT64 (fp64_to_float w1)) -/
theorem Eval_FP_fromWord (env : sem_env v) (x1 : exp) :
    ∀ w1, Eval env x1 (WORD w1) → Eval env (App (FromTo (WordT W64) Float64T) [x1]) (FLOAT64 (fp64_to_float w1)) := by
  intro u h
  apply unary h (by simp [Regular])
  simp only [word64Eq]
  rintro _ rfl
  refine ⟨_,rfl,?_⟩
  intro rs f
  rw [convApp]
  simp [do_conversion, the_Litv_Word64,check_type,bitsRound]

/- HOL4: !f1.
    Eval env x1 (FLOAT64 f1) ==>
    Eval env (App (FromTo Float64T (WordT W64)) [x1]) (WORD (float_to_fp64 f1)) -/
theorem Eval_FP_toWord (env : sem_env v) (x1 : exp) :
    ∀ f1, Eval env x1 (FLOAT64 f1) → Eval env (App (FromTo Float64T (WordT W64)) [x1]) (WORD (float_to_fp64 f1)) := by
  intro u h
  apply unary h (by simp [Regular])
  rintro _ rfl
  refine ⟨_,(word64Eq _ _).mpr rfl,?_⟩
  intro rs f
  rw [convApp]
  simp [do_conversion, check_type,the_Litv_Float64]

/- HOL4: !xs b. CONTAINER LIST_TYPE
              (\x v. if b x \/ MEM x xs then p x v else ARB) xs =
           LIST_TYPE (p:('a -> v -> bool)) xs -/
theorem LIST_TYPE_SIMP' (p : α → v → Prop) :
    ∀ xs (b : α → Prop), LIST_TYPE p xs = CONTAINER (@LIST_TYPE α) (fun x v => if b x ∨ MEM x xs then p x v else ARB) xs := by
  intro xs b
  apply listCongr
  intro x hx u
  simp [MEM,hx]

/- HOL4: LIST_TYPE p xs = CONTAINER LIST_TYPE (λx v. if MEM x xs then p x v else ARB) xs -/
theorem LIST_TYPE_SIMP (p : α → v → Prop) (xs : List α) :
    LIST_TYPE p xs = CONTAINER (@LIST_TYPE α) (fun x v => if MEM x xs then p x v else ARB) xs := by
  apply listCongr
  intro x hx u
  simp [MEM,hx]

/- HOL4: !v. LIST_TYPE (\x v. if MEM x l then P x v else Q x v) l v = LIST_TYPE P l v -/
theorem LIST_TYPE_IF_ELIM (P Q : α → v → Prop) (l : List α) :
    ∀ v, LIST_TYPE (fun x v => if MEM x l then P x v else Q x v) l v ↔ LIST_TYPE P l v := by
  intro u
  suffices LIST_TYPE (fun x v => if MEM x l then P x v else Q x v) l = LIST_TYPE P l by rw [this]
  apply listCongr
  intro x hx w
  simp [MEM,hx]

/- HOL4: ∀P Q l v.
   LIST_TYPE P l v ∧ (∀x v. MEM x l ∧ P x v ⇒ Q x v) ⇒
   LIST_TYPE Q l v -/
theorem LIST_TYPE_mono :
    ∀ (P Q : α → v → Prop) l v, LIST_TYPE P l v ∧ (∀ x v, MEM x l ∧ P x v → Q x v) → LIST_TYPE Q l v := by
  intro P Q l
  induction l with
  | nil => exact fun _ h => h.1
  | cons x xs ih =>
    intro u
    rw [LIST_TYPE, LIST_TYPE]
    rintro ⟨⟨y,z,rfl,hy,hz⟩,h⟩
    exact ⟨y,z,rfl,h _ _ ⟨List.mem_cons_self,hy⟩,
      ih z ⟨hz,fun w t hw => h w t ⟨List.mem_cons_of_mem _ hw.1,hw.2⟩⟩⟩

/- HOL4: IsTypeRep a_v a ==> IsTypeRep (LIST_v a_v) (LIST_TYPE a) -/
theorem IsTypeRep_LIST (a_v : α → v) (a : α → v → Prop) :
    IsTypeRep a_v a → IsTypeRep (LIST_v a_v) (LIST_TYPE a) := by
  intro h l
  induction l with
  | nil => simp [LIST_v, LIST_TYPE]
  | cons x xs ih =>
    rw [LIST_v, LIST_TYPE]
    exact ⟨_,_,rfl,h x,ih⟩

/- HOL4: !x. CONTAINER PAIR_TYPE (\y v. if y = FST x then a y v else ARB)
                           (\y v. if y = SND x then b y v else ARB) x =
        PAIR_TYPE (a:('a -> v -> bool)) (b:('b -> v -> bool)) x -/
theorem PAIR_TYPE_SIMP (a : α → v → Prop) (b : β → v → Prop) (x : α × β) :
    PAIR_TYPE a b x =
    CONTAINER (@PAIR_TYPE α β) (fun y v => if y = Prod.fst x then a y v else ARB) (fun y v => if y = Prod.snd x then b y v else ARB) x := by
  simp [funext_iff, CONTAINER, PAIR_TYPE]

/- HOL4: IsTypeRep a_v a /\ IsTypeRep b_v b ==> IsTypeRep (PAIR_v a_v b_v) (PAIR_TYPE a b) -/
theorem IsTypeRep_PAIR (a_v : α → v) (b_v : β → v) (a : α → v → Prop) (b : β → v → Prop) :
    IsTypeRep a_v a ∧ IsTypeRep b_v b → IsTypeRep (PAIR_v a_v b_v) (PAIR_TYPE a b) := by
  exact fun h p => ⟨_,_,rfl,h.1 _,h.2 _⟩

/- HOL4: Eval env x (CHAR c) ==>
    Eval env (App (FromTo CharT IntT) [x]) (NUM (ORD c)) -/
theorem Eval_Ord (env : sem_env v) (x : exp) (c : char) :
    Eval env x (CHAR c) → Eval env (App (FromTo CharT IntT) [x]) (NUM (ORD c)) := by
  intro h
  apply unary h (by simp [Regular])
  rintro _ rfl
  refine ⟨_,rfl,?_⟩
  intro r f
  rw [convApp]
  simp [CHAR_v,NUM_v,check_type,do_conversion,the_Litv_Char]

/- HOL4: Eval env x (NUM n) ==>
    n < 256 ==>
    Eval env (App (FromTo IntT CharT) [x]) (CHAR (CHR n)) -/
theorem Eval_Chr (env : sem_env v) (x : exp) (n : Nat) :
    Eval env x (NUM n) → n < 256 → Eval env (App (FromTo IntT CharT) [x]) (CHAR (CHR n)) := by
  intro h hn
  apply unary h (by simp [Regular])
  rintro _ rfl
  refine ⟨_,rfl,?_⟩
  intro r f
  rw [convApp]
  have hl : ¬ (↑n : Int) > 255 := by omega
  simp [CHAR_v,NUM_v,check_type,do_conversion,the_Litv_IntLit,ABS,numCast,show ¬ (↑n : Int) < 0 by omega,hl]

/- HOL4: Eval env x (CHAR c) ==>
    Eval env (App (FromTo CharT (WordT W8)) [x]) (WORD (char_to_word8 c)) -/
theorem Eval_char_to_word8 (env : sem_env v) (x : exp) (c : char) :
    Eval env x (CHAR c) → Eval env (App (FromTo CharT (WordT W8)) [x]) (WORD (char_to_word8 c)) := by
  intro h
  apply unary h (by simp [Regular])
  rintro _ rfl
  refine ⟨_,(word8Eq _ _).mpr rfl,?_⟩
  intro r f
  rw [convApp]
  simp [CHAR_v,check_type,do_conversion,the_Litv_Char]

/- HOL4: Eval env x (WORD c) ==>
    Eval env (App (FromTo (WordT W8) CharT) [x]) (CHAR (word8_to_char c)) -/
theorem Eval_word8_to_char (env : sem_env v) (x : exp) (c : word8) :
    Eval env x (WORD c) → Eval env (App (FromTo (WordT W8) CharT) [x]) (CHAR (word8_to_char c)) := by
  intro h
  apply unary h (by simp [Regular])
  simp only [word8Eq]
  rintro _ rfl
  refine ⟨_,rfl,?_⟩
  intro r f
  rw [convApp]
  simp [CHAR_v,check_type,do_conversion,the_Litv_Word8]

/- HOL4: (Boolv b1 = Boolv b2) <=> (b1 = b2) -/
theorem Boolv_11 (b1 b2 : Prop) :
    Boolv b1 = Boolv b2 ↔ (b1 ↔ b2) := by
  by_cases h : b1 <;> by_cases g : b2 <;> simp [h,g,Boolv]

/- HOL4: Eval env x1 (CHAR c1) ==>
  Eval env x2 (CHAR c2) ==>
  Eval env (App (Test (Compare Lt) CharT) [x1;x2]) (BOOL (c1 < c2)) -/
theorem Eval_char_lt (env : sem_env v) (x1 x2 : exp) (c1 c2 : char) :
    Eval env x1 (CHAR c1) →
    Eval env x2 (CHAR c2) →
    Eval env (App (Test (Compare Lt) CharT) [x1, x2]) (BOOL (char_lt c1 c2)) := by
  intro h g
  apply binary h g (by simp [Regular])
  rintro _ _ rfl rfl
  refine ⟨_,rfl,?_⟩
  intro r f
  rw [testApp]
  rfl

/- HOL4: Eval env x1 (CHAR c1) ==>
  Eval env x2 (CHAR c2) ==>
  Eval env (App (Test (Compare Leq) CharT) [x1;x2]) (BOOL (c1 <= c2)) -/
theorem Eval_char_le (env : sem_env v) (x1 x2 : exp) (c1 c2 : char) :
    Eval env x1 (CHAR c1) →
    Eval env x2 (CHAR c2) →
    Eval env (App (Test (Compare Leq) CharT) [x1, x2]) (BOOL (char_le c1 c2)) := by
  intro h g
  apply binary h g (by simp [Regular])
  rintro _ _ rfl rfl
  refine ⟨_,rfl,?_⟩
  intro r f
  rw [testApp]
  rfl

/- HOL4: Eval env x1 (CHAR c1) ⇒
  Eval env x2 (CHAR c2) ⇒
  Eval env (App (Test (Compare Lt) CharT) [x2; x1]) (BOOL (char_gt c1 c2)) -/
theorem Eval_char_gt (env : sem_env v) (x1 x2 : exp) (c1 c2 : char) :
    Eval env x1 (CHAR c1) →
    Eval env x2 (CHAR c2) →
    Eval env (App (Test (Compare Lt) CharT) [x2, x1]) (BOOL (char_gt c1 c2)) := by
  intro h g
  apply binary g h (by simp [Regular])
  rintro _ _ rfl rfl
  refine ⟨_,rfl,?_⟩
  intro r f
  rw [testApp]
  rfl

/- HOL4: Eval env x1 (CHAR c1) ⇒
  Eval env x2 (CHAR c2) ⇒
  Eval env (App (Test (Compare Leq) CharT) [x2; x1]) (BOOL (char_ge c1 c2)) -/
theorem Eval_char_ge (env : sem_env v) (x1 x2 : exp) (c1 c2 : char) :
    Eval env x1 (CHAR c1) →
    Eval env x2 (CHAR c2) →
    Eval env (App (Test (Compare Leq) CharT) [x2, x1]) (BOOL (char_ge c1 c2)) := by
  intro h g
  apply binary g h (by simp [Regular])
  rintro _ _ rfl rfl
  refine ⟨_,rfl,?_⟩
  intro r f
  rw [testApp]
  rfl

/- HOL4: Eval env x1 (CHAR c1) ==>
  Eval env x2 (CHAR c2) ==>
  Eval env (App (Test Equal CharT) [x1; x2]) (BOOL (c1 = c2)) -/
theorem Eval_char_eq (env : sem_env v) (x1 x2 : exp) (c1 c2 : char) :
    Eval env x1 (CHAR c1) → Eval env x2 (CHAR c2) → Eval env (App (Test ast.Equal CharT) [x1, x2]) (BOOL (c1 = c2)) := by
  intro h g
  apply binary h g (by simp [Regular])
  rintro _ _ rfl rfl
  refine ⟨_,rfl,?_⟩
  intro r f
  rw [testApp]
  simp [CHAR_v,BOOL_v,do_test,check_type,do_eq,lit_same_type]

/- HOL4: ∀l v. LIST_TYPE CHAR l v ⇒ v_to_char_list v = SOME l -/
theorem LIST_TYPE_CHAR_v_to_char_list :
    ∀ l v, LIST_TYPE CHAR l v → v_to_char_list v = some l := by
  intro l
  induction l with
  | nil =>
    intro w h
    rw [LIST_TYPE] at h
    subst w
    simp [v_to_char_list,list_type_num,HOL.lit]
  | cons c l ih =>
    intro w h
    rw [LIST_TYPE] at h
    obtain ⟨_,z,rfl,rfl,hz⟩ := h
    simp [CHAR_v,v_to_char_list,list_type_num,ih _ hz,STRING]

/- HOL4: !env x1 l.
      Eval env x1 (LIST_TYPE CHAR l) ==>
      Eval env (App Implode [x1]) (STRING_TYPE (implode l)) -/
theorem Eval_implode :
    ∀ env x1 l, Eval env x1 (LIST_TYPE CHAR l) → Eval env (App Implode [x1]) (STRING_TYPE (implode l)) := by
  intro env x l h
  apply unary h (by simp [Regular])
  intro u hu
  refine ⟨_,rfl,?_⟩
  intro r f
  change (match v_to_char_list u with
    | some cs => some ((r,f), Rval (Litv (StrLit (implode cs))))
    | none => none) = _
  rw [LIST_TYPE_CHAR_v_to_char_list _ _ hu]
  rfl

/- HOL4: !env x1 l.
      Eval env x1 (STRING_TYPE s) ==>
      Eval env (App Explode [x1]) (LIST_TYPE CHAR (explode s)) -/
theorem Eval_explode (s : mlstring) :
    ∀ env x1 (l : α), Eval env x1 (STRING_TYPE s) → Eval env (App Explode [x1]) (LIST_TYPE CHAR (explode s)) := by
  intro env x _ h
  apply unary h (by simp [Regular])
  rintro _ rfl
  exact ⟨_,listChars _,fun _ _ => rfl⟩

/- HOL4: !env x1 s.
      Eval env x1 (STRING_TYPE s) ==>
      Eval env (App Strlen [x1]) (NUM (strlen s)) -/
theorem Eval_strlen :
    ∀ env x1 s, Eval env x1 (STRING_TYPE s) → Eval env (App Strlen [x1]) (NUM (strlen s)) := by
  intro env x s h
  apply unary h (by simp [Regular])
  rintro _ rfl
  exact ⟨_,rfl,fun _ _ => rfl⟩

/- HOL4: !env x1 x2 x3 x4 start end c s.
      Eval env x1 (NUM start) ==>
      Eval env x2 (NUM end) ==>
      Eval env x3 (CHAR c) ==>
      Eval env x4 (STRING_TYPE s) ==>
      start ≤ strlen s ∧ end ≤ strlen s ==>
      Eval env (App StrScanEq [x1; x2; x3; x4]) (NUM (scan_eq start end c s)) -/
theorem Eval_scan_eq :
    ∀ env x1 x2 x3 x4 start stop c s,
    Eval env x1 (NUM start) →
    Eval env x2 (NUM stop) →
    Eval env x3 (CHAR c) →
    Eval env x4 (STRING_TYPE s) →
    start ≤ strlen s ∧ stop ≤ strlen s →
    Eval env (App StrScanEq [x1, x2, x3, x4]) (NUM (scan_eq start stop c s)) := by
  intro e a b d x m n c s ha hb hd hx h
  apply quad ha hb hd hx (by simp [Regular])
  rintro _ _ _ _ rfl rfl rfl rfl
  refine ⟨_,rfl,?_⟩
  intro r f
  change (if 0 ≤ (m : Int) ∧ (m : Int) ≤ ↑(strlen s) ∧ 0 ≤ (n : Int) ∧ (n : Int) ≤ ↑(strlen s)
    then some ((r,f),Rval (NUM_v (scan_eq (Num m) (Num n) c s)))
    else some ((r,f),Rerr (Rraise sub_exn_v))) = _
  rw [if_pos (by omega),numCast,numCast]

/- HOL4: !env x1 x2 x3 x4 start end c s.
      Eval env x1 (NUM start) ==>
      Eval env x2 (NUM end) ==>
      Eval env x3 (CHAR c) ==>
      Eval env x4 (STRING_TYPE s) ==>
      start ≤ strlen s ∧ end ≤ strlen s ==>
      Eval env (App StrScanNeq [x1; x2; x3; x4]) (NUM (scan_neq start end c s)) -/
theorem Eval_scan_neq :
    ∀ env x1 x2 x3 x4 start stop c s,
    Eval env x1 (NUM start) →
    Eval env x2 (NUM stop) →
    Eval env x3 (CHAR c) →
    Eval env x4 (STRING_TYPE s) →
    start ≤ strlen s ∧ stop ≤ strlen s →
    Eval env (App StrScanNeq [x1, x2, x3, x4]) (NUM (scan_neq start stop c s)) := by
  intro e a b d x m n c s ha hb hd hx h
  apply quad ha hb hd hx (by simp [Regular])
  rintro _ _ _ _ rfl rfl rfl rfl
  refine ⟨_,rfl,?_⟩
  intro r f
  change (if 0 ≤ (m : Int) ∧ (m : Int) ≤ ↑(strlen s) ∧ 0 ≤ (n : Int) ∧ (n : Int) ≤ ↑(strlen s)
    then some ((r,f),Rval (NUM_v (scan_neq (Num m) (Num n) c s)))
    else some ((r,f),Rerr (Rraise sub_exn_v))) = _
  rw [if_pos (by omega),numCast,numCast]

/- HOL4: !env x1 x2 s n.
      Eval env x1 (STRING_TYPE s) ==>
      Eval env x2 (NUM n) ==>
      n < strlen s ==>
      Eval env (App Strsub [x1; x2]) (CHAR (strsub s n)) -/
theorem Eval_strsub :
    ∀ env x1 x2 s n,
    Eval env x1 (STRING_TYPE s) →
    Eval env x2 (NUM n) →
    n < strlen s →
    Eval env (App Strsub [x1, x2]) (CHAR (strsub s n)) := by
  intro e x y s n h g hn
  apply binary h g (by simp [Regular])
  rintro _ _ rfl rfl
  refine ⟨_,rfl,?_⟩
  intro r f
  change (if (n : Int) < 0 then some ((r,f),Rerr (Rraise sub_exn_v)) else
    if Num (ABS ↑n) ≥ strlen s then some ((r,f),Rerr (Rraise sub_exn_v)) else
      some ((r,f),Rval (CHAR_v (EL (Num (ABS ↑n)) (explode s))))) = _
  cases s
  simp [ABS,numCast,show ¬ (↑n : Int) < 0 by omega,explode_implode,strsub,Nat.not_le.mpr hn]

/- HOL4: !env x1 x2 s n.
      Eval env x1 (STRING_TYPE s) ==>
      Eval env x2 (NUM n) ==>
      n < strlen s ==>
      Eval env (App Strsub_unsafe [x1; x2]) (CHAR (strsub_unsafe s n)) -/
theorem Eval_strsub_unsafe :
    ∀ env x1 x2 s n,
    Eval env x1 (STRING_TYPE s) →
    Eval env x2 (NUM n) →
    n < strlen s →
    Eval env (App Strsub_unsafe [x1, x2]) (CHAR (strsub_unsafe s n)) := by
  intro e x y s n h g hn
  apply binary h g (by simp [Regular])
  rintro _ _ rfl rfl
  refine ⟨_,rfl,?_⟩
  intro r f
  change (if 0 ≤ (n : Int) ∧ Num ↑n < strlen s then
    some ((r,f),Rval (CHAR_v (EL (Num ↑n) (explode s)))) else none) = _
  cases s
  simp [numCast,explode_implode,strsub_unsafe_eq_strsub,strsub,hn]

/- HOL4: ∀env x ls.
     Eval env x (LIST_TYPE STRING_TYPE ls) ==>
     Eval env (App Strcat [x]) (STRING_TYPE (concat ls)) -/
theorem Eval_concat :
    ∀ env x ls, Eval env x (LIST_TYPE STRING_TYPE ls) → Eval env (App Strcat [x]) (STRING_TYPE (concat ls)) := by
  intro env x ls h
  apply unary h (by simp [Regular])
  intro u hu
  obtain ⟨ys,he,_,hr⟩ := listRep hu
  refine ⟨_,rfl,?_⟩
  intro r f
  change (match v_to_list u with
    | some vs => match vs_to_string vs with
      | some st => some ((r,f),Rval (Litv (StrLit st)))
      | _ => none
    | _ => none) = _
  rw [he]
  simp [strsRep ls ys hr,STRING_v]

/- HOL4: ∀env x1 x2 x3 len off st.
    Eval env x1 (STRING_TYPE st) ==>
    Eval env x2 (NUM off) ==>
    Eval env x3 (NUM len) ==>
      off + len <= strlen st ==>
    Eval env (App CopyStrStr [x1; x2; x3]) (STRING_TYPE (substring st off len)) -/
theorem Eval_substring :
    ∀ env x1 x2 x3 len off st,
    Eval env x1 (STRING_TYPE st) →
    Eval env x2 (NUM off) →
    Eval env x3 (NUM len) →
    off + len ≤ strlen st →
    Eval env (App CopyStrStr [x1, x2, x3]) (STRING_TYPE (substring st off len)) := by
  intro e x y z n i s h g f hn
  apply ternary h g f (by simp [Regular])
  rintro _ _ _ rfl rfl rfl
  refine ⟨_,rfl,?_⟩
  intro r ff
  change some ((r,ff),match copy_array (explode s,↑i) ↑n none with
    | none => Rerr (Rraise sub_exn_v)
    | some cs => Rval (STRING_v (implode cs))) = _
  cases s with
  | implode xs =>
    change i+n ≤ xs.length at hn
    rw [explode_implode,copySlice hn]
    simp [substring,show i+n ≤ LENGTH xs from hn,segEq hn,strlit]

/- HOL4: Eval env x1 (STRING_TYPE s1) ==>
  Eval env x2 (STRING_TYPE s2) ==>
  Eval env (App (Test Equal StrT) [x1; x2]) (BOOL (s1 = s2)) -/
theorem Eval_str_eq (env : sem_env v) (x1 x2 : exp) (s1 s2 : mlstring) :
    Eval env x1 (STRING_TYPE s1) →
    Eval env x2 (STRING_TYPE s2) →
    Eval env (App (Test ast.Equal StrT) [x1, x2]) (BOOL (s1 = s2)) := by
  intro h g
  apply binary h g (by simp [Regular])
  rintro _ _ rfl rfl
  refine ⟨_,rfl,?_⟩
  intro r f
  rw [testApp]
  simp [STRING_v,BOOL_v,do_test,check_type,do_eq,lit_same_type]

/- HOL4: Eval env x1 (STRING_TYPE s1) ==>
  Eval env x2 (STRING_TYPE s2) ==>
  Eval env (App (Test (Compare Lt) StrT) [x1; x2]) (BOOL (mlstring_lt s1 s2)) -/
theorem Eval_mlstring_lt (env : sem_env v) (x1 x2 : exp) (s1 s2 : mlstring) :
    Eval env x1 (STRING_TYPE s1) →
    Eval env x2 (STRING_TYPE s2) →
    Eval env (App (Test (Compare Lt) StrT) [x1, x2]) (BOOL (mlstring_lt s1 s2)) := by
  intro h g
  apply binary h g (by simp [Regular])
  rintro _ _ rfl rfl
  refine ⟨_,rfl,?_⟩
  intro r f
  rw [testApp]
  simp [STRING_v,BOOL_v,do_test,dest_Litv,semanticPrimitives.str_cmp]

/- HOL4: Eval env x1 (STRING_TYPE s1) ==>
  Eval env x2 (STRING_TYPE s2) ==>
  Eval env (App (Test (Compare Leq) StrT) [x1; x2]) (BOOL (mlstring_le s1 s2)) -/
theorem Eval_mlstring_le (env : sem_env v) (x1 x2 : exp) (s1 s2 : mlstring) :
    Eval env x1 (STRING_TYPE s1) →
    Eval env x2 (STRING_TYPE s2) →
    Eval env (App (Test (Compare Leq) StrT) [x1, x2]) (BOOL (mlstring_le s1 s2)) := by
  intro h g
  apply binary h g (by simp [Regular])
  rintro _ _ rfl rfl
  refine ⟨_,rfl,?_⟩
  intro r f
  rw [testApp]
  simp [STRING_v,BOOL_v,do_test,dest_Litv,semanticPrimitives.str_cmp]

/- HOL4: Eval env x1 (STRING_TYPE s1) ==>
  Eval env x2 (STRING_TYPE s2) ==>
  Eval env (App (Test (Compare Gt) StrT) [x1; x2]) (BOOL (mlstring_gt s1 s2)) -/
theorem Eval_mlstring_gt (env : sem_env v) (x1 x2 : exp) (s1 s2 : mlstring) :
    Eval env x1 (STRING_TYPE s1) →
    Eval env x2 (STRING_TYPE s2) →
    Eval env (App (Test (Compare Gt) StrT) [x1, x2]) (BOOL (mlstring_gt s1 s2)) := by
  intro h g
  apply binary h g (by simp [Regular])
  rintro _ _ rfl rfl
  refine ⟨_,rfl,?_⟩
  intro r f
  rw [testApp]
  simp [STRING_v,BOOL_v,do_test,dest_Litv,semanticPrimitives.str_cmp]

/- HOL4: Eval env x1 (STRING_TYPE s1) ==>
  Eval env x2 (STRING_TYPE s2) ==>
  Eval env (App (Test (Compare Geq) StrT) [x1; x2]) (BOOL (mlstring_ge s1 s2)) -/
theorem Eval_mlstring_ge (env : sem_env v) (x1 x2 : exp) (s1 s2 : mlstring) :
    Eval env x1 (STRING_TYPE s1) →
    Eval env x2 (STRING_TYPE s2) →
    Eval env (App (Test (Compare Geq) StrT) [x1, x2]) (BOOL (mlstring_ge s1 s2)) := by
  intro h g
  apply binary h g (by simp [Regular])
  rintro _ _ rfl rfl
  refine ⟨_,rfl,?_⟩
  intro r f
  rw [testApp]
  simp [STRING_v,BOOL_v,do_test,dest_Litv,semanticPrimitives.str_cmp]

/- HOL4: Eval env x1 (STRING_TYPE s1) ==>
  Eval env x2 (STRING_TYPE s2) ==>
  Eval env (App (Test (AltCompare Lt) StrT) [x1; x2]) (BOOL (fast_lt s1 s2)) -/
theorem Eval_fast_lt (env : sem_env v) (x1 x2 : exp) (s1 s2 : mlstring) :
    Eval env x1 (STRING_TYPE s1) →
    Eval env x2 (STRING_TYPE s2) →
    Eval env (App (Test (AltCompare Lt) StrT) [x1, x2]) (BOOL (fast_lt s1 s2)) := by
  intro h g
  apply binary h g (by simp [Regular])
  rintro _ _ rfl rfl
  refine ⟨_,rfl,?_⟩
  intro r f
  rw [testApp]
  simp [STRING_v,BOOL_v,do_test,dest_Litv,semanticPrimitives.str_cmp]

/- HOL4: Eval env x1 (STRING_TYPE s1) ==>
  Eval env x2 (STRING_TYPE s2) ==>
  Eval env (App (Test (AltCompare Leq) StrT) [x1; x2]) (BOOL (fast_le s1 s2)) -/
theorem Eval_fast_le (env : sem_env v) (x1 x2 : exp) (s1 s2 : mlstring) :
    Eval env x1 (STRING_TYPE s1) →
    Eval env x2 (STRING_TYPE s2) →
    Eval env (App (Test (AltCompare Leq) StrT) [x1, x2]) (BOOL (fast_le s1 s2)) := by
  intro h g
  apply binary h g (by simp [Regular])
  rintro _ _ rfl rfl
  refine ⟨_,rfl,?_⟩
  intro r f
  rw [testApp]
  simp [STRING_v,BOOL_v,do_test,dest_Litv,semanticPrimitives.str_cmp]

/- HOL4: Eval env x1 (STRING_TYPE s1) ==>
  Eval env x2 (STRING_TYPE s2) ==>
  Eval env (App (Test (AltCompare Gt) StrT) [x1; x2]) (BOOL (fast_gt s1 s2)) -/
theorem Eval_fast_gt (env : sem_env v) (x1 x2 : exp) (s1 s2 : mlstring) :
    Eval env x1 (STRING_TYPE s1) →
    Eval env x2 (STRING_TYPE s2) →
    Eval env (App (Test (AltCompare Gt) StrT) [x1, x2]) (BOOL (fast_gt s1 s2)) := by
  intro h g
  apply binary h g (by simp [Regular])
  rintro _ _ rfl rfl
  refine ⟨_,rfl,?_⟩
  intro r f
  rw [testApp]
  simp [STRING_v,BOOL_v,do_test,dest_Litv,semanticPrimitives.str_cmp]

/- HOL4: Eval env x1 (STRING_TYPE s1) ==>
  Eval env x2 (STRING_TYPE s2) ==>
  Eval env (App (Test (AltCompare Geq) StrT) [x1; x2]) (BOOL (fast_ge s1 s2)) -/
theorem Eval_fast_ge (env : sem_env v) (x1 x2 : exp) (s1 s2 : mlstring) :
    Eval env x1 (STRING_TYPE s1) →
    Eval env x2 (STRING_TYPE s2) →
    Eval env (App (Test (AltCompare Geq) StrT) [x1, x2]) (BOOL (fast_ge s1 s2)) := by
  intro h g
  apply binary h g (by simp [Regular])
  rintro _ _ rfl rfl
  refine ⟨_,rfl,?_⟩
  intro r f
  rw [testApp]
  simp [STRING_v,BOOL_v,do_test,dest_Litv,semanticPrimitives.str_cmp]

/- HOL4: Eval env x (HOL_STRING_TYPE cs) ==>
  Eval env x (STRING_TYPE (implode cs)) -/
theorem Eval_implode_nop (env : sem_env v) (x : exp) (cs : string) :
    Eval env x (HOL_STRING_TYPE cs) → Eval env x (STRING_TYPE (implode cs)) := by
  exact id

/- HOL4: Eval env x (STRING_TYPE s) ==>
  Eval env x (HOL_STRING_TYPE (explode s)) -/
theorem Eval_HOL_STRING_explode (env : sem_env v) (x : exp) (s : mlstring) :
    Eval env x (STRING_TYPE s) → Eval env x (HOL_STRING_TYPE (explode s)) := by
  unfold HOL_STRING_TYPE HOL_STRING_v
  rw [implode_explode]
  exact id

/- HOL4: Eval env x (LIST_TYPE CHAR cs) ==>
  Eval env (App Implode [x]) (HOL_STRING_TYPE cs) -/
theorem Eval_HOL_STRING_INTRO (env : sem_env v) (x : exp) (cs : string) :
    Eval env x (LIST_TYPE CHAR cs) → Eval env (App Implode [x]) (HOL_STRING_TYPE cs) := by
  exact Eval_implode env x cs

/- HOL4: Eval env x (HOL_STRING_TYPE cs) ==>
  Eval env (App Explode [x]) (LIST_TYPE CHAR cs) -/
theorem Eval_HOL_STRING_DEST (env : sem_env v) (x : exp) (cs : string) :
    Eval env x (HOL_STRING_TYPE cs) → Eval env (App Explode [x]) (LIST_TYPE CHAR cs) := by
  intro h
  simpa [explode_implode] using Eval_explode (implode cs) env x () h

/- HOL4: !env x1 s.
      Eval env x1 (HOL_STRING_TYPE s) ==>
      Eval env (App Strlen [x1]) (NUM (LENGTH s)) -/
theorem Eval_HOL_STRING_LENGTH :
    ∀ env x1 s, Eval env x1 (HOL_STRING_TYPE s) → Eval env (App Strlen [x1]) (NUM (STRLEN s)) := by
  intro e x s h
  exact Eval_strlen e x (implode s) h

/- HOL4: !env x1 x2 s n.
      Eval env x2 (NUM n) ==>
      Eval env x1 (HOL_STRING_TYPE s) ==>
      n < LENGTH s ==>
      Eval env (App Strsub [x1; x2]) (CHAR (EL n s)) -/
theorem Eval_HOL_STRING_EL :
    ∀ env x1 x2 s n,
    Eval env x2 (NUM n) → Eval env x1 (HOL_STRING_TYPE s) → n < STRLEN s → Eval env (App Strsub [x1, x2]) (CHAR (EL n s)) := by
  intro e x y s n hy hx hn
  exact Eval_strsub e x y (implode s) n hx hy hn

/- HOL4: !env x1 s n.
      Eval env x1 (HOL_STRING_TYPE s) ==>
      s <> "" ==>
      Eval env (App Strsub [x1; Lit (IntLit 0)]) (CHAR (HD s)) -/
theorem Eval_HOL_STRING_HD :
    ∀ env x1 s (n : α), Eval env x1 (HOL_STRING_TYPE s) → s ≠ [] → Eval env (App Strsub [x1, Lit (IntLit 0)]) (CHAR (HD s)) := by
  intro e x s _ hx hs
  cases s with
  | nil => contradiction
  | cons c cs =>
    exact Eval_HOL_STRING_EL e x _ _ 0 (Eval_Val_NUM e 0) hx (Nat.succ_pos _)

/- HOL4: !env x1 x2 s1 s2 n.
      Eval env x1 (HOL_STRING_TYPE s1) ==>
      Eval env x2 (HOL_STRING_TYPE s2) ==>
      lookup_cons (Short «::») env = SOME (2,TypeStamp «::» 1 1) /\
      lookup_cons (Short «[]») env = SOME (0,TypeStamp «[]» 1 0) ==>
      Eval env
        (App Strcat [Con (SOME (Short «::»))
                    [x1; Con (SOME (Short «::»))
                         [x2; Con (SOME (Short «[]»)) []]]])
        (HOL_STRING_TYPE (s1++s2)) -/
theorem Eval_HOL_STRING_APPEND :
    ∀ env x1 x2 s1 s2 (n : α),
    Eval env x1 (HOL_STRING_TYPE s1) →
    Eval env x2 (HOL_STRING_TYPE s2) →
    lookup_cons (Short (mlit "::")) env = some (2,TypeStamp (mlit "::") 1 1) ∧
    lookup_cons (Short (mlit "[]")) env = some (0,TypeStamp (mlit "[]") 1 0) →
    Eval env (App Strcat [Con (some (Short (mlit "::"))) [x1, Con (some (Short (mlit "::"))) [x2, Con (some (Short (mlit "[]"))) []]]])
    (HOL_STRING_TYPE (STRCAT s1 s2)) := by
  rintro e x y l m _ h g ⟨hc,hn⟩
  have hh := Eval_concat e _ [implode l,implode m] (listCons hc h (listCons hc g (listNil _ hn)))
  rw [concat_thm] at hh
  simpa [FLAT,MAP,explode_implode,STRCAT] using hh

/- HOL4: !env x1 x2 c s n.
      Eval env x1 (CHAR c) ==>
      Eval env x2 (HOL_STRING_TYPE s) ==>
      lookup_cons (Short «::») env = SOME (2,TypeStamp «::» 1 1) /\
      lookup_cons (Short «[]») env = SOME (0,TypeStamp «[]» 1 0) ==>
      Eval env
        (App Strcat [Con (SOME (Short «::»))
                    [App Implode [Con (SOME (Short «::»))
                                    [x1; Con (SOME (Short «[]»)) []]];
                     Con (SOME (Short «::»))
                       [x2; Con (SOME (Short «[]»)) []]]])
        (HOL_STRING_TYPE (STRING c s)) -/
theorem Eval_HOL_STRING_CONS :
    ∀ env x1 x2 c s (n : α),
    Eval env x1 (CHAR c) →
    Eval env x2 (HOL_STRING_TYPE s) →
    lookup_cons (Short (mlit "::")) env = some (2,TypeStamp (mlit "::") 1 1) ∧
    lookup_cons (Short (mlit "[]")) env = some (0,TypeStamp (mlit "[]") 1 0) →
    Eval env
    (App Strcat
    [Con (some (Short (mlit "::")))
    [App Implode [Con (some (Short (mlit "::"))) [x1, Con (some (Short (mlit "[]"))) []]],
    Con (some (Short (mlit "::"))) [x2, Con (some (Short (mlit "[]"))) []]]]) (HOL_STRING_TYPE (STRING c s)) := by
  rintro e x y c s _ h g ⟨hc,hn⟩
  exact Eval_HOL_STRING_APPEND e _ _ [c] s () (Eval_implode e _ [c] (listCons hc h (listNil _ hn))) g ⟨hc,hn⟩

/- HOL4: ∀env x ls.
     Eval env x (LIST_TYPE HOL_STRING_TYPE ls) ==>
     Eval env (App Strcat [x]) (HOL_STRING_TYPE (FLAT ls)) -/
theorem Eval_HOL_STRING_FLAT :
    ∀ env x ls, Eval env x (LIST_TYPE HOL_STRING_TYPE ls) → Eval env (App Strcat [x]) (HOL_STRING_TYPE (CONCAT ls)) := by
  intro e x ls h
  have g : Eval e x (LIST_TYPE STRING_TYPE (ls.map implode)) := by
    apply weaken h
    intro u hu
    clear h
    induction ls generalizing u with
    | nil => exact hu
    | cons s ss ih =>
      rw [LIST_TYPE] at hu
      obtain ⟨y,z,rfl,hy,hz⟩ := hu
      rw [List.map_cons,LIST_TYPE]
      exact ⟨y,z,rfl,hy,ih z hz⟩
  have he := Eval_concat _ _ _ g
  rw [concat_thm] at he
  simpa [MAP,List.map_map,Function.comp_def,explode_implode,CONCAT] using he

/- HOL4: !env x1 s.
      Eval env x1 (LIST_TYPE CHAR s) ==>
      Eval env (App Implode [x1]) (HOL_STRING_TYPE (IMPLODE s)) -/
theorem Eval_HOL_STRING_IMPLODE :
    ∀ env x1 s, Eval env x1 (LIST_TYPE CHAR s) → Eval env (App Implode [x1]) (HOL_STRING_TYPE (IMPLODE s)) := by
  intro e x s
  have he : IMPLODE s = s := by induction s <;> simp_all [IMPLODE]
  rw [he]
  exact Eval_implode e x s

/- HOL4: !env x1 s.
      Eval env x1 (HOL_STRING_TYPE s) ==>
      Eval env (App Explode [x1]) (LIST_TYPE CHAR (EXPLODE s)) -/
theorem Eval_HOL_STRING_EXPLODE :
    ∀ env x1 s, Eval env x1 (HOL_STRING_TYPE s) → Eval env (App Explode [x1]) (LIST_TYPE CHAR (EXPLODE s)) := by
  intro e x s
  have he : EXPLODE s = s := by induction s <;> simp_all [EXPLODE]
  rw [he]
  exact Eval_HOL_STRING_DEST e x s

/- HOL4: !s. Eval env (Lit (StrLit (strlit s))) (HOL_STRING_TYPE s) -/
theorem Eval_HOL_STRING_LITERAL (env : sem_env v) :
    ∀ s, Eval env (Lit (StrLit (implode s))) (HOL_STRING_TYPE s) := by
  intro s; exact litEval rfl

/- HOL4: Eval env x1 (INT i1) ==>
  Eval env x2 (INT i2) ==>
  PRECONDITION (index_in_bounds NONE i1 /\ index_in_bounds NONE i2 /\
    index_in_bounds NONE result /\
    do_arith arith IntT [Litv (IntLit i1); Litv (IntLit i2)] =
      SOME (INR (Litv (IntLit result)))) ==>
  Eval env (App (UnsafeIndexArith arith) [x1; x2]) (INT result) -/
theorem Eval_UnsafeIndexArith (env : sem_env v) (x1 x2 : exp) (i1 i2 : Int) (arith : ast.arith) (result : Int) :
    Eval env x1 (INT i1) →
    Eval env x2 (INT i2) →
    PRECONDITION
    (index_in_bounds none i1 ∧ index_in_bounds none i2 ∧ index_in_bounds none result ∧
    do_arith arith IntT [Litv (IntLit i1), Litv (IntLit i2)] = some (Sum.inr (Litv (IntLit result)))) →
    Eval env (App (UnsafeIndexArith arith) [x1, x2]) (INT result) := by
  intro h g hp
  obtain ⟨hi,hj,hr,hd⟩ := hp
  apply binary h g (by simp [Regular])
  rintro _ _ rfl rfl
  refine ⟨_,rfl,?_⟩
  intro rs f
  rw [indexArithApp]
  simp [do_unsafe_index_arith, unsafe_index_bound, INT_v, hi, hj, hr, hd]

/- HOL4: Eval env x1 (INT i1) ==>
  Eval env x2 (INT i2) ==>
  PRECONDITION (index_in_bounds NONE i1 /\ index_in_bounds NONE i2 /\
    do_test test IntT (Litv (IntLit i1)) (Litv (IntLit i2)) = Eq_val result) ==>
  Eval env (App (UnsafeIndexTest test) [x1; x2]) (BOOL result) -/
theorem Eval_UnsafeIndexTest (env : sem_env v) (x1 x2 : exp) (i1 i2 : Int) (test : ast.test) (result : Prop) :
    Eval env x1 (INT i1) →
    Eval env x2 (INT i2) →
    PRECONDITION
    (index_in_bounds none i1 ∧ index_in_bounds none i2 ∧
    do_test test IntT (Litv (IntLit i1)) (Litv (IntLit i2)) = Eq_val result) →
    Eval env (App (UnsafeIndexTest test) [x1, x2]) (BOOL result) := by
  intro h g hp
  obtain ⟨hi,hj,hd⟩ := hp
  apply binary h g (by simp [Regular])
  rintro _ _ rfl rfl
  refine ⟨_,rfl,?_⟩
  intro rs f
  rw [indexTestApp]
  simp [do_unsafe_index_test, unsafe_index_bound, INT_v, BOOL_v, hi, hj, hd]

/- HOL4: Eval env x1 (INT i1) ==>
  Eval env x2 (INT i2) ==>
  Eval env x3 (VECTOR_TYPE a witness) ==>
  PRECONDITION (index_in_bounds (SOME (256 * length witness)) i1 /\
    index_in_bounds (SOME (256 * length witness)) i2 /\
    index_in_bounds (SOME (256 * length witness)) result /\
    do_arith arith IntT [Litv (IntLit i1); Litv (IntLit i2)] =
      SOME (INR (Litv (IntLit result)))) ==>
  Eval env (App (UnsafeIndexArith arith) [x1; x2; x3]) (INT result) -/
theorem Eval_UnsafeIndexArith_vec (env : sem_env v)
    (x1 x2 : exp)
    (i1 i2 : Int)
    (x3 : exp)
    (a : α → v → Prop)
    (witness : regexp_compiler.vector α)
    (arith : ast.arith)
    (result : Int) :
    Eval env x1 (INT i1) →
    Eval env x2 (INT i2) →
    Eval env x3 (VECTOR_TYPE a witness) →
    PRECONDITION
    (index_in_bounds (some (256 * regexp_compiler.length witness)) i1 ∧ index_in_bounds (some (256 * regexp_compiler.length witness)) i2 ∧
    index_in_bounds (some (256 * regexp_compiler.length witness)) result ∧
    do_arith arith IntT [Litv (IntLit i1), Litv (IntLit i2)] = some (Sum.inr (Litv (IntLit result)))) →
    Eval env (App (UnsafeIndexArith arith) [x1, x2, x3]) (INT result) := by
  intro h g w hp
  obtain ⟨hi,hj,hr,hd⟩ := hp
  apply ternary h g w (by simp [Regular])
  rintro _ _ _ rfl rfl hw
  cases witness with
  | Vector xs =>
    obtain ⟨ys,rfl,hlen,_⟩ := hw
    simp only [regexp_compiler.length, hlen] at *
    refine ⟨_,rfl,?_⟩
    intro rs f
    rw [indexArithApp]
    simp [do_unsafe_index_arith, unsafe_index_bound, INT_v, index_witness_length, OPTION_MAP, LENGTH, hi, hj, hr, hd]

/- HOL4: Eval env x1 (INT i1) ==>
  Eval env x2 (INT i2) ==>
  Eval env x3 (VECTOR_TYPE a witness) ==>
  PRECONDITION (index_in_bounds (SOME (256 * length witness)) i1 /\
    index_in_bounds (SOME (256 * length witness)) i2 /\
    do_test test IntT (Litv (IntLit i1)) (Litv (IntLit i2)) = Eq_val result) ==>
  Eval env (App (UnsafeIndexTest test) [x1; x2; x3]) (BOOL result) -/
theorem Eval_UnsafeIndexTest_vec (env : sem_env v)
    (x1 x2 : exp)
    (i1 i2 : Int)
    (x3 : exp)
    (a : α → v → Prop)
    (witness : regexp_compiler.vector α)
    (test : ast.test)
    (result : Prop) :
    Eval env x1 (INT i1) →
    Eval env x2 (INT i2) →
    Eval env x3 (VECTOR_TYPE a witness) →
    PRECONDITION
    (index_in_bounds (some (256 * regexp_compiler.length witness)) i1 ∧ index_in_bounds (some (256 * regexp_compiler.length witness)) i2 ∧
    do_test test IntT (Litv (IntLit i1)) (Litv (IntLit i2)) = Eq_val result) →
    Eval env (App (UnsafeIndexTest test) [x1, x2, x3]) (BOOL result) := by
  intro h g w hp
  obtain ⟨hi,hj,hd⟩ := hp
  apply ternary h g w (by simp [Regular])
  rintro _ _ _ rfl rfl hw
  cases witness with
  | Vector xs =>
    obtain ⟨ys,rfl,hlen,_⟩ := hw
    simp only [regexp_compiler.length, hlen] at *
    refine ⟨_,rfl,?_⟩
    intro rs f
    rw [indexTestApp]
    simp [do_unsafe_index_test, unsafe_index_bound, INT_v, BOOL_v, index_witness_length, OPTION_MAP, LENGTH, hi, hj, hd]

/- HOL4: Eval env x1 (INT i1) ==>
  Eval env x2 (INT i2) ==>
  Eval env x3 (STRING_TYPE witness) ==>
  PRECONDITION (index_in_bounds (SOME (32 * strlen witness)) i1 /\
    index_in_bounds (SOME (32 * strlen witness)) i2 /\
    index_in_bounds (SOME (32 * strlen witness)) result /\
    do_arith arith IntT [Litv (IntLit i1); Litv (IntLit i2)] =
      SOME (INR (Litv (IntLit result)))) ==>
  Eval env (App (UnsafeIndexArith arith) [x1; x2; x3]) (INT result) -/
theorem Eval_UnsafeIndexArith_str (env : sem_env v)
    (x1 x2 : exp)
    (i1 i2 : Int)
    (x3 : exp)
    (witness : mlstring)
    (arith : ast.arith)
    (result : Int) :
    Eval env x1 (INT i1) →
    Eval env x2 (INT i2) →
    Eval env x3 (STRING_TYPE witness) →
    PRECONDITION
    (index_in_bounds (some (32 * strlen witness)) i1 ∧ index_in_bounds (some (32 * strlen witness)) i2 ∧
    index_in_bounds (some (32 * strlen witness)) result ∧
    do_arith arith IntT [Litv (IntLit i1), Litv (IntLit i2)] = some (Sum.inr (Litv (IntLit result)))) →
    Eval env (App (UnsafeIndexArith arith) [x1, x2, x3]) (INT result) := by
  intro h g w hp
  obtain ⟨hi,hj,hr,hd⟩ := hp
  apply ternary h g w (by simp [Regular])
  rintro _ _ _ rfl rfl rfl
  refine ⟨_,rfl,?_⟩
  intro rs f
  rw [indexArithApp]
  simp [do_unsafe_index_arith, unsafe_index_bound, INT_v, index_witness_length, OPTION_MAP, STRING_v, hi, hj, hr, hd]

/- HOL4: Eval env x1 (INT i1) ==>
  Eval env x2 (INT i2) ==>
  Eval env x3 (STRING_TYPE witness) ==>
  PRECONDITION (index_in_bounds (SOME (32 * strlen witness)) i1 /\
    index_in_bounds (SOME (32 * strlen witness)) i2 /\
    do_test test IntT (Litv (IntLit i1)) (Litv (IntLit i2)) = Eq_val result) ==>
  Eval env (App (UnsafeIndexTest test) [x1; x2; x3]) (BOOL result) -/
theorem Eval_UnsafeIndexTest_str (env : sem_env v)
    (x1 x2 : exp)
    (i1 i2 : Int)
    (x3 : exp)
    (witness : mlstring)
    (test : ast.test)
    (result : Prop) :
    Eval env x1 (INT i1) →
    Eval env x2 (INT i2) →
    Eval env x3 (STRING_TYPE witness) →
    PRECONDITION
    (index_in_bounds (some (32 * strlen witness)) i1 ∧ index_in_bounds (some (32 * strlen witness)) i2 ∧
    do_test test IntT (Litv (IntLit i1)) (Litv (IntLit i2)) = Eq_val result) →
    Eval env (App (UnsafeIndexTest test) [x1, x2, x3]) (BOOL result) := by
  intro h g w hp
  obtain ⟨hi,hj,hd⟩ := hp
  apply ternary h g w (by simp [Regular])
  rintro _ _ _ rfl rfl rfl
  refine ⟨_,rfl,?_⟩
  intro rs f
  rw [indexTestApp]
  simp [do_unsafe_index_test, unsafe_index_bound, INT_v, BOOL_v, index_witness_length, OPTION_MAP, STRING_v, hi, hj, hd]

/- HOL4: (index_in_bounds bound (&i) /\ index_in_bounds bound (&j) /\
   index_in_bounds bound (&(i - j)) /\ &i - &j = &(i - j)) ⇔
  (index_in_bounds bound (&i) /\ index_in_bounds bound (&j) /\ j <= i) -/
theorem index_in_bounds_num_sub (bound : Option Nat) (i j : Nat) :
    (index_in_bounds bound (int_of_num i) ∧ index_in_bounds bound (int_of_num j) ∧
    index_in_bounds bound (int_of_num (i - j)) ∧ int_of_num i - int_of_num j = int_of_num (i - j)) ↔
    (index_in_bounds bound (int_of_num i) ∧ index_in_bounds bound (int_of_num j) ∧ j ≤ i) := by
  cases bound <;> simp only [index_in_bounds, int_of_num] <;> omega

/- HOL4: (index_in_bounds bound (&i) /\ index_in_bounds bound (&j) /\
   index_in_bounds bound (&(i DIV j)) /\ j <> 0) ⇔
  (index_in_bounds bound (&i) /\ index_in_bounds bound (&j) /\ j <> 0) -/
theorem index_in_bounds_num_div (bound : Option Nat) (i j : Nat) :
    (index_in_bounds bound (int_of_num i) ∧ index_in_bounds bound (int_of_num j) ∧
    index_in_bounds bound (int_of_num (i / j)) ∧ j ≠ 0) ↔
    (index_in_bounds bound (int_of_num i) ∧ index_in_bounds bound (int_of_num j) ∧ j ≠ 0) := by
  have hn := Int.natCast_nonneg (i / j)
  have h := Nat.div_le_self i j
  cases bound <;> simp only [index_in_bounds, int_of_num] <;> omega

/- HOL4: (index_in_bounds bound (&i) /\ index_in_bounds bound (&j) /\
   index_in_bounds bound (&(i MOD j)) /\ j <> 0) ⇔
  (index_in_bounds bound (&i) /\ index_in_bounds bound (&j) /\ j <> 0) -/
theorem index_in_bounds_num_mod (bound : Option Nat) (i j : Nat) :
    (index_in_bounds bound (int_of_num i) ∧ index_in_bounds bound (int_of_num j) ∧
    index_in_bounds bound (int_of_num (i % j)) ∧ j ≠ 0) ↔
    (index_in_bounds bound (int_of_num i) ∧ index_in_bounds bound (int_of_num j) ∧ j ≠ 0) := by
  have h := Nat.mod_le i j
  cases bound <;> simp only [index_in_bounds, int_of_num] <;> omega

/- HOL4: (index_in_bounds bound i /\ index_in_bounds bound j /\
   index_in_bounds bound (i % j) /\ j <> 0) ⇔
  (index_in_bounds bound i /\ index_in_bounds bound j /\ j <> 0) -/
theorem index_in_bounds_mod (bound : Option Nat) (i j : Int) :
    (index_in_bounds bound i ∧ index_in_bounds bound j ∧
    index_in_bounds bound (int_mod i j) ∧ j ≠ 0) ↔
    (index_in_bounds bound i ∧ index_in_bounds bound j ∧ j ≠ 0) := by
  refine ⟨fun h => ⟨h.1,h.2.1,h.2.2.2⟩,?_⟩
  rintro ⟨hi,hj,h⟩
  refine ⟨hi,hj,?_,h⟩
  rw [int_mod, if_neg h]
  rcases show j < 0 ∨ j > 0 by omega with hn|hp
  · have hb : j < i.fmod j ∧ i.fmod j ≤ 0 := by
      cases j with
      | ofNat n => exact False.elim (Int.not_lt.mpr (Int.natCast_nonneg n) hn)
      | negSucc n =>
        cases i with
        | ofNat m =>
          cases m with
          | zero => simp [Int.fmod]
          | succ m =>
            have := Nat.mod_lt m (Nat.succ_pos n)
            simp only [Int.fmod, Int.subNatNat_eq_coe]
            omega
        | negSucc m =>
          have := Nat.mod_lt m.succ (Nat.succ_pos n)
          change Int.negSucc n < -(↑(m.succ % n.succ) : Int) ∧ -(↑(m.succ % n.succ) : Int) ≤ 0
          omega
    cases bound <;> simp only [index_in_bounds] at * <;> omega
  · rw [Int.fmod_eq_emod_of_nonneg _ (by omega)]
    have h₁ := Int.emod_nonneg i h
    have h₂ := Int.emod_lt_of_pos i hp
    cases bound <;> simp only [index_in_bounds] at * <;> omega

/- HOL4: Eval env x1 (NUM n1) ⇒
  Eval env x2 (NUM n2) ⇒
  PRECONDITION (index_in_bounds NONE (&n1) ∧ index_in_bounds NONE (&n2) ∧ index_in_bounds NONE (&(n1 + n2))) ⇒
  Eval env (App (UnsafeIndexArith Add) [x1; x2]) (NUM (smallnum_add n1 n2)) -/
theorem Eval_smallnum_add (env : sem_env v) (x1 x2 : exp) (n1 n2 : Nat) :
    Eval env x1 (NUM n1) →
    Eval env x2 (NUM n2) →
    PRECONDITION (index_in_bounds none (int_of_num n1) ∧ index_in_bounds none (int_of_num n2) ∧ index_in_bounds none (int_of_num (n1 + n2))) →
    Eval env (App (UnsafeIndexArith ast.Add) [x1, x2]) (NUM (mlint.smallnum_add n1 n2)) := by
  intro h g hp
  apply Eval_UnsafeIndexArith env x1 x2 (↑n1) (↑n2) _ ↑(mlint.smallnum_add n1 n2) h g
  refine ⟨hp.1,hp.2.1,hp.2.2,?_⟩
  simp [mlint.smallnum_add, do_arith, MAP, the_Litv_IntLit]

/- HOL4: Eval env x1 (NUM n1) ⇒
  Eval env x2 (NUM n2) ⇒
  PRECONDITION (index_in_bounds NONE (&n1) ∧ index_in_bounds NONE (&n2) ∧ n2 ≤ n1) ⇒
  Eval env (App (UnsafeIndexArith Sub) [x1; x2]) (NUM (smallnum_sub n1 n2)) -/
theorem Eval_smallnum_sub (env : sem_env v) (x1 x2 : exp) (n1 n2 : Nat) :
    Eval env x1 (NUM n1) →
    Eval env x2 (NUM n2) →
    PRECONDITION (index_in_bounds none (int_of_num n1) ∧ index_in_bounds none (int_of_num n2) ∧ n2 ≤ n1) →
    Eval env (App (UnsafeIndexArith ast.Sub) [x1, x2]) (NUM (mlint.smallnum_sub n1 n2)) := by
  intro h g hp
  apply Eval_UnsafeIndexArith env x1 x2 (↑n1) (↑n2) _ ↑(mlint.smallnum_sub n1 n2) h g
  have hx := (index_in_bounds_num_sub none n1 n2).mpr hp
  refine ⟨hp.1,hp.2.1,hx.2.2.1,?_⟩
  simp [mlint.smallnum_sub, do_arith, MAP, the_Litv_IntLit, Int.ofNat_sub hp.2.2]

/- HOL4: Eval env x1 (NUM n1) ⇒
  Eval env x2 (NUM n2) ⇒
  PRECONDITION (index_in_bounds NONE (&n1) ∧ index_in_bounds NONE (&n2) ∧ index_in_bounds NONE (&(n1 * n2))) ⇒
  Eval env (App (UnsafeIndexArith Mul) [x1; x2]) (NUM (smallnum_mul n1 n2)) -/
theorem Eval_smallnum_mul (env : sem_env v) (x1 x2 : exp) (n1 n2 : Nat) :
    Eval env x1 (NUM n1) →
    Eval env x2 (NUM n2) →
    PRECONDITION (index_in_bounds none (int_of_num n1) ∧ index_in_bounds none (int_of_num n2) ∧ index_in_bounds none (int_of_num (n1 * n2))) →
    Eval env (App (UnsafeIndexArith ast.Mul) [x1, x2]) (NUM (mlint.smallnum_mul n1 n2)) := by
  intro h g hp
  apply Eval_UnsafeIndexArith env x1 x2 (↑n1) (↑n2) _ ↑(mlint.smallnum_mul n1 n2) h g
  refine ⟨hp.1,hp.2.1,hp.2.2,?_⟩
  simp [mlint.smallnum_mul, do_arith, MAP, the_Litv_IntLit]

/- HOL4: Eval env x1 (NUM n1) ⇒
  Eval env x2 (NUM n2) ⇒
  PRECONDITION (index_in_bounds NONE (&n1) ∧ index_in_bounds NONE (&n2) ∧ n2 ≠ 0) ⇒
  Eval env (App (UnsafeIndexArith (Div RoundDown)) [x1; x2]) (NUM (smallnum_div n1 n2)) -/
theorem Eval_smallnum_div (env : sem_env v) (x1 x2 : exp) (n1 n2 : Nat) :
    Eval env x1 (NUM n1) →
    Eval env x2 (NUM n2) →
    PRECONDITION (index_in_bounds none (int_of_num n1) ∧ index_in_bounds none (int_of_num n2) ∧ n2 ≠ 0) →
    Eval env (App (UnsafeIndexArith (ast.Div RoundDown)) [x1, x2]) (NUM (mlint.smallnum_div n1 n2)) := by
  intro h g hp
  apply Eval_UnsafeIndexArith env x1 x2 (↑n1) (↑n2) _ ↑(mlint.smallnum_div n1 n2) h g
  have hx := (index_in_bounds_num_div none n1 n2).mpr hp
  refine ⟨hp.1,hp.2.1,hx.2.2.1,?_⟩
  have hn : (n2 : Int) ≠ 0 := Int.ofNat_ne_zero.mpr hp.2.2
  simp [mlint.smallnum_div, do_arith, MAP, the_Litv_IntLit, int_div, hp.2.2, Int.fdiv_eq_ediv_of_nonneg]

/- HOL4: Eval env x1 (NUM n1) ⇒
  Eval env x2 (NUM n2) ⇒
  PRECONDITION (index_in_bounds NONE (&n1) ∧ index_in_bounds NONE (&n2) ∧ n2 ≠ 0) ⇒
  Eval env (App (UnsafeIndexArith (Mod RoundDown)) [x1; x2]) (NUM (smallnum_mod n1 n2)) -/
theorem Eval_smallnum_mod (env : sem_env v) (x1 x2 : exp) (n1 n2 : Nat) :
    Eval env x1 (NUM n1) →
    Eval env x2 (NUM n2) →
    PRECONDITION (index_in_bounds none (int_of_num n1) ∧ index_in_bounds none (int_of_num n2) ∧ n2 ≠ 0) →
    Eval env (App (UnsafeIndexArith (ast.Mod RoundDown)) [x1, x2]) (NUM (mlint.smallnum_mod n1 n2)) := by
  intro h g hp
  apply Eval_UnsafeIndexArith env x1 x2 (↑n1) (↑n2) _ ↑(mlint.smallnum_mod n1 n2) h g
  have hx := (index_in_bounds_num_mod none n1 n2).mpr hp
  refine ⟨hp.1,hp.2.1,hx.2.2.1,?_⟩
  have hn : (n2 : Int) ≠ 0 := Int.ofNat_ne_zero.mpr hp.2.2
  simp [mlint.smallnum_mod, do_arith, MAP, the_Litv_IntLit, int_mod, hp.2.2, Int.fmod_eq_emod_of_nonneg]

/- HOL4: Eval env x1 (NUM n1) ⇒
  Eval env x2 (NUM n2) ⇒
  PRECONDITION (index_in_bounds NONE (&n1) ∧ index_in_bounds NONE (&n2)) ⇒
  Eval env (App (UnsafeIndexTest (Compare Lt)) [x1; x2]) (BOOL (smallnum_lt n1 n2)) -/
theorem Eval_smallnum_lt (env : sem_env v) (x1 x2 : exp) (n1 n2 : Nat) :
    Eval env x1 (NUM n1) →
    Eval env x2 (NUM n2) →
    PRECONDITION (index_in_bounds none (int_of_num n1) ∧ index_in_bounds none (int_of_num n2)) →
    Eval env (App (UnsafeIndexTest (Compare Lt)) [x1, x2]) (BOOL (mlint.smallnum_lt n1 n2)) := by
  intro h g hp
  apply Eval_UnsafeIndexTest env x1 x2 (↑n1) (↑n2) _ (mlint.smallnum_lt n1 n2) h g
  refine ⟨hp.1,hp.2,?_⟩
  simp [mlint.smallnum_lt, do_test, dest_Litv, semanticPrimitives.int_cmp]

/- HOL4: Eval env x1 (NUM n1) ⇒
  Eval env x2 (NUM n2) ⇒
  PRECONDITION (index_in_bounds NONE (&n1) ∧ index_in_bounds NONE (&n2)) ⇒
  Eval env (App (UnsafeIndexTest (Compare Leq)) [x1; x2]) (BOOL (smallnum_le n1 n2)) -/
theorem Eval_smallnum_le (env : sem_env v) (x1 x2 : exp) (n1 n2 : Nat) :
    Eval env x1 (NUM n1) →
    Eval env x2 (NUM n2) →
    PRECONDITION (index_in_bounds none (int_of_num n1) ∧ index_in_bounds none (int_of_num n2)) →
    Eval env (App (UnsafeIndexTest (Compare Leq)) [x1, x2]) (BOOL (mlint.smallnum_le n1 n2)) := by
  intro h g hp
  apply Eval_UnsafeIndexTest env x1 x2 (↑n1) (↑n2) _ (mlint.smallnum_le n1 n2) h g
  refine ⟨hp.1,hp.2,?_⟩
  simp [mlint.smallnum_le, do_test, dest_Litv, semanticPrimitives.int_cmp]

/- HOL4: Eval env x1 (NUM n1) ⇒
  Eval env x2 (NUM n2) ⇒
  PRECONDITION (index_in_bounds NONE (&n1) ∧ index_in_bounds NONE (&n2)) ⇒
  Eval env (App (UnsafeIndexTest (Compare Gt)) [x1; x2]) (BOOL (smallnum_gt n1 n2)) -/
theorem Eval_smallnum_gt (env : sem_env v) (x1 x2 : exp) (n1 n2 : Nat) :
    Eval env x1 (NUM n1) →
    Eval env x2 (NUM n2) →
    PRECONDITION (index_in_bounds none (int_of_num n1) ∧ index_in_bounds none (int_of_num n2)) →
    Eval env (App (UnsafeIndexTest (Compare Gt)) [x1, x2]) (BOOL (mlint.smallnum_gt n1 n2)) := by
  intro h g hp
  apply Eval_UnsafeIndexTest env x1 x2 (↑n1) (↑n2) _ (mlint.smallnum_gt n1 n2) h g
  refine ⟨hp.1,hp.2,?_⟩
  simp [mlint.smallnum_gt, do_test, dest_Litv, semanticPrimitives.int_cmp]

/- HOL4: Eval env x1 (NUM n1) ⇒
  Eval env x2 (NUM n2) ⇒
  PRECONDITION (index_in_bounds NONE (&n1) ∧ index_in_bounds NONE (&n2)) ⇒
  Eval env (App (UnsafeIndexTest (Compare Geq)) [x1; x2]) (BOOL (smallnum_ge n1 n2)) -/
theorem Eval_smallnum_ge (env : sem_env v) (x1 x2 : exp) (n1 n2 : Nat) :
    Eval env x1 (NUM n1) →
    Eval env x2 (NUM n2) →
    PRECONDITION (index_in_bounds none (int_of_num n1) ∧ index_in_bounds none (int_of_num n2)) →
    Eval env (App (UnsafeIndexTest (Compare Geq)) [x1, x2]) (BOOL (mlint.smallnum_ge n1 n2)) := by
  intro h g hp
  apply Eval_UnsafeIndexTest env x1 x2 (↑n1) (↑n2) _ (mlint.smallnum_ge n1 n2) h g
  refine ⟨hp.1,hp.2,?_⟩
  simp [mlint.smallnum_ge, do_test, dest_Litv, semanticPrimitives.int_cmp]

/- HOL4: Eval env x1 (NUM n1) ⇒
  Eval env x2 (NUM n2) ⇒
  PRECONDITION (index_in_bounds NONE (&n1) ∧ index_in_bounds NONE (&n2)) ⇒
  Eval env (App (UnsafeIndexTest Equal) [x1; x2]) (BOOL (smallnum_eq n1 n2)) -/
theorem Eval_smallnum_eq (env : sem_env v) (x1 x2 : exp) (n1 n2 : Nat) :
    Eval env x1 (NUM n1) →
    Eval env x2 (NUM n2) →
    PRECONDITION (index_in_bounds none (int_of_num n1) ∧ index_in_bounds none (int_of_num n2)) →
    Eval env (App (UnsafeIndexTest ast.Equal) [x1, x2]) (BOOL (mlint.smallnum_eq n1 n2)) := by
  intro h g hp
  apply Eval_UnsafeIndexTest env x1 x2 (↑n1) (↑n2) _ (mlint.smallnum_eq n1 n2) h g
  refine ⟨hp.1,hp.2,?_⟩
  simp [mlint.smallnum_eq, do_test, do_eq, lit_same_type, check_type, Int.ofNat_inj]

/- HOL4: Eval env x1 (NUM n1) ⇒
  Eval env x2 (NUM n2) ⇒
  Eval env x3 (VECTOR_TYPE a witness) ⇒
  PRECONDITION
    (index_in_bounds (SOME (256 * length witness)) (&n1) ∧ index_in_bounds (SOME (256 * length witness)) (&n2) ∧
     index_in_bounds (SOME (256 * length witness)) (&(n1 + n2))) ⇒
  Eval env (App (UnsafeIndexArith Add) [x1; x2; x3]) (NUM (smallnum_add_vec n1 n2 witness)) -/
theorem Eval_smallnum_add_vec (env : sem_env v)
    (x1 x2 : exp)
    (n1 n2 : Nat)
    (x3 : exp)
    (a : α → v → Prop)
    (witness : regexp_compiler.vector α) :
    Eval env x1 (NUM n1) →
    Eval env x2 (NUM n2) →
    Eval env x3 (VECTOR_TYPE a witness) →
    PRECONDITION
    (index_in_bounds (some (256 * regexp_compiler.length witness)) (int_of_num n1) ∧ index_in_bounds (some (256 * regexp_compiler.length witness)) (int_of_num n2) ∧
    index_in_bounds (some (256 * regexp_compiler.length witness)) (int_of_num (n1 + n2))) →
    Eval env (App (UnsafeIndexArith ast.Add) [x1, x2, x3]) (NUM (mlint.smallnum_add_vec n1 n2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexArith_vec env x1 x2 (↑n1) (↑n2) x3 a witness _ ↑(mlint.smallnum_add_vec n1 n2 witness) h g w
  refine ⟨hp.1,hp.2.1,hp.2.2,?_⟩
  simp [mlint.smallnum_add_vec, do_arith, MAP, the_Litv_IntLit]

/- HOL4: Eval env x1 (NUM n1) ⇒
  Eval env x2 (NUM n2) ⇒
  Eval env x3 (VECTOR_TYPE a witness) ⇒
  PRECONDITION
    (index_in_bounds (SOME (256 * length witness)) (&n1) ∧ index_in_bounds (SOME (256 * length witness)) (&n2) ∧ n2 ≤ n1) ⇒
  Eval env (App (UnsafeIndexArith Sub) [x1; x2; x3]) (NUM (smallnum_sub_vec n1 n2 witness)) -/
theorem Eval_smallnum_sub_vec (env : sem_env v)
    (x1 x2 : exp)
    (n1 n2 : Nat)
    (x3 : exp)
    (a : α → v → Prop)
    (witness : regexp_compiler.vector α) :
    Eval env x1 (NUM n1) →
    Eval env x2 (NUM n2) →
    Eval env x3 (VECTOR_TYPE a witness) →
    PRECONDITION
    (index_in_bounds (some (256 * regexp_compiler.length witness)) (int_of_num n1) ∧ index_in_bounds (some (256 * regexp_compiler.length witness)) (int_of_num n2) ∧ n2 ≤ n1) →
    Eval env (App (UnsafeIndexArith ast.Sub) [x1, x2, x3]) (NUM (mlint.smallnum_sub_vec n1 n2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexArith_vec env x1 x2 (↑n1) (↑n2) x3 a witness _ ↑(mlint.smallnum_sub_vec n1 n2 witness) h g w
  have hx := (index_in_bounds_num_sub (some (256 * regexp_compiler.length witness)) n1 n2).mpr hp
  refine ⟨hp.1,hp.2.1,hx.2.2.1,?_⟩
  simp [mlint.smallnum_sub_vec, do_arith, MAP, the_Litv_IntLit, Int.ofNat_sub hp.2.2]

/- HOL4: Eval env x1 (NUM n1) ⇒
  Eval env x2 (NUM n2) ⇒
  Eval env x3 (VECTOR_TYPE a witness) ⇒
  PRECONDITION
    (index_in_bounds (SOME (256 * length witness)) (&n1) ∧ index_in_bounds (SOME (256 * length witness)) (&n2) ∧
     index_in_bounds (SOME (256 * length witness)) (&(n1 * n2))) ⇒
  Eval env (App (UnsafeIndexArith Mul) [x1; x2; x3]) (NUM (smallnum_mul_vec n1 n2 witness)) -/
theorem Eval_smallnum_mul_vec (env : sem_env v)
    (x1 x2 : exp)
    (n1 n2 : Nat)
    (x3 : exp)
    (a : α → v → Prop)
    (witness : regexp_compiler.vector α) :
    Eval env x1 (NUM n1) →
    Eval env x2 (NUM n2) →
    Eval env x3 (VECTOR_TYPE a witness) →
    PRECONDITION
    (index_in_bounds (some (256 * regexp_compiler.length witness)) (int_of_num n1) ∧ index_in_bounds (some (256 * regexp_compiler.length witness)) (int_of_num n2) ∧
    index_in_bounds (some (256 * regexp_compiler.length witness)) (int_of_num (n1 * n2))) →
    Eval env (App (UnsafeIndexArith ast.Mul) [x1, x2, x3]) (NUM (mlint.smallnum_mul_vec n1 n2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexArith_vec env x1 x2 (↑n1) (↑n2) x3 a witness _ ↑(mlint.smallnum_mul_vec n1 n2 witness) h g w
  refine ⟨hp.1,hp.2.1,hp.2.2,?_⟩
  simp [mlint.smallnum_mul_vec, do_arith, MAP, the_Litv_IntLit]

/- HOL4: Eval env x1 (NUM n1) ⇒
  Eval env x2 (NUM n2) ⇒
  Eval env x3 (VECTOR_TYPE a witness) ⇒
  PRECONDITION
    (index_in_bounds (SOME (256 * length witness)) (&n1) ∧ index_in_bounds (SOME (256 * length witness)) (&n2) ∧ n2 ≠ 0) ⇒
  Eval env (App (UnsafeIndexArith (Div RoundDown)) [x1; x2; x3]) (NUM (smallnum_div_vec n1 n2 witness)) -/
theorem Eval_smallnum_div_vec (env : sem_env v)
    (x1 x2 : exp)
    (n1 n2 : Nat)
    (x3 : exp)
    (a : α → v → Prop)
    (witness : regexp_compiler.vector α) :
    Eval env x1 (NUM n1) →
    Eval env x2 (NUM n2) →
    Eval env x3 (VECTOR_TYPE a witness) →
    PRECONDITION
    (index_in_bounds (some (256 * regexp_compiler.length witness)) (int_of_num n1) ∧ index_in_bounds (some (256 * regexp_compiler.length witness)) (int_of_num n2) ∧ n2 ≠ 0) →
    Eval env (App (UnsafeIndexArith (ast.Div RoundDown)) [x1, x2, x3]) (NUM (mlint.smallnum_div_vec n1 n2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexArith_vec env x1 x2 (↑n1) (↑n2) x3 a witness _ ↑(mlint.smallnum_div_vec n1 n2 witness) h g w
  have hx := (index_in_bounds_num_div (some (256 * regexp_compiler.length witness)) n1 n2).mpr hp
  refine ⟨hp.1,hp.2.1,hx.2.2.1,?_⟩
  have hn : (n2 : Int) ≠ 0 := Int.ofNat_ne_zero.mpr hp.2.2
  simp [mlint.smallnum_div_vec, do_arith, MAP, the_Litv_IntLit, int_div, hp.2.2, Int.fdiv_eq_ediv_of_nonneg]

/- HOL4: Eval env x1 (NUM n1) ⇒
  Eval env x2 (NUM n2) ⇒
  Eval env x3 (VECTOR_TYPE a witness) ⇒
  PRECONDITION
    (index_in_bounds (SOME (256 * length witness)) (&n1) ∧ index_in_bounds (SOME (256 * length witness)) (&n2) ∧ n2 ≠ 0) ⇒
  Eval env (App (UnsafeIndexArith (Mod RoundDown)) [x1; x2; x3]) (NUM (smallnum_mod_vec n1 n2 witness)) -/
theorem Eval_smallnum_mod_vec (env : sem_env v)
    (x1 x2 : exp)
    (n1 n2 : Nat)
    (x3 : exp)
    (a : α → v → Prop)
    (witness : regexp_compiler.vector α) :
    Eval env x1 (NUM n1) →
    Eval env x2 (NUM n2) →
    Eval env x3 (VECTOR_TYPE a witness) →
    PRECONDITION
    (index_in_bounds (some (256 * regexp_compiler.length witness)) (int_of_num n1) ∧ index_in_bounds (some (256 * regexp_compiler.length witness)) (int_of_num n2) ∧ n2 ≠ 0) →
    Eval env (App (UnsafeIndexArith (ast.Mod RoundDown)) [x1, x2, x3]) (NUM (mlint.smallnum_mod_vec n1 n2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexArith_vec env x1 x2 (↑n1) (↑n2) x3 a witness _ ↑(mlint.smallnum_mod_vec n1 n2 witness) h g w
  have hx := (index_in_bounds_num_mod (some (256 * regexp_compiler.length witness)) n1 n2).mpr hp
  refine ⟨hp.1,hp.2.1,hx.2.2.1,?_⟩
  have hn : (n2 : Int) ≠ 0 := Int.ofNat_ne_zero.mpr hp.2.2
  simp [mlint.smallnum_mod_vec, do_arith, MAP, the_Litv_IntLit, int_mod, hp.2.2, Int.fmod_eq_emod_of_nonneg]

/- HOL4: Eval env x1 (NUM n1) ⇒
  Eval env x2 (NUM n2) ⇒
  Eval env x3 (VECTOR_TYPE a witness) ⇒
  PRECONDITION
    (index_in_bounds (SOME (256 * length witness)) (&n1) ∧ index_in_bounds (SOME (256 * length witness)) (&n2)) ⇒
  Eval env (App (UnsafeIndexTest (Compare Lt)) [x1; x2; x3]) (BOOL (smallnum_lt_vec n1 n2 witness)) -/
theorem Eval_smallnum_lt_vec (env : sem_env v)
    (x1 x2 : exp)
    (n1 n2 : Nat)
    (x3 : exp)
    (a : α → v → Prop)
    (witness : regexp_compiler.vector α) :
    Eval env x1 (NUM n1) →
    Eval env x2 (NUM n2) →
    Eval env x3 (VECTOR_TYPE a witness) →
    PRECONDITION
    (index_in_bounds (some (256 * regexp_compiler.length witness)) (int_of_num n1) ∧ index_in_bounds (some (256 * regexp_compiler.length witness)) (int_of_num n2)) →
    Eval env (App (UnsafeIndexTest (Compare Lt)) [x1, x2, x3]) (BOOL (mlint.smallnum_lt_vec n1 n2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexTest_vec env x1 x2 (↑n1) (↑n2) x3 a witness _ (mlint.smallnum_lt_vec n1 n2 witness) h g w
  refine ⟨hp.1,hp.2,?_⟩
  simp [mlint.smallnum_lt_vec, do_test, dest_Litv, semanticPrimitives.int_cmp]

/- HOL4: Eval env x1 (NUM n1) ⇒
  Eval env x2 (NUM n2) ⇒
  Eval env x3 (VECTOR_TYPE a witness) ⇒
  PRECONDITION
    (index_in_bounds (SOME (256 * length witness)) (&n1) ∧ index_in_bounds (SOME (256 * length witness)) (&n2)) ⇒
  Eval env (App (UnsafeIndexTest (Compare Leq)) [x1; x2; x3]) (BOOL (smallnum_le_vec n1 n2 witness)) -/
theorem Eval_smallnum_le_vec (env : sem_env v)
    (x1 x2 : exp)
    (n1 n2 : Nat)
    (x3 : exp)
    (a : α → v → Prop)
    (witness : regexp_compiler.vector α) :
    Eval env x1 (NUM n1) →
    Eval env x2 (NUM n2) →
    Eval env x3 (VECTOR_TYPE a witness) →
    PRECONDITION
    (index_in_bounds (some (256 * regexp_compiler.length witness)) (int_of_num n1) ∧ index_in_bounds (some (256 * regexp_compiler.length witness)) (int_of_num n2)) →
    Eval env (App (UnsafeIndexTest (Compare Leq)) [x1, x2, x3]) (BOOL (mlint.smallnum_le_vec n1 n2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexTest_vec env x1 x2 (↑n1) (↑n2) x3 a witness _ (mlint.smallnum_le_vec n1 n2 witness) h g w
  refine ⟨hp.1,hp.2,?_⟩
  simp [mlint.smallnum_le_vec, do_test, dest_Litv, semanticPrimitives.int_cmp]

/- HOL4: Eval env x1 (NUM n1) ⇒
  Eval env x2 (NUM n2) ⇒
  Eval env x3 (VECTOR_TYPE a witness) ⇒
  PRECONDITION
    (index_in_bounds (SOME (256 * length witness)) (&n1) ∧ index_in_bounds (SOME (256 * length witness)) (&n2)) ⇒
  Eval env (App (UnsafeIndexTest (Compare Gt)) [x1; x2; x3]) (BOOL (smallnum_gt_vec n1 n2 witness)) -/
theorem Eval_smallnum_gt_vec (env : sem_env v)
    (x1 x2 : exp)
    (n1 n2 : Nat)
    (x3 : exp)
    (a : α → v → Prop)
    (witness : regexp_compiler.vector α) :
    Eval env x1 (NUM n1) →
    Eval env x2 (NUM n2) →
    Eval env x3 (VECTOR_TYPE a witness) →
    PRECONDITION
    (index_in_bounds (some (256 * regexp_compiler.length witness)) (int_of_num n1) ∧ index_in_bounds (some (256 * regexp_compiler.length witness)) (int_of_num n2)) →
    Eval env (App (UnsafeIndexTest (Compare Gt)) [x1, x2, x3]) (BOOL (mlint.smallnum_gt_vec n1 n2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexTest_vec env x1 x2 (↑n1) (↑n2) x3 a witness _ (mlint.smallnum_gt_vec n1 n2 witness) h g w
  refine ⟨hp.1,hp.2,?_⟩
  simp [mlint.smallnum_gt_vec, do_test, dest_Litv, semanticPrimitives.int_cmp]

/- HOL4: Eval env x1 (NUM n1) ⇒
  Eval env x2 (NUM n2) ⇒
  Eval env x3 (VECTOR_TYPE a witness) ⇒
  PRECONDITION
    (index_in_bounds (SOME (256 * length witness)) (&n1) ∧ index_in_bounds (SOME (256 * length witness)) (&n2)) ⇒
  Eval env (App (UnsafeIndexTest (Compare Geq)) [x1; x2; x3]) (BOOL (smallnum_ge_vec n1 n2 witness)) -/
theorem Eval_smallnum_ge_vec (env : sem_env v)
    (x1 x2 : exp)
    (n1 n2 : Nat)
    (x3 : exp)
    (a : α → v → Prop)
    (witness : regexp_compiler.vector α) :
    Eval env x1 (NUM n1) →
    Eval env x2 (NUM n2) →
    Eval env x3 (VECTOR_TYPE a witness) →
    PRECONDITION
    (index_in_bounds (some (256 * regexp_compiler.length witness)) (int_of_num n1) ∧ index_in_bounds (some (256 * regexp_compiler.length witness)) (int_of_num n2)) →
    Eval env (App (UnsafeIndexTest (Compare Geq)) [x1, x2, x3]) (BOOL (mlint.smallnum_ge_vec n1 n2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexTest_vec env x1 x2 (↑n1) (↑n2) x3 a witness _ (mlint.smallnum_ge_vec n1 n2 witness) h g w
  refine ⟨hp.1,hp.2,?_⟩
  simp [mlint.smallnum_ge_vec, do_test, dest_Litv, semanticPrimitives.int_cmp]

/- HOL4: Eval env x1 (NUM n1) ⇒
  Eval env x2 (NUM n2) ⇒
  Eval env x3 (VECTOR_TYPE a witness) ⇒
  PRECONDITION
    (index_in_bounds (SOME (256 * length witness)) (&n1) ∧ index_in_bounds (SOME (256 * length witness)) (&n2)) ⇒
  Eval env (App (UnsafeIndexTest Equal) [x1; x2; x3]) (BOOL (smallnum_eq_vec n1 n2 witness)) -/
theorem Eval_smallnum_eq_vec (env : sem_env v)
    (x1 x2 : exp)
    (n1 n2 : Nat)
    (x3 : exp)
    (a : α → v → Prop)
    (witness : regexp_compiler.vector α) :
    Eval env x1 (NUM n1) →
    Eval env x2 (NUM n2) →
    Eval env x3 (VECTOR_TYPE a witness) →
    PRECONDITION
    (index_in_bounds (some (256 * regexp_compiler.length witness)) (int_of_num n1) ∧ index_in_bounds (some (256 * regexp_compiler.length witness)) (int_of_num n2)) →
    Eval env (App (UnsafeIndexTest ast.Equal) [x1, x2, x3]) (BOOL (mlint.smallnum_eq_vec n1 n2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexTest_vec env x1 x2 (↑n1) (↑n2) x3 a witness _ (mlint.smallnum_eq_vec n1 n2 witness) h g w
  refine ⟨hp.1,hp.2,?_⟩
  simp [mlint.smallnum_eq_vec, do_test, do_eq, lit_same_type, check_type, Int.ofNat_inj]

/- HOL4: Eval env x1 (NUM n1) ⇒
  Eval env x2 (NUM n2) ⇒
  Eval env x3 (STRING_TYPE witness) ⇒
  PRECONDITION
    (index_in_bounds (SOME (32 * strlen witness)) (&n1) ∧ index_in_bounds (SOME (32 * strlen witness)) (&n2) ∧
     index_in_bounds (SOME (32 * strlen witness)) (&(n1 + n2))) ⇒
  Eval env (App (UnsafeIndexArith Add) [x1; x2; x3]) (NUM (smallnum_add_str n1 n2 witness)) -/
theorem Eval_smallnum_add_str (env : sem_env v) (x1 x2 : exp) (n1 n2 : Nat) (x3 : exp) (witness : mlstring) :
    Eval env x1 (NUM n1) →
    Eval env x2 (NUM n2) →
    Eval env x3 (STRING_TYPE witness) →
    PRECONDITION
    (index_in_bounds (some (32 * strlen witness)) (int_of_num n1) ∧ index_in_bounds (some (32 * strlen witness)) (int_of_num n2) ∧
    index_in_bounds (some (32 * strlen witness)) (int_of_num (n1 + n2))) →
    Eval env (App (UnsafeIndexArith ast.Add) [x1, x2, x3]) (NUM (mlint.smallnum_add_str n1 n2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexArith_str env x1 x2 (↑n1) (↑n2) x3 witness _ ↑(mlint.smallnum_add_str n1 n2 witness) h g w
  refine ⟨hp.1,hp.2.1,hp.2.2,?_⟩
  simp [mlint.smallnum_add_str, do_arith, MAP, the_Litv_IntLit]

/- HOL4: Eval env x1 (NUM n1) ⇒
  Eval env x2 (NUM n2) ⇒
  Eval env x3 (STRING_TYPE witness) ⇒
  PRECONDITION
    (index_in_bounds (SOME (32 * strlen witness)) (&n1) ∧ index_in_bounds (SOME (32 * strlen witness)) (&n2) ∧ n2 ≤ n1) ⇒
  Eval env (App (UnsafeIndexArith Sub) [x1; x2; x3]) (NUM (smallnum_sub_str n1 n2 witness)) -/
theorem Eval_smallnum_sub_str (env : sem_env v) (x1 x2 : exp) (n1 n2 : Nat) (x3 : exp) (witness : mlstring) :
    Eval env x1 (NUM n1) →
    Eval env x2 (NUM n2) →
    Eval env x3 (STRING_TYPE witness) →
    PRECONDITION
    (index_in_bounds (some (32 * strlen witness)) (int_of_num n1) ∧ index_in_bounds (some (32 * strlen witness)) (int_of_num n2) ∧ n2 ≤ n1) →
    Eval env (App (UnsafeIndexArith ast.Sub) [x1, x2, x3]) (NUM (mlint.smallnum_sub_str n1 n2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexArith_str env x1 x2 (↑n1) (↑n2) x3 witness _ ↑(mlint.smallnum_sub_str n1 n2 witness) h g w
  have hx := (index_in_bounds_num_sub (some (32 * strlen witness)) n1 n2).mpr hp
  refine ⟨hp.1,hp.2.1,hx.2.2.1,?_⟩
  simp [mlint.smallnum_sub_str, do_arith, MAP, the_Litv_IntLit, Int.ofNat_sub hp.2.2]

/- HOL4: Eval env x1 (NUM n1) ⇒
  Eval env x2 (NUM n2) ⇒
  Eval env x3 (STRING_TYPE witness) ⇒
  PRECONDITION
    (index_in_bounds (SOME (32 * strlen witness)) (&n1) ∧ index_in_bounds (SOME (32 * strlen witness)) (&n2) ∧
     index_in_bounds (SOME (32 * strlen witness)) (&(n1 * n2))) ⇒
  Eval env (App (UnsafeIndexArith Mul) [x1; x2; x3]) (NUM (smallnum_mul_str n1 n2 witness)) -/
theorem Eval_smallnum_mul_str (env : sem_env v) (x1 x2 : exp) (n1 n2 : Nat) (x3 : exp) (witness : mlstring) :
    Eval env x1 (NUM n1) →
    Eval env x2 (NUM n2) →
    Eval env x3 (STRING_TYPE witness) →
    PRECONDITION
    (index_in_bounds (some (32 * strlen witness)) (int_of_num n1) ∧ index_in_bounds (some (32 * strlen witness)) (int_of_num n2) ∧
    index_in_bounds (some (32 * strlen witness)) (int_of_num (n1 * n2))) →
    Eval env (App (UnsafeIndexArith ast.Mul) [x1, x2, x3]) (NUM (mlint.smallnum_mul_str n1 n2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexArith_str env x1 x2 (↑n1) (↑n2) x3 witness _ ↑(mlint.smallnum_mul_str n1 n2 witness) h g w
  refine ⟨hp.1,hp.2.1,hp.2.2,?_⟩
  simp [mlint.smallnum_mul_str, do_arith, MAP, the_Litv_IntLit]

/- HOL4: Eval env x1 (NUM n1) ⇒
  Eval env x2 (NUM n2) ⇒
  Eval env x3 (STRING_TYPE witness) ⇒
  PRECONDITION
    (index_in_bounds (SOME (32 * strlen witness)) (&n1) ∧ index_in_bounds (SOME (32 * strlen witness)) (&n2) ∧ n2 ≠ 0) ⇒
  Eval env (App (UnsafeIndexArith (Div RoundDown)) [x1; x2; x3]) (NUM (smallnum_div_str n1 n2 witness)) -/
theorem Eval_smallnum_div_str (env : sem_env v) (x1 x2 : exp) (n1 n2 : Nat) (x3 : exp) (witness : mlstring) :
    Eval env x1 (NUM n1) →
    Eval env x2 (NUM n2) →
    Eval env x3 (STRING_TYPE witness) →
    PRECONDITION
    (index_in_bounds (some (32 * strlen witness)) (int_of_num n1) ∧ index_in_bounds (some (32 * strlen witness)) (int_of_num n2) ∧ n2 ≠ 0) →
    Eval env (App (UnsafeIndexArith (ast.Div RoundDown)) [x1, x2, x3]) (NUM (mlint.smallnum_div_str n1 n2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexArith_str env x1 x2 (↑n1) (↑n2) x3 witness _ ↑(mlint.smallnum_div_str n1 n2 witness) h g w
  have hx := (index_in_bounds_num_div (some (32 * strlen witness)) n1 n2).mpr hp
  refine ⟨hp.1,hp.2.1,hx.2.2.1,?_⟩
  have hn : (n2 : Int) ≠ 0 := Int.ofNat_ne_zero.mpr hp.2.2
  simp [mlint.smallnum_div_str, do_arith, MAP, the_Litv_IntLit, int_div, hp.2.2, Int.fdiv_eq_ediv_of_nonneg]

/- HOL4: Eval env x1 (NUM n1) ⇒
  Eval env x2 (NUM n2) ⇒
  Eval env x3 (STRING_TYPE witness) ⇒
  PRECONDITION
    (index_in_bounds (SOME (32 * strlen witness)) (&n1) ∧ index_in_bounds (SOME (32 * strlen witness)) (&n2) ∧ n2 ≠ 0) ⇒
  Eval env (App (UnsafeIndexArith (Mod RoundDown)) [x1; x2; x3]) (NUM (smallnum_mod_str n1 n2 witness)) -/
theorem Eval_smallnum_mod_str (env : sem_env v) (x1 x2 : exp) (n1 n2 : Nat) (x3 : exp) (witness : mlstring) :
    Eval env x1 (NUM n1) →
    Eval env x2 (NUM n2) →
    Eval env x3 (STRING_TYPE witness) →
    PRECONDITION
    (index_in_bounds (some (32 * strlen witness)) (int_of_num n1) ∧ index_in_bounds (some (32 * strlen witness)) (int_of_num n2) ∧ n2 ≠ 0) →
    Eval env (App (UnsafeIndexArith (ast.Mod RoundDown)) [x1, x2, x3]) (NUM (mlint.smallnum_mod_str n1 n2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexArith_str env x1 x2 (↑n1) (↑n2) x3 witness _ ↑(mlint.smallnum_mod_str n1 n2 witness) h g w
  have hx := (index_in_bounds_num_mod (some (32 * strlen witness)) n1 n2).mpr hp
  refine ⟨hp.1,hp.2.1,hx.2.2.1,?_⟩
  have hn : (n2 : Int) ≠ 0 := Int.ofNat_ne_zero.mpr hp.2.2
  simp [mlint.smallnum_mod_str, do_arith, MAP, the_Litv_IntLit, int_mod, hp.2.2, Int.fmod_eq_emod_of_nonneg]

/- HOL4: Eval env x1 (NUM n1) ⇒
  Eval env x2 (NUM n2) ⇒
  Eval env x3 (STRING_TYPE witness) ⇒
  PRECONDITION (index_in_bounds (SOME (32 * strlen witness)) (&n1) ∧ index_in_bounds (SOME (32 * strlen witness)) (&n2)) ⇒
  Eval env (App (UnsafeIndexTest (Compare Lt)) [x1; x2; x3]) (BOOL (smallnum_lt_str n1 n2 witness)) -/
theorem Eval_smallnum_lt_str (env : sem_env v) (x1 x2 : exp) (n1 n2 : Nat) (x3 : exp) (witness : mlstring) :
    Eval env x1 (NUM n1) →
    Eval env x2 (NUM n2) →
    Eval env x3 (STRING_TYPE witness) →
    PRECONDITION (index_in_bounds (some (32 * strlen witness)) (int_of_num n1) ∧ index_in_bounds (some (32 * strlen witness)) (int_of_num n2)) →
    Eval env (App (UnsafeIndexTest (Compare Lt)) [x1, x2, x3]) (BOOL (mlint.smallnum_lt_str n1 n2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexTest_str env x1 x2 (↑n1) (↑n2) x3 witness _ (mlint.smallnum_lt_str n1 n2 witness) h g w
  refine ⟨hp.1,hp.2,?_⟩
  simp [mlint.smallnum_lt_str, do_test, dest_Litv, semanticPrimitives.int_cmp]

/- HOL4: Eval env x1 (NUM n1) ⇒
  Eval env x2 (NUM n2) ⇒
  Eval env x3 (STRING_TYPE witness) ⇒
  PRECONDITION (index_in_bounds (SOME (32 * strlen witness)) (&n1) ∧ index_in_bounds (SOME (32 * strlen witness)) (&n2)) ⇒
  Eval env (App (UnsafeIndexTest (Compare Leq)) [x1; x2; x3]) (BOOL (smallnum_le_str n1 n2 witness)) -/
theorem Eval_smallnum_le_str (env : sem_env v) (x1 x2 : exp) (n1 n2 : Nat) (x3 : exp) (witness : mlstring) :
    Eval env x1 (NUM n1) →
    Eval env x2 (NUM n2) →
    Eval env x3 (STRING_TYPE witness) →
    PRECONDITION (index_in_bounds (some (32 * strlen witness)) (int_of_num n1) ∧ index_in_bounds (some (32 * strlen witness)) (int_of_num n2)) →
    Eval env (App (UnsafeIndexTest (Compare Leq)) [x1, x2, x3]) (BOOL (mlint.smallnum_le_str n1 n2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexTest_str env x1 x2 (↑n1) (↑n2) x3 witness _ (mlint.smallnum_le_str n1 n2 witness) h g w
  refine ⟨hp.1,hp.2,?_⟩
  simp [mlint.smallnum_le_str, do_test, dest_Litv, semanticPrimitives.int_cmp]

/- HOL4: Eval env x1 (NUM n1) ⇒
  Eval env x2 (NUM n2) ⇒
  Eval env x3 (STRING_TYPE witness) ⇒
  PRECONDITION (index_in_bounds (SOME (32 * strlen witness)) (&n1) ∧ index_in_bounds (SOME (32 * strlen witness)) (&n2)) ⇒
  Eval env (App (UnsafeIndexTest (Compare Gt)) [x1; x2; x3]) (BOOL (smallnum_gt_str n1 n2 witness)) -/
theorem Eval_smallnum_gt_str (env : sem_env v) (x1 x2 : exp) (n1 n2 : Nat) (x3 : exp) (witness : mlstring) :
    Eval env x1 (NUM n1) →
    Eval env x2 (NUM n2) →
    Eval env x3 (STRING_TYPE witness) →
    PRECONDITION (index_in_bounds (some (32 * strlen witness)) (int_of_num n1) ∧ index_in_bounds (some (32 * strlen witness)) (int_of_num n2)) →
    Eval env (App (UnsafeIndexTest (Compare Gt)) [x1, x2, x3]) (BOOL (mlint.smallnum_gt_str n1 n2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexTest_str env x1 x2 (↑n1) (↑n2) x3 witness _ (mlint.smallnum_gt_str n1 n2 witness) h g w
  refine ⟨hp.1,hp.2,?_⟩
  simp [mlint.smallnum_gt_str, do_test, dest_Litv, semanticPrimitives.int_cmp]

/- HOL4: Eval env x1 (NUM n1) ⇒
  Eval env x2 (NUM n2) ⇒
  Eval env x3 (STRING_TYPE witness) ⇒
  PRECONDITION (index_in_bounds (SOME (32 * strlen witness)) (&n1) ∧ index_in_bounds (SOME (32 * strlen witness)) (&n2)) ⇒
  Eval env (App (UnsafeIndexTest (Compare Geq)) [x1; x2; x3]) (BOOL (smallnum_ge_str n1 n2 witness)) -/
theorem Eval_smallnum_ge_str (env : sem_env v) (x1 x2 : exp) (n1 n2 : Nat) (x3 : exp) (witness : mlstring) :
    Eval env x1 (NUM n1) →
    Eval env x2 (NUM n2) →
    Eval env x3 (STRING_TYPE witness) →
    PRECONDITION (index_in_bounds (some (32 * strlen witness)) (int_of_num n1) ∧ index_in_bounds (some (32 * strlen witness)) (int_of_num n2)) →
    Eval env (App (UnsafeIndexTest (Compare Geq)) [x1, x2, x3]) (BOOL (mlint.smallnum_ge_str n1 n2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexTest_str env x1 x2 (↑n1) (↑n2) x3 witness _ (mlint.smallnum_ge_str n1 n2 witness) h g w
  refine ⟨hp.1,hp.2,?_⟩
  simp [mlint.smallnum_ge_str, do_test, dest_Litv, semanticPrimitives.int_cmp]

/- HOL4: Eval env x1 (NUM n1) ⇒
  Eval env x2 (NUM n2) ⇒
  Eval env x3 (STRING_TYPE witness) ⇒
  PRECONDITION (index_in_bounds (SOME (32 * strlen witness)) (&n1) ∧ index_in_bounds (SOME (32 * strlen witness)) (&n2)) ⇒
  Eval env (App (UnsafeIndexTest Equal) [x1; x2; x3]) (BOOL (smallnum_eq_str n1 n2 witness)) -/
theorem Eval_smallnum_eq_str (env : sem_env v) (x1 x2 : exp) (n1 n2 : Nat) (x3 : exp) (witness : mlstring) :
    Eval env x1 (NUM n1) →
    Eval env x2 (NUM n2) →
    Eval env x3 (STRING_TYPE witness) →
    PRECONDITION (index_in_bounds (some (32 * strlen witness)) (int_of_num n1) ∧ index_in_bounds (some (32 * strlen witness)) (int_of_num n2)) →
    Eval env (App (UnsafeIndexTest ast.Equal) [x1, x2, x3]) (BOOL (mlint.smallnum_eq_str n1 n2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexTest_str env x1 x2 (↑n1) (↑n2) x3 witness _ (mlint.smallnum_eq_str n1 n2 witness) h g w
  refine ⟨hp.1,hp.2,?_⟩
  simp [mlint.smallnum_eq_str, do_test, do_eq, lit_same_type, check_type, Int.ofNat_inj]

/- HOL4: Eval env x1 (INT i1) ⇒
  Eval env x2 (INT i2) ⇒
  PRECONDITION (index_in_bounds NONE i1 ∧ index_in_bounds NONE i2 ∧ index_in_bounds NONE (i1 + i2)) ⇒
  Eval env (App (UnsafeIndexArith Add) [x1; x2]) (INT (smallint_add i1 i2)) -/
theorem Eval_smallint_add (env : sem_env v) (x1 x2 : exp) (i1 i2 : Int) :
    Eval env x1 (INT i1) →
    Eval env x2 (INT i2) →
    PRECONDITION (index_in_bounds none i1 ∧ index_in_bounds none i2 ∧ index_in_bounds none (i1 + i2)) →
    Eval env (App (UnsafeIndexArith ast.Add) [x1, x2]) (INT (mlint.smallint_add i1 i2)) := by
  intro h g hp
  apply Eval_UnsafeIndexArith env x1 x2 i1 i2 _ (mlint.smallint_add i1 i2) h g
  refine ⟨hp.1,hp.2.1,hp.2.2,?_⟩
  simp [mlint.smallint_add, do_arith, MAP, the_Litv_IntLit]

/- HOL4: Eval env x1 (INT i1) ⇒
  Eval env x2 (INT i2) ⇒
  PRECONDITION (index_in_bounds NONE i1 ∧ index_in_bounds NONE i2 ∧ index_in_bounds NONE (i1 − i2)) ⇒
  Eval env (App (UnsafeIndexArith Sub) [x1; x2]) (INT (smallint_sub i1 i2)) -/
theorem Eval_smallint_sub (env : sem_env v) (x1 x2 : exp) (i1 i2 : Int) :
    Eval env x1 (INT i1) →
    Eval env x2 (INT i2) →
    PRECONDITION (index_in_bounds none i1 ∧ index_in_bounds none i2 ∧ index_in_bounds none (i1 - i2)) →
    Eval env (App (UnsafeIndexArith ast.Sub) [x1, x2]) (INT (mlint.smallint_sub i1 i2)) := by
  intro h g hp
  apply Eval_UnsafeIndexArith env x1 x2 i1 i2 _ (mlint.smallint_sub i1 i2) h g
  refine ⟨hp.1,hp.2.1,hp.2.2,?_⟩
  simp [mlint.smallint_sub, do_arith, MAP, the_Litv_IntLit]

/- HOL4: Eval env x1 (INT i1) ⇒
  Eval env x2 (INT i2) ⇒
  PRECONDITION (index_in_bounds NONE i1 ∧ index_in_bounds NONE i2 ∧ index_in_bounds NONE (i1 * i2)) ⇒
  Eval env (App (UnsafeIndexArith Mul) [x1; x2]) (INT (smallint_mul i1 i2)) -/
theorem Eval_smallint_mul (env : sem_env v) (x1 x2 : exp) (i1 i2 : Int) :
    Eval env x1 (INT i1) →
    Eval env x2 (INT i2) →
    PRECONDITION (index_in_bounds none i1 ∧ index_in_bounds none i2 ∧ index_in_bounds none (i1 * i2)) →
    Eval env (App (UnsafeIndexArith ast.Mul) [x1, x2]) (INT (mlint.smallint_mul i1 i2)) := by
  intro h g hp
  apply Eval_UnsafeIndexArith env x1 x2 i1 i2 _ (mlint.smallint_mul i1 i2) h g
  refine ⟨hp.1,hp.2.1,hp.2.2,?_⟩
  simp [mlint.smallint_mul, do_arith, MAP, the_Litv_IntLit]

/- HOL4: Eval env x1 (INT i1) ⇒
  Eval env x2 (INT i2) ⇒
  PRECONDITION (index_in_bounds NONE i1 ∧ index_in_bounds NONE i2 ∧ index_in_bounds NONE (i1 / i2) ∧ i2 ≠ 0) ⇒
  Eval env (App (UnsafeIndexArith (Div RoundDown)) [x1; x2]) (INT (smallint_div i1 i2)) -/
theorem Eval_smallint_div (env : sem_env v) (x1 x2 : exp) (i1 i2 : Int) :
    Eval env x1 (INT i1) →
    Eval env x2 (INT i2) →
    PRECONDITION (index_in_bounds none i1 ∧ index_in_bounds none i2 ∧ index_in_bounds none (int_div i1 i2) ∧ i2 ≠ 0) →
    Eval env (App (UnsafeIndexArith (ast.Div RoundDown)) [x1, x2]) (INT (mlint.smallint_div i1 i2)) := by
  intro h g hp
  apply Eval_UnsafeIndexArith env x1 x2 i1 i2 _ (mlint.smallint_div i1 i2) h g
  refine ⟨hp.1,hp.2.1,hp.2.2.1,?_⟩
  have hn : i2 ≠ 0 := hp.2.2.2
  simp [mlint.smallint_div, do_arith, MAP, the_Litv_IntLit, hn]

/- HOL4: Eval env x1 (INT i1) ⇒
  Eval env x2 (INT i2) ⇒
  PRECONDITION (index_in_bounds NONE i1 ∧ index_in_bounds NONE i2 ∧ i2 ≠ 0) ⇒
  Eval env (App (UnsafeIndexArith (Mod RoundDown)) [x1; x2]) (INT (smallint_mod i1 i2)) -/
theorem Eval_smallint_mod (env : sem_env v) (x1 x2 : exp) (i1 i2 : Int) :
    Eval env x1 (INT i1) →
    Eval env x2 (INT i2) →
    PRECONDITION (index_in_bounds none i1 ∧ index_in_bounds none i2 ∧ i2 ≠ 0) →
    Eval env (App (UnsafeIndexArith (ast.Mod RoundDown)) [x1, x2]) (INT (mlint.smallint_mod i1 i2)) := by
  intro h g hp
  apply Eval_UnsafeIndexArith env x1 x2 i1 i2 _ (mlint.smallint_mod i1 i2) h g
  have hx := (index_in_bounds_mod none i1 i2).mpr hp
  refine ⟨hp.1,hp.2.1,hx.2.2.1,?_⟩
  have hn : i2 ≠ 0 := hp.2.2
  simp [mlint.smallint_mod, do_arith, MAP, the_Litv_IntLit, hn]

/- HOL4: Eval env x1 (INT i1) ⇒
  Eval env x2 (INT i2) ⇒
  PRECONDITION (index_in_bounds NONE i1 ∧ index_in_bounds NONE i2) ⇒
  Eval env (App (UnsafeIndexTest (Compare Lt)) [x1; x2]) (BOOL (smallint_lt i1 i2)) -/
theorem Eval_smallint_lt (env : sem_env v) (x1 x2 : exp) (i1 i2 : Int) :
    Eval env x1 (INT i1) →
    Eval env x2 (INT i2) →
    PRECONDITION (index_in_bounds none i1 ∧ index_in_bounds none i2) →
    Eval env (App (UnsafeIndexTest (Compare Lt)) [x1, x2]) (BOOL (mlint.smallint_lt i1 i2)) := by
  intro h g hp
  apply Eval_UnsafeIndexTest env x1 x2 i1 i2 _ (mlint.smallint_lt i1 i2) h g
  refine ⟨hp.1,hp.2,?_⟩
  simp [mlint.smallint_lt, do_test, dest_Litv, semanticPrimitives.int_cmp]

/- HOL4: Eval env x1 (INT i1) ⇒
  Eval env x2 (INT i2) ⇒
  PRECONDITION (index_in_bounds NONE i1 ∧ index_in_bounds NONE i2) ⇒
  Eval env (App (UnsafeIndexTest (Compare Leq)) [x1; x2]) (BOOL (smallint_le i1 i2)) -/
theorem Eval_smallint_le (env : sem_env v) (x1 x2 : exp) (i1 i2 : Int) :
    Eval env x1 (INT i1) →
    Eval env x2 (INT i2) →
    PRECONDITION (index_in_bounds none i1 ∧ index_in_bounds none i2) →
    Eval env (App (UnsafeIndexTest (Compare Leq)) [x1, x2]) (BOOL (mlint.smallint_le i1 i2)) := by
  intro h g hp
  apply Eval_UnsafeIndexTest env x1 x2 i1 i2 _ (mlint.smallint_le i1 i2) h g
  refine ⟨hp.1,hp.2,?_⟩
  simp [mlint.smallint_le, do_test, dest_Litv, semanticPrimitives.int_cmp]

/- HOL4: Eval env x1 (INT i1) ⇒
  Eval env x2 (INT i2) ⇒
  PRECONDITION (index_in_bounds NONE i1 ∧ index_in_bounds NONE i2) ⇒
  Eval env (App (UnsafeIndexTest (Compare Gt)) [x1; x2]) (BOOL (smallint_gt i1 i2)) -/
theorem Eval_smallint_gt (env : sem_env v) (x1 x2 : exp) (i1 i2 : Int) :
    Eval env x1 (INT i1) →
    Eval env x2 (INT i2) →
    PRECONDITION (index_in_bounds none i1 ∧ index_in_bounds none i2) →
    Eval env (App (UnsafeIndexTest (Compare Gt)) [x1, x2]) (BOOL (mlint.smallint_gt i1 i2)) := by
  intro h g hp
  apply Eval_UnsafeIndexTest env x1 x2 i1 i2 _ (mlint.smallint_gt i1 i2) h g
  refine ⟨hp.1,hp.2,?_⟩
  simp [mlint.smallint_gt, do_test, dest_Litv, semanticPrimitives.int_cmp]

/- HOL4: Eval env x1 (INT i1) ⇒
  Eval env x2 (INT i2) ⇒
  PRECONDITION (index_in_bounds NONE i1 ∧ index_in_bounds NONE i2) ⇒
  Eval env (App (UnsafeIndexTest (Compare Geq)) [x1; x2]) (BOOL (smallint_ge i1 i2)) -/
theorem Eval_smallint_ge (env : sem_env v) (x1 x2 : exp) (i1 i2 : Int) :
    Eval env x1 (INT i1) →
    Eval env x2 (INT i2) →
    PRECONDITION (index_in_bounds none i1 ∧ index_in_bounds none i2) →
    Eval env (App (UnsafeIndexTest (Compare Geq)) [x1, x2]) (BOOL (mlint.smallint_ge i1 i2)) := by
  intro h g hp
  apply Eval_UnsafeIndexTest env x1 x2 i1 i2 _ (mlint.smallint_ge i1 i2) h g
  refine ⟨hp.1,hp.2,?_⟩
  simp [mlint.smallint_ge, do_test, dest_Litv, semanticPrimitives.int_cmp]

/- HOL4: Eval env x1 (INT i1) ⇒
  Eval env x2 (INT i2) ⇒
  PRECONDITION (index_in_bounds NONE i1 ∧ index_in_bounds NONE i2) ⇒
  Eval env (App (UnsafeIndexTest Equal) [x1; x2]) (BOOL (smallint_eq i1 i2)) -/
theorem Eval_smallint_eq (env : sem_env v) (x1 x2 : exp) (i1 i2 : Int) :
    Eval env x1 (INT i1) →
    Eval env x2 (INT i2) →
    PRECONDITION (index_in_bounds none i1 ∧ index_in_bounds none i2) →
    Eval env (App (UnsafeIndexTest ast.Equal) [x1, x2]) (BOOL (mlint.smallint_eq i1 i2)) := by
  intro h g hp
  apply Eval_UnsafeIndexTest env x1 x2 i1 i2 _ (mlint.smallint_eq i1 i2) h g
  refine ⟨hp.1,hp.2,?_⟩
  simp [mlint.smallint_eq, do_test, do_eq, lit_same_type, check_type]

/- HOL4: Eval env x1 (INT i1) ⇒
  Eval env x2 (INT i2) ⇒
  Eval env x3 (VECTOR_TYPE a witness) ⇒
  PRECONDITION
    (index_in_bounds (SOME (256 * length witness)) i1 ∧ index_in_bounds (SOME (256 * length witness)) i2 ∧
     index_in_bounds (SOME (256 * length witness)) (i1 + i2)) ⇒
  Eval env (App (UnsafeIndexArith Add) [x1; x2; x3]) (INT (smallint_add_vec i1 i2 witness)) -/
theorem Eval_smallint_add_vec (env : sem_env v)
    (x1 x2 : exp)
    (i1 i2 : Int)
    (x3 : exp)
    (a : α → v → Prop)
    (witness : regexp_compiler.vector α) :
    Eval env x1 (INT i1) →
    Eval env x2 (INT i2) →
    Eval env x3 (VECTOR_TYPE a witness) →
    PRECONDITION
    (index_in_bounds (some (256 * regexp_compiler.length witness)) i1 ∧ index_in_bounds (some (256 * regexp_compiler.length witness)) i2 ∧
    index_in_bounds (some (256 * regexp_compiler.length witness)) (i1 + i2)) →
    Eval env (App (UnsafeIndexArith ast.Add) [x1, x2, x3]) (INT (mlint.smallint_add_vec i1 i2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexArith_vec env x1 x2 i1 i2 x3 a witness _ (mlint.smallint_add_vec i1 i2 witness) h g w
  refine ⟨hp.1,hp.2.1,hp.2.2,?_⟩
  simp [mlint.smallint_add_vec, do_arith, MAP, the_Litv_IntLit]

/- HOL4: Eval env x1 (INT i1) ⇒
  Eval env x2 (INT i2) ⇒
  Eval env x3 (VECTOR_TYPE a witness) ⇒
  PRECONDITION
    (index_in_bounds (SOME (256 * length witness)) i1 ∧ index_in_bounds (SOME (256 * length witness)) i2 ∧
     index_in_bounds (SOME (256 * length witness)) (i1 − i2)) ⇒
  Eval env (App (UnsafeIndexArith Sub) [x1; x2; x3]) (INT (smallint_sub_vec i1 i2 witness)) -/
theorem Eval_smallint_sub_vec (env : sem_env v)
    (x1 x2 : exp)
    (i1 i2 : Int)
    (x3 : exp)
    (a : α → v → Prop)
    (witness : regexp_compiler.vector α) :
    Eval env x1 (INT i1) →
    Eval env x2 (INT i2) →
    Eval env x3 (VECTOR_TYPE a witness) →
    PRECONDITION
    (index_in_bounds (some (256 * regexp_compiler.length witness)) i1 ∧ index_in_bounds (some (256 * regexp_compiler.length witness)) i2 ∧
    index_in_bounds (some (256 * regexp_compiler.length witness)) (i1 - i2)) →
    Eval env (App (UnsafeIndexArith ast.Sub) [x1, x2, x3]) (INT (mlint.smallint_sub_vec i1 i2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexArith_vec env x1 x2 i1 i2 x3 a witness _ (mlint.smallint_sub_vec i1 i2 witness) h g w
  refine ⟨hp.1,hp.2.1,hp.2.2,?_⟩
  simp [mlint.smallint_sub_vec, do_arith, MAP, the_Litv_IntLit]

/- HOL4: Eval env x1 (INT i1) ⇒
  Eval env x2 (INT i2) ⇒
  Eval env x3 (VECTOR_TYPE a witness) ⇒
  PRECONDITION
    (index_in_bounds (SOME (256 * length witness)) i1 ∧ index_in_bounds (SOME (256 * length witness)) i2 ∧
     index_in_bounds (SOME (256 * length witness)) (i1 * i2)) ⇒
  Eval env (App (UnsafeIndexArith Mul) [x1; x2; x3]) (INT (smallint_mul_vec i1 i2 witness)) -/
theorem Eval_smallint_mul_vec (env : sem_env v)
    (x1 x2 : exp)
    (i1 i2 : Int)
    (x3 : exp)
    (a : α → v → Prop)
    (witness : regexp_compiler.vector α) :
    Eval env x1 (INT i1) →
    Eval env x2 (INT i2) →
    Eval env x3 (VECTOR_TYPE a witness) →
    PRECONDITION
    (index_in_bounds (some (256 * regexp_compiler.length witness)) i1 ∧ index_in_bounds (some (256 * regexp_compiler.length witness)) i2 ∧
    index_in_bounds (some (256 * regexp_compiler.length witness)) (i1 * i2)) →
    Eval env (App (UnsafeIndexArith ast.Mul) [x1, x2, x3]) (INT (mlint.smallint_mul_vec i1 i2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexArith_vec env x1 x2 i1 i2 x3 a witness _ (mlint.smallint_mul_vec i1 i2 witness) h g w
  refine ⟨hp.1,hp.2.1,hp.2.2,?_⟩
  simp [mlint.smallint_mul_vec, do_arith, MAP, the_Litv_IntLit]

/- HOL4: Eval env x1 (INT i1) ⇒
  Eval env x2 (INT i2) ⇒
  Eval env x3 (VECTOR_TYPE a witness) ⇒
  PRECONDITION
    (index_in_bounds (SOME (256 * length witness)) i1 ∧ index_in_bounds (SOME (256 * length witness)) i2 ∧
     index_in_bounds (SOME (256 * length witness)) (i1 / i2) ∧ i2 ≠ 0) ⇒
  Eval env (App (UnsafeIndexArith (Div RoundDown)) [x1; x2; x3]) (INT (smallint_div_vec i1 i2 witness)) -/
theorem Eval_smallint_div_vec (env : sem_env v)
    (x1 x2 : exp)
    (i1 i2 : Int)
    (x3 : exp)
    (a : α → v → Prop)
    (witness : regexp_compiler.vector α) :
    Eval env x1 (INT i1) →
    Eval env x2 (INT i2) →
    Eval env x3 (VECTOR_TYPE a witness) →
    PRECONDITION
    (index_in_bounds (some (256 * regexp_compiler.length witness)) i1 ∧ index_in_bounds (some (256 * regexp_compiler.length witness)) i2 ∧
    index_in_bounds (some (256 * regexp_compiler.length witness)) (int_div i1 i2) ∧ i2 ≠ 0) →
    Eval env (App (UnsafeIndexArith (ast.Div RoundDown)) [x1, x2, x3]) (INT (mlint.smallint_div_vec i1 i2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexArith_vec env x1 x2 i1 i2 x3 a witness _ (mlint.smallint_div_vec i1 i2 witness) h g w
  refine ⟨hp.1,hp.2.1,hp.2.2.1,?_⟩
  have hn : i2 ≠ 0 := hp.2.2.2
  simp [mlint.smallint_div_vec, do_arith, MAP, the_Litv_IntLit, hn]

/- HOL4: Eval env x1 (INT i1) ⇒
  Eval env x2 (INT i2) ⇒
  Eval env x3 (VECTOR_TYPE a witness) ⇒
  PRECONDITION
    (index_in_bounds (SOME (256 * length witness)) i1 ∧ index_in_bounds (SOME (256 * length witness)) i2 ∧ i2 ≠ 0) ⇒
  Eval env (App (UnsafeIndexArith (Mod RoundDown)) [x1; x2; x3]) (INT (smallint_mod_vec i1 i2 witness)) -/
theorem Eval_smallint_mod_vec (env : sem_env v)
    (x1 x2 : exp)
    (i1 i2 : Int)
    (x3 : exp)
    (a : α → v → Prop)
    (witness : regexp_compiler.vector α) :
    Eval env x1 (INT i1) →
    Eval env x2 (INT i2) →
    Eval env x3 (VECTOR_TYPE a witness) →
    PRECONDITION
    (index_in_bounds (some (256 * regexp_compiler.length witness)) i1 ∧ index_in_bounds (some (256 * regexp_compiler.length witness)) i2 ∧ i2 ≠ 0) →
    Eval env (App (UnsafeIndexArith (ast.Mod RoundDown)) [x1, x2, x3]) (INT (mlint.smallint_mod_vec i1 i2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexArith_vec env x1 x2 i1 i2 x3 a witness _ (mlint.smallint_mod_vec i1 i2 witness) h g w
  have hx := (index_in_bounds_mod (some (256 * regexp_compiler.length witness)) i1 i2).mpr hp
  refine ⟨hp.1,hp.2.1,hx.2.2.1,?_⟩
  have hn : i2 ≠ 0 := hp.2.2
  simp [mlint.smallint_mod_vec, do_arith, MAP, the_Litv_IntLit, hn]

/- HOL4: Eval env x1 (INT i1) ⇒
  Eval env x2 (INT i2) ⇒
  Eval env x3 (VECTOR_TYPE a witness) ⇒
  PRECONDITION (index_in_bounds (SOME (256 * length witness)) i1 ∧ index_in_bounds (SOME (256 * length witness)) i2) ⇒
  Eval env (App (UnsafeIndexTest (Compare Lt)) [x1; x2; x3]) (BOOL (smallint_lt_vec i1 i2 witness)) -/
theorem Eval_smallint_lt_vec (env : sem_env v)
    (x1 x2 : exp)
    (i1 i2 : Int)
    (x3 : exp)
    (a : α → v → Prop)
    (witness : regexp_compiler.vector α) :
    Eval env x1 (INT i1) →
    Eval env x2 (INT i2) →
    Eval env x3 (VECTOR_TYPE a witness) →
    PRECONDITION (index_in_bounds (some (256 * regexp_compiler.length witness)) i1 ∧ index_in_bounds (some (256 * regexp_compiler.length witness)) i2) →
    Eval env (App (UnsafeIndexTest (Compare Lt)) [x1, x2, x3]) (BOOL (mlint.smallint_lt_vec i1 i2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexTest_vec env x1 x2 i1 i2 x3 a witness _ (mlint.smallint_lt_vec i1 i2 witness) h g w
  refine ⟨hp.1,hp.2,?_⟩
  simp [mlint.smallint_lt_vec, do_test, dest_Litv, semanticPrimitives.int_cmp]

/- HOL4: Eval env x1 (INT i1) ⇒
  Eval env x2 (INT i2) ⇒
  Eval env x3 (VECTOR_TYPE a witness) ⇒
  PRECONDITION (index_in_bounds (SOME (256 * length witness)) i1 ∧ index_in_bounds (SOME (256 * length witness)) i2) ⇒
  Eval env (App (UnsafeIndexTest (Compare Leq)) [x1; x2; x3]) (BOOL (smallint_le_vec i1 i2 witness)) -/
theorem Eval_smallint_le_vec (env : sem_env v)
    (x1 x2 : exp)
    (i1 i2 : Int)
    (x3 : exp)
    (a : α → v → Prop)
    (witness : regexp_compiler.vector α) :
    Eval env x1 (INT i1) →
    Eval env x2 (INT i2) →
    Eval env x3 (VECTOR_TYPE a witness) →
    PRECONDITION (index_in_bounds (some (256 * regexp_compiler.length witness)) i1 ∧ index_in_bounds (some (256 * regexp_compiler.length witness)) i2) →
    Eval env (App (UnsafeIndexTest (Compare Leq)) [x1, x2, x3]) (BOOL (mlint.smallint_le_vec i1 i2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexTest_vec env x1 x2 i1 i2 x3 a witness _ (mlint.smallint_le_vec i1 i2 witness) h g w
  refine ⟨hp.1,hp.2,?_⟩
  simp [mlint.smallint_le_vec, do_test, dest_Litv, semanticPrimitives.int_cmp]

/- HOL4: Eval env x1 (INT i1) ⇒
  Eval env x2 (INT i2) ⇒
  Eval env x3 (VECTOR_TYPE a witness) ⇒
  PRECONDITION (index_in_bounds (SOME (256 * length witness)) i1 ∧ index_in_bounds (SOME (256 * length witness)) i2) ⇒
  Eval env (App (UnsafeIndexTest (Compare Gt)) [x1; x2; x3]) (BOOL (smallint_gt_vec i1 i2 witness)) -/
theorem Eval_smallint_gt_vec (env : sem_env v)
    (x1 x2 : exp)
    (i1 i2 : Int)
    (x3 : exp)
    (a : α → v → Prop)
    (witness : regexp_compiler.vector α) :
    Eval env x1 (INT i1) →
    Eval env x2 (INT i2) →
    Eval env x3 (VECTOR_TYPE a witness) →
    PRECONDITION (index_in_bounds (some (256 * regexp_compiler.length witness)) i1 ∧ index_in_bounds (some (256 * regexp_compiler.length witness)) i2) →
    Eval env (App (UnsafeIndexTest (Compare Gt)) [x1, x2, x3]) (BOOL (mlint.smallint_gt_vec i1 i2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexTest_vec env x1 x2 i1 i2 x3 a witness _ (mlint.smallint_gt_vec i1 i2 witness) h g w
  refine ⟨hp.1,hp.2,?_⟩
  simp [mlint.smallint_gt_vec, do_test, dest_Litv, semanticPrimitives.int_cmp]

/- HOL4: Eval env x1 (INT i1) ⇒
  Eval env x2 (INT i2) ⇒
  Eval env x3 (VECTOR_TYPE a witness) ⇒
  PRECONDITION (index_in_bounds (SOME (256 * length witness)) i1 ∧ index_in_bounds (SOME (256 * length witness)) i2) ⇒
  Eval env (App (UnsafeIndexTest (Compare Geq)) [x1; x2; x3]) (BOOL (smallint_ge_vec i1 i2 witness)) -/
theorem Eval_smallint_ge_vec (env : sem_env v)
    (x1 x2 : exp)
    (i1 i2 : Int)
    (x3 : exp)
    (a : α → v → Prop)
    (witness : regexp_compiler.vector α) :
    Eval env x1 (INT i1) →
    Eval env x2 (INT i2) →
    Eval env x3 (VECTOR_TYPE a witness) →
    PRECONDITION (index_in_bounds (some (256 * regexp_compiler.length witness)) i1 ∧ index_in_bounds (some (256 * regexp_compiler.length witness)) i2) →
    Eval env (App (UnsafeIndexTest (Compare Geq)) [x1, x2, x3]) (BOOL (mlint.smallint_ge_vec i1 i2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexTest_vec env x1 x2 i1 i2 x3 a witness _ (mlint.smallint_ge_vec i1 i2 witness) h g w
  refine ⟨hp.1,hp.2,?_⟩
  simp [mlint.smallint_ge_vec, do_test, dest_Litv, semanticPrimitives.int_cmp]

/- HOL4: Eval env x1 (INT i1) ⇒
  Eval env x2 (INT i2) ⇒
  Eval env x3 (VECTOR_TYPE a witness) ⇒
  PRECONDITION (index_in_bounds (SOME (256 * length witness)) i1 ∧ index_in_bounds (SOME (256 * length witness)) i2) ⇒
  Eval env (App (UnsafeIndexTest Equal) [x1; x2; x3]) (BOOL (smallint_eq_vec i1 i2 witness)) -/
theorem Eval_smallint_eq_vec (env : sem_env v)
    (x1 x2 : exp)
    (i1 i2 : Int)
    (x3 : exp)
    (a : α → v → Prop)
    (witness : regexp_compiler.vector α) :
    Eval env x1 (INT i1) →
    Eval env x2 (INT i2) →
    Eval env x3 (VECTOR_TYPE a witness) →
    PRECONDITION (index_in_bounds (some (256 * regexp_compiler.length witness)) i1 ∧ index_in_bounds (some (256 * regexp_compiler.length witness)) i2) →
    Eval env (App (UnsafeIndexTest ast.Equal) [x1, x2, x3]) (BOOL (mlint.smallint_eq_vec i1 i2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexTest_vec env x1 x2 i1 i2 x3 a witness _ (mlint.smallint_eq_vec i1 i2 witness) h g w
  refine ⟨hp.1,hp.2,?_⟩
  simp [mlint.smallint_eq_vec, do_test, do_eq, lit_same_type, check_type]

/- HOL4: Eval env x1 (INT i1) ⇒
  Eval env x2 (INT i2) ⇒
  Eval env x3 (STRING_TYPE witness) ⇒
  PRECONDITION
    (index_in_bounds (SOME (32 * strlen witness)) i1 ∧ index_in_bounds (SOME (32 * strlen witness)) i2 ∧
     index_in_bounds (SOME (32 * strlen witness)) (i1 + i2)) ⇒
  Eval env (App (UnsafeIndexArith Add) [x1; x2; x3]) (INT (smallint_add_str i1 i2 witness)) -/
theorem Eval_smallint_add_str (env : sem_env v) (x1 x2 : exp) (i1 i2 : Int) (x3 : exp) (witness : mlstring) :
    Eval env x1 (INT i1) →
    Eval env x2 (INT i2) →
    Eval env x3 (STRING_TYPE witness) →
    PRECONDITION
    (index_in_bounds (some (32 * strlen witness)) i1 ∧ index_in_bounds (some (32 * strlen witness)) i2 ∧
    index_in_bounds (some (32 * strlen witness)) (i1 + i2)) →
    Eval env (App (UnsafeIndexArith ast.Add) [x1, x2, x3]) (INT (mlint.smallint_add_str i1 i2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexArith_str env x1 x2 i1 i2 x3 witness _ (mlint.smallint_add_str i1 i2 witness) h g w
  refine ⟨hp.1,hp.2.1,hp.2.2,?_⟩
  simp [mlint.smallint_add_str, do_arith, MAP, the_Litv_IntLit]

/- HOL4: Eval env x1 (INT i1) ⇒
  Eval env x2 (INT i2) ⇒
  Eval env x3 (STRING_TYPE witness) ⇒
  PRECONDITION
    (index_in_bounds (SOME (32 * strlen witness)) i1 ∧ index_in_bounds (SOME (32 * strlen witness)) i2 ∧
     index_in_bounds (SOME (32 * strlen witness)) (i1 − i2)) ⇒
  Eval env (App (UnsafeIndexArith Sub) [x1; x2; x3]) (INT (smallint_sub_str i1 i2 witness)) -/
theorem Eval_smallint_sub_str (env : sem_env v) (x1 x2 : exp) (i1 i2 : Int) (x3 : exp) (witness : mlstring) :
    Eval env x1 (INT i1) →
    Eval env x2 (INT i2) →
    Eval env x3 (STRING_TYPE witness) →
    PRECONDITION
    (index_in_bounds (some (32 * strlen witness)) i1 ∧ index_in_bounds (some (32 * strlen witness)) i2 ∧
    index_in_bounds (some (32 * strlen witness)) (i1 - i2)) →
    Eval env (App (UnsafeIndexArith ast.Sub) [x1, x2, x3]) (INT (mlint.smallint_sub_str i1 i2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexArith_str env x1 x2 i1 i2 x3 witness _ (mlint.smallint_sub_str i1 i2 witness) h g w
  refine ⟨hp.1,hp.2.1,hp.2.2,?_⟩
  simp [mlint.smallint_sub_str, do_arith, MAP, the_Litv_IntLit]

/- HOL4: Eval env x1 (INT i1) ⇒
  Eval env x2 (INT i2) ⇒
  Eval env x3 (STRING_TYPE witness) ⇒
  PRECONDITION
    (index_in_bounds (SOME (32 * strlen witness)) i1 ∧ index_in_bounds (SOME (32 * strlen witness)) i2 ∧
     index_in_bounds (SOME (32 * strlen witness)) (i1 * i2)) ⇒
  Eval env (App (UnsafeIndexArith Mul) [x1; x2; x3]) (INT (smallint_mul_str i1 i2 witness)) -/
theorem Eval_smallint_mul_str (env : sem_env v) (x1 x2 : exp) (i1 i2 : Int) (x3 : exp) (witness : mlstring) :
    Eval env x1 (INT i1) →
    Eval env x2 (INT i2) →
    Eval env x3 (STRING_TYPE witness) →
    PRECONDITION
    (index_in_bounds (some (32 * strlen witness)) i1 ∧ index_in_bounds (some (32 * strlen witness)) i2 ∧
    index_in_bounds (some (32 * strlen witness)) (i1 * i2)) →
    Eval env (App (UnsafeIndexArith ast.Mul) [x1, x2, x3]) (INT (mlint.smallint_mul_str i1 i2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexArith_str env x1 x2 i1 i2 x3 witness _ (mlint.smallint_mul_str i1 i2 witness) h g w
  refine ⟨hp.1,hp.2.1,hp.2.2,?_⟩
  simp [mlint.smallint_mul_str, do_arith, MAP, the_Litv_IntLit]

/- HOL4: Eval env x1 (INT i1) ⇒
  Eval env x2 (INT i2) ⇒
  Eval env x3 (STRING_TYPE witness) ⇒
  PRECONDITION
    (index_in_bounds (SOME (32 * strlen witness)) i1 ∧ index_in_bounds (SOME (32 * strlen witness)) i2 ∧
     index_in_bounds (SOME (32 * strlen witness)) (i1 / i2) ∧ i2 ≠ 0) ⇒
  Eval env (App (UnsafeIndexArith (Div RoundDown)) [x1; x2; x3]) (INT (smallint_div_str i1 i2 witness)) -/
theorem Eval_smallint_div_str (env : sem_env v) (x1 x2 : exp) (i1 i2 : Int) (x3 : exp) (witness : mlstring) :
    Eval env x1 (INT i1) →
    Eval env x2 (INT i2) →
    Eval env x3 (STRING_TYPE witness) →
    PRECONDITION
    (index_in_bounds (some (32 * strlen witness)) i1 ∧ index_in_bounds (some (32 * strlen witness)) i2 ∧
    index_in_bounds (some (32 * strlen witness)) (int_div i1 i2) ∧ i2 ≠ 0) →
    Eval env (App (UnsafeIndexArith (ast.Div RoundDown)) [x1, x2, x3]) (INT (mlint.smallint_div_str i1 i2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexArith_str env x1 x2 i1 i2 x3 witness _ (mlint.smallint_div_str i1 i2 witness) h g w
  refine ⟨hp.1,hp.2.1,hp.2.2.1,?_⟩
  have hn : i2 ≠ 0 := hp.2.2.2
  simp [mlint.smallint_div_str, do_arith, MAP, the_Litv_IntLit, hn]

/- HOL4: Eval env x1 (INT i1) ⇒
  Eval env x2 (INT i2) ⇒
  Eval env x3 (STRING_TYPE witness) ⇒
  PRECONDITION
    (index_in_bounds (SOME (32 * strlen witness)) i1 ∧ index_in_bounds (SOME (32 * strlen witness)) i2 ∧ i2 ≠ 0) ⇒
  Eval env (App (UnsafeIndexArith (Mod RoundDown)) [x1; x2; x3]) (INT (smallint_mod_str i1 i2 witness)) -/
theorem Eval_smallint_mod_str (env : sem_env v) (x1 x2 : exp) (i1 i2 : Int) (x3 : exp) (witness : mlstring) :
    Eval env x1 (INT i1) →
    Eval env x2 (INT i2) →
    Eval env x3 (STRING_TYPE witness) →
    PRECONDITION
    (index_in_bounds (some (32 * strlen witness)) i1 ∧ index_in_bounds (some (32 * strlen witness)) i2 ∧ i2 ≠ 0) →
    Eval env (App (UnsafeIndexArith (ast.Mod RoundDown)) [x1, x2, x3]) (INT (mlint.smallint_mod_str i1 i2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexArith_str env x1 x2 i1 i2 x3 witness _ (mlint.smallint_mod_str i1 i2 witness) h g w
  have hx := (index_in_bounds_mod (some (32 * strlen witness)) i1 i2).mpr hp
  refine ⟨hp.1,hp.2.1,hx.2.2.1,?_⟩
  have hn : i2 ≠ 0 := hp.2.2
  simp [mlint.smallint_mod_str, do_arith, MAP, the_Litv_IntLit, hn]

/- HOL4: Eval env x1 (INT i1) ⇒
  Eval env x2 (INT i2) ⇒
  Eval env x3 (STRING_TYPE witness) ⇒
  PRECONDITION (index_in_bounds (SOME (32 * strlen witness)) i1 ∧ index_in_bounds (SOME (32 * strlen witness)) i2) ⇒
  Eval env (App (UnsafeIndexTest (Compare Lt)) [x1; x2; x3]) (BOOL (smallint_lt_str i1 i2 witness)) -/
theorem Eval_smallint_lt_str (env : sem_env v) (x1 x2 : exp) (i1 i2 : Int) (x3 : exp) (witness : mlstring) :
    Eval env x1 (INT i1) →
    Eval env x2 (INT i2) →
    Eval env x3 (STRING_TYPE witness) →
    PRECONDITION (index_in_bounds (some (32 * strlen witness)) i1 ∧ index_in_bounds (some (32 * strlen witness)) i2) →
    Eval env (App (UnsafeIndexTest (Compare Lt)) [x1, x2, x3]) (BOOL (mlint.smallint_lt_str i1 i2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexTest_str env x1 x2 i1 i2 x3 witness _ (mlint.smallint_lt_str i1 i2 witness) h g w
  refine ⟨hp.1,hp.2,?_⟩
  simp [mlint.smallint_lt_str, do_test, dest_Litv, semanticPrimitives.int_cmp]

/- HOL4: Eval env x1 (INT i1) ⇒
  Eval env x2 (INT i2) ⇒
  Eval env x3 (STRING_TYPE witness) ⇒
  PRECONDITION (index_in_bounds (SOME (32 * strlen witness)) i1 ∧ index_in_bounds (SOME (32 * strlen witness)) i2) ⇒
  Eval env (App (UnsafeIndexTest (Compare Leq)) [x1; x2; x3]) (BOOL (smallint_le_str i1 i2 witness)) -/
theorem Eval_smallint_le_str (env : sem_env v) (x1 x2 : exp) (i1 i2 : Int) (x3 : exp) (witness : mlstring) :
    Eval env x1 (INT i1) →
    Eval env x2 (INT i2) →
    Eval env x3 (STRING_TYPE witness) →
    PRECONDITION (index_in_bounds (some (32 * strlen witness)) i1 ∧ index_in_bounds (some (32 * strlen witness)) i2) →
    Eval env (App (UnsafeIndexTest (Compare Leq)) [x1, x2, x3]) (BOOL (mlint.smallint_le_str i1 i2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexTest_str env x1 x2 i1 i2 x3 witness _ (mlint.smallint_le_str i1 i2 witness) h g w
  refine ⟨hp.1,hp.2,?_⟩
  simp [mlint.smallint_le_str, do_test, dest_Litv, semanticPrimitives.int_cmp]

/- HOL4: Eval env x1 (INT i1) ⇒
  Eval env x2 (INT i2) ⇒
  Eval env x3 (STRING_TYPE witness) ⇒
  PRECONDITION (index_in_bounds (SOME (32 * strlen witness)) i1 ∧ index_in_bounds (SOME (32 * strlen witness)) i2) ⇒
  Eval env (App (UnsafeIndexTest (Compare Gt)) [x1; x2; x3]) (BOOL (smallint_gt_str i1 i2 witness)) -/
theorem Eval_smallint_gt_str (env : sem_env v) (x1 x2 : exp) (i1 i2 : Int) (x3 : exp) (witness : mlstring) :
    Eval env x1 (INT i1) →
    Eval env x2 (INT i2) →
    Eval env x3 (STRING_TYPE witness) →
    PRECONDITION (index_in_bounds (some (32 * strlen witness)) i1 ∧ index_in_bounds (some (32 * strlen witness)) i2) →
    Eval env (App (UnsafeIndexTest (Compare Gt)) [x1, x2, x3]) (BOOL (mlint.smallint_gt_str i1 i2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexTest_str env x1 x2 i1 i2 x3 witness _ (mlint.smallint_gt_str i1 i2 witness) h g w
  refine ⟨hp.1,hp.2,?_⟩
  simp [mlint.smallint_gt_str, do_test, dest_Litv, semanticPrimitives.int_cmp]

/- HOL4: Eval env x1 (INT i1) ⇒
  Eval env x2 (INT i2) ⇒
  Eval env x3 (STRING_TYPE witness) ⇒
  PRECONDITION (index_in_bounds (SOME (32 * strlen witness)) i1 ∧ index_in_bounds (SOME (32 * strlen witness)) i2) ⇒
  Eval env (App (UnsafeIndexTest (Compare Geq)) [x1; x2; x3]) (BOOL (smallint_ge_str i1 i2 witness)) -/
theorem Eval_smallint_ge_str (env : sem_env v) (x1 x2 : exp) (i1 i2 : Int) (x3 : exp) (witness : mlstring) :
    Eval env x1 (INT i1) →
    Eval env x2 (INT i2) →
    Eval env x3 (STRING_TYPE witness) →
    PRECONDITION (index_in_bounds (some (32 * strlen witness)) i1 ∧ index_in_bounds (some (32 * strlen witness)) i2) →
    Eval env (App (UnsafeIndexTest (Compare Geq)) [x1, x2, x3]) (BOOL (mlint.smallint_ge_str i1 i2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexTest_str env x1 x2 i1 i2 x3 witness _ (mlint.smallint_ge_str i1 i2 witness) h g w
  refine ⟨hp.1,hp.2,?_⟩
  simp [mlint.smallint_ge_str, do_test, dest_Litv, semanticPrimitives.int_cmp]

/- HOL4: Eval env x1 (INT i1) ⇒
  Eval env x2 (INT i2) ⇒
  Eval env x3 (STRING_TYPE witness) ⇒
  PRECONDITION (index_in_bounds (SOME (32 * strlen witness)) i1 ∧ index_in_bounds (SOME (32 * strlen witness)) i2) ⇒
  Eval env (App (UnsafeIndexTest Equal) [x1; x2; x3]) (BOOL (smallint_eq_str i1 i2 witness)) -/
theorem Eval_smallint_eq_str (env : sem_env v) (x1 x2 : exp) (i1 i2 : Int) (x3 : exp) (witness : mlstring) :
    Eval env x1 (INT i1) →
    Eval env x2 (INT i2) →
    Eval env x3 (STRING_TYPE witness) →
    PRECONDITION (index_in_bounds (some (32 * strlen witness)) i1 ∧ index_in_bounds (some (32 * strlen witness)) i2) →
    Eval env (App (UnsafeIndexTest ast.Equal) [x1, x2, x3]) (BOOL (mlint.smallint_eq_str i1 i2 witness)) := by
  intro h g w hp
  apply Eval_UnsafeIndexTest_str env x1 x2 i1 i2 x3 witness _ (mlint.smallint_eq_str i1 i2 witness) h g w
  refine ⟨hp.1,hp.2,?_⟩
  simp [mlint.smallint_eq_str, do_test, do_eq, lit_same_type, check_type]

/- HOL4: IsTypeRep v_a a ==> IsTypeRep (VECTOR_v v_a) (VECTOR_TYPE a) -/
theorem IsTypeRep_VECTOR (v_a : α → v) (a : α → v → Prop) :
    IsTypeRep v_a a → IsTypeRep (VECTOR_v v_a) (VECTOR_TYPE a) := by
  intro h w
  cases w with
  | Vector xs =>
    rw [VECTOR_TYPE,VECTOR_v]
    refine ⟨_,rfl,by simp,?_⟩
    induction xs <;> simp_all [LIST_REL,IsTypeRep]

/- HOL4: !env x1 x2 a n v.
     Eval env x1 (VECTOR_TYPE a v) ==>
     Eval env x2 (NUM n) ==>
     n < length v ==>
     Eval env (App Vsub [x1; x2]) (a (sub v n)) -/
theorem Eval_sub [Nonempty α] :
    ∀ env x1 x2 (a : α → v → Prop) n v,
    Eval env x1 (VECTOR_TYPE a v) → Eval env x2 (NUM n) → n < regexp_compiler.length v → Eval env (App Vsub [x1, x2]) (a (regexp_compiler.sub v n)) := by
  intro e x y a n w h g hn
  apply binary h g (by simp [Regular])
  rintro u _ hu rfl
  cases w with
  | Vector xs =>
    obtain ⟨ys,rfl,he,hr⟩ := hu
    change n < xs.length at hn
    have hlt : n < LENGTH ys := by unfold LENGTH; rwa [← he]
    refine ⟨EL n ys,listEl hr hn,?_⟩
    intro r f
    change (if (n : Int) < 0 then some ((r,f),Rerr (Rraise sub_exn_v)) else
      if Num (ABS ↑n) ≥ LENGTH ys then some ((r,f),Rerr (Rraise sub_exn_v)) else
        some ((r,f),Rval (EL (Num (ABS ↑n)) ys))) = _
    simp [ABS,numCast,show ¬(↑n : Int) < 0 by omega,Nat.not_le.mpr hlt]

/- HOL4: !env x1 x2 a n v.
     Eval env x1 (VECTOR_TYPE a v) ==>
     Eval env x2 (NUM n) ==>
     n < length v ==>
     Eval env (App Vsub_unsafe [x1; x2]) (a (sub_unsafe v n)) -/
theorem Eval_sub_unsafe [Nonempty α] :
    ∀ env x1 x2 (a : α → v → Prop) n v,
    Eval env x1 (VECTOR_TYPE a v) →
    Eval env x2 (NUM n) →
    n < regexp_compiler.length v →
    Eval env (App Vsub_unsafe [x1, x2]) (a (mlvector.sub_unsafe v n)) := by
  intro e x y a n w h g hn
  apply binary h g (by simp [Regular])
  rintro u _ hu rfl
  cases w with
  | Vector xs =>
    obtain ⟨ys,rfl,he,hr⟩ := hu
    change n < xs.length at hn
    have hlt : n < LENGTH ys := by unfold LENGTH; rwa [← he]
    refine ⟨EL n ys,listEl hr hn,?_⟩
    intro r f
    change (if 0 ≤ (n : Int) ∧ Num ↑n < LENGTH ys then some ((r,f),Rval (EL (Num ↑n) ys)) else none) = _
    simp [numCast,hlt]

/- HOL4: !env x1 x2 x3 a v off len.
     Eval env x1 (VECTOR_TYPE a v) ==>
     Eval env x2 (NUM off) ==>
     Eval env x3 (NUM len) ==>
     off + len <= length v ==>
     Eval env (App CopyVecVec [x1; x2; x3])
       (VECTOR_TYPE a (subvector v off len)) -/
theorem Eval_subvector :
    ∀ env x1 x2 x3 (a : α → v → Prop) v off len,
    Eval env x1 (VECTOR_TYPE a v) →
    Eval env x2 (NUM off) →
    Eval env x3 (NUM len) →
    off + len ≤ regexp_compiler.length v →
    Eval env (App CopyVecVec [x1, x2, x3]) (VECTOR_TYPE a (mlvector.subvector v off len)) := by
  intro e x y z a w i n h g f hn
  apply ternary h g f (by simp [Regular])
  rintro u _ _ hu rfl rfl
  cases w with
  | Vector xs =>
    obtain ⟨ys,rfl,hl,hr⟩ := hu
    have ht := sliceRel hr i n
    refine ⟨Vectorv ((ys.drop i).take n),?_,?_⟩
    · rw [mlvector.subvector,VECTOR_TYPE]
      exact ⟨_,rfl,listLen ht,ht⟩
    · intro r ff
      change some ((r,ff),match copy_array (ys,↑i) ↑n none with
        | none => Rerr (Rraise sub_exn_v)
        | some cs => Rval (Vectorv cs)) = _
      rw [copySlice (show i+n ≤ ys.length by rw [← hl]; exact hn)]

/- HOL4: !env x1 a l.
     Eval env x1 (LIST_TYPE a l) ==>
     Eval env (App VfromList [x1]) (VECTOR_TYPE a (Vector l)) -/
theorem Eval_vector :
    ∀ env x1 (a : α → v → Prop) l, Eval env x1 (LIST_TYPE a l) → Eval env (App VfromList [x1]) (VECTOR_TYPE a (regexp_compiler.Vector l)) := by
  intro e x a l h
  apply unary h (by simp [Regular])
  intro u hu
  obtain ⟨ys,he,_,hr⟩ := listRep hu
  refine ⟨Vectorv ys,by rw [VECTOR_TYPE]; exact ⟨_,rfl,listLen hr,hr⟩,?_⟩
  intro r f
  change (match v_to_list u with | some vs => some ((r,f),Rval (Vectorv vs)) | none => none) = _
  rw [he]

/- HOL4: !xs v ys.
     LIST_TYPE a xs v /\
     v_to_list v = SOME ys ==>
       LIST_TYPE a xs (list_to_v ys) -/
theorem list_to_v_LIST_TYPE (a : α → v → Prop) :
    ∀ xs v ys, LIST_TYPE a xs v ∧ v_to_list v = some ys → LIST_TYPE a xs (list_to_v ys) := by
  rintro xs u ys ⟨h,g⟩
  obtain ⟨zs,hz,he,_⟩ := listRep h
  rw [g] at hz
  cases hz
  rwa [← he]

/- HOL4: !xs ys x y.
     LIST_TYPE a x (list_to_v xs) /\
     LIST_TYPE a y (list_to_v ys) ==>
       LIST_TYPE a (x ++ y) (list_to_v (xs ++ ys)) -/
theorem list_to_v_LIST_TYPE_APPEND (a : α → v → Prop) :
    ∀ xs ys x y, LIST_TYPE a x (list_to_v xs) ∧ LIST_TYPE a y (list_to_v ys) → LIST_TYPE a (x ++ y) (list_to_v (xs ++ ys)) := by
  intro xs ys x
  induction x generalizing xs with
  | nil =>
    rintro y ⟨h,g⟩
    cases xs <;> simp_all [LIST_TYPE,list_to_v]
  | cons w x ih =>
    rintro y ⟨h,g⟩
    cases xs with
    | nil => simp [list_to_v,LIST_TYPE] at h
    | cons u xs =>
      rw [LIST_TYPE,list_to_v] at h
      obtain ⟨_,_,he,hw,hx⟩ := h
      cases he
      rw [List.cons_append,LIST_TYPE]
      exact ⟨u,list_to_v (xs ++ ys),rfl,hw,ih xs y ⟨hx,g⟩⟩

/- HOL4: !x v.
     LIST_TYPE a x v ==> ?xs. v_to_list v = SOME xs -/
theorem v_to_list_LIST_TYPE (a : α → v → Prop) :
    ∀ x v, LIST_TYPE a x v → ∃ xs, v_to_list v = some xs := by
  intro x u h
  obtain ⟨ys,g,_⟩ := listRep h
  exact ⟨ys,g⟩

/- HOL4: !env x1 x2 a l1 l2.
     Eval env x2 (LIST_TYPE a l1) ==>
     Eval env x1 (LIST_TYPE a l2) ==>
     Eval env (App ListAppend [x2;x1]) (LIST_TYPE a (l1 ++ l2)) -/
theorem Eval_ListAppend :
    ∀ env x1 x2 (a : α → v → Prop) l1 l2,
    Eval env x2 (LIST_TYPE a l1) →
    Eval env x1 (LIST_TYPE a l2) →
    Eval env (App ListAppend [x2, x1]) (LIST_TYPE a (l1 ++ l2)) := by
  intro e x y a l m h g
  apply binary h g (by simp [Regular])
  intro u w hu hw
  obtain ⟨xs,hx,ex,_⟩ := listRep hu
  obtain ⟨ys,hy,ey,_⟩ := listRep hw
  rw [ex] at hu
  rw [ey] at hw
  refine ⟨_,list_to_v_LIST_TYPE_APPEND a xs ys l m ⟨hu,hw⟩,?_⟩
  intro r f
  change (match v_to_list u, v_to_list w with
    | some as',some bs => some ((r,f), Rval (list_to_v (as' ++ bs)))
    | _,_ => none) = _
  rw [hx,hy]

/- HOL4: !env x1 x2 a n v.
      Eval env x1 (VECTOR_TYPE a v) ==>
      Eval env (App Vlength [x1]) (NUM (length v)) -/
theorem Eval_length {γ : Type} :
    ∀ env x1 (x2 : β) (a : α → v → Prop) (n : γ) v, Eval env x1 (VECTOR_TYPE a v) → Eval env (App Vlength [x1]) (NUM (regexp_compiler.length v)) := by
  intro e x _ a _ w h
  apply unary h (by simp [Regular])
  intro u hu
  cases w with
  | Vector xs =>
    obtain ⟨ys,rfl,he,_⟩ := hu
    simp only [regexp_compiler.length,he]
    exact ⟨_,rfl,fun _ _ => rfl⟩

/- HOL4: Eval env x1 (UNIT_TYPE u) ==>
    Eval env x2 ((a:'a -> v -> bool) y) ==>
    Eval env (Mat x1 [(Pcon NONE [], x2)]) (a (force_unit_type u y)) -/
theorem Eval_force_unit_type (env : sem_env v) (x1 x2 : exp) (a : α → v → Prop) (y : α) (u : Unit) :
    Eval env x1 (UNIT_TYPE u) → Eval env x2 (a y) → Eval env (Mat x1 [(Pcon none [],x2)]) (a (force_unit_type u y)) := by
  intro h g rs po
  obtain ⟨_,m,p,he,rfl⟩ := h rs po
  obtain ⟨z,l,q,⟨_,j,k,hz⟩,pz⟩ := g (rs ++ m) p
  obtain ⟨i,hi⟩ := run he j
  rw [List.append_assoc] at hz
  refine ⟨z,m ++ l,q,⟨rfl,i,k,?_⟩,pz⟩
  rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.1, hi]
  simp only [MAP,List.map_cons,List.map_nil,HD,UNIT_v,can_pmatch_all,pmatch,
    pmatch_list,List.length_nil,LENGTH,if_true,reduceCtorEq,if_false,evaluate_match_def.2,pat_bindings,
    pats_bindings,ALL_DISTINCT]
  have hh : nsAppend (alist_to_ns ([] : List (varN × v))) env.v = env.v := by
    cases env.v <;> simp [nsAppend,alist_to_ns]
  rw [hh]
  exact hz

/- HOL4: Eval env x1 (INT i1) ==>
    Eval env x2 (INT i2) ==>
    Eval env (App ConfigGC [x1; x2]) (UNIT_TYPE (force_gc_to_run i1 i2)) -/
theorem Eval_force_gc_to_run (env : sem_env v) (x1 x2 : exp) (i1 i2 : Int) :
    Eval env x1 (INT i1) → Eval env x2 (INT i2) → Eval env (App ConfigGC [x1, x2]) (UNIT_TYPE (force_gc_to_run i1 i2)) := by
  intro h g
  apply binary h g (by simp [Regular])
  rintro _ _ rfl rfl
  exact ⟨_,rfl,fun _ _ => rfl⟩

/- HOL4: Eval env x (a i) ==>
    Eval env (Let (SOME «a») x
             (Let (SOME «n») (Lit (IntLit ^two_pow_64))
             (Let NONE (App Aalloc [Var (Short «n»); Var (Short «n»)])
               (Var (Short «a»))))) (a (force_out_of_memory_error i)) -/
theorem Eval_force_out_of_memory_error (env : sem_env v) (x : exp) (a : α → v → Prop) (i : α) :
    Eval env x (a i) →
    Eval env
    (Let (some (mlit "a")) x
    (Let (some (mlit "n")) (Lit (IntLit 18446744073709551616))
    (Let none (App Aalloc [Var (Short (mlit "n")), Var (Short (mlit "n"))]) (Var (Short (mlit "a"))))))
    (a (force_out_of_memory_error i)) := by
  intro h
  apply letEval h
  intro w hw
  apply letEval (Eval_Val_INT _ 18446744073709551616)
  rintro _ rfl
  apply letEval (bigAlloc (localInt (mlit "n") (write (mlit "a") w env) 18446744073709551616) (by decide))
  intro _ _
  change Eval (write (mlit "n") _ (write (mlit "a") w env)) _ _
  apply varIff.mpr
  refine ⟨w,?_,hw⟩
  have hne : mlit "n" ≠ mlit "a" := by
    intro he
    have ht := congrArg (fun s => (explode s).map ORD) he
    simp only [mlit,explode_implode] at ht
    revert ht
    decide
  rw [lookupWrite,if_neg hne,lookupWrite,if_pos rfl]

/- HOL4: Eval env x (STRING_TYPE s) ==>
   Eval env (App (FFI «») [x; App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
     (UNIT_TYPE (empty_ffi s)) -/
theorem Eval_empty_ffi (env : sem_env v) (x : exp) (s : mlstring) :
    Eval env x (STRING_TYPE s) →
    Eval env (App (FFI (mlit "")) [x, App Aw8alloc [Lit (IntLit 0), Lit (Word8 0)]]) (UNIT_TYPE (empty_ffi s)) := by
  intro h rs po
  obtain ⟨_,m,p,he,rfl⟩ := h (rs ++ [W8array []]) po
  rw [List.append_assoc] at he
  have hr := consRun (bytesRun env rs po) (run he)
  have g := allocRun (es := [x, App Aw8alloc [Lit (IntLit 0),Lit (Word8 0)]])
    (vs := [STRING_v s,Loc True rs.length]) (o := FFI (mlit "")) (extra := [])
    (by simp [Regular]) hr (by rw [List.append_nil]; exact ffiEmpty s rs m _)
  rw [List.append_nil] at g
  exact ⟨_,_,_,g,rfl⟩

/- HOL4: Eval env x (a a1) ==>
   Eval env y (b b1) ==>
   Eval env (Let NONE x y) (b (pure_seq a1 b1)) -/
theorem Eval_pure_seq (env : sem_env v)
    (x : exp)
    (y : exp)
    (a : α → v → Prop)
    (b : β → v → Prop)
    (a1 : α)
    (b1 : β) :
    Eval env x (a a1) → Eval env y (b b1) → Eval env (Let none x y) (b (pure_seq a1 b1)) := by
  intro h g
  exact letEval h (fun _ _ => g)

/- HOL4: ∀sa.
    Eval env exp (a x) ∧ (∀v. a x v ⇒ check_shape env.c dsa v) ⇒
    Eval env (Assert exp dsa) (a (assert_shape sa x)) -/
theorem Eval_Assert (env : sem_env v) (exp : exp) (a : α → v → Prop) (x : α) (dsa : shape_assert) :
    ∀ sa, Eval env exp (a x) ∧ (∀ v, a x v → check_shape env.c dsa v) → Eval env (Assert exp dsa) (a (assert_shape sa x)) := by
  rintro sa ⟨h,g⟩ rs po
  obtain ⟨w,m,p,⟨_,i,j,he⟩,hw⟩ := h rs po
  refine ⟨w,m,p,⟨rfl,i,j,?_⟩,hw⟩
  rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,he]
  simp only [HD,if_pos (g w hw)]

/- HOL4: check_shape c AnyA v -/
theorem check_shape_AnyA (c : «namespace» modN conN (Nat × stamp)) (v : v) :
    check_shape c AnyA v := by
  simp [check_shape]

/- HOL4: INT i v ⇒ check_shape c (PrimA IntT) v -/
theorem INT_check_shape (c : «namespace» modN conN (Nat × stamp)) (i : Int) (v : v) :
    INT i v → check_shape c (PrimA IntT) v := by
  rintro rfl
  simp [check_shape, check_type, INT_v]

/- HOL4: NUM n v ⇒ check_shape c (PrimA IntT) v -/
theorem NUM_check_shape (c : «namespace» modN conN (Nat × stamp)) (n : Nat) (v : v) :
    NUM n v → check_shape c (PrimA IntT) v := by
  rintro rfl
  simp [check_shape, check_type, NUM_v]

/- HOL4: BOOL b v ⇒ check_shape c (PrimA BoolT) v -/
theorem BOOL_check_shape (c : «namespace» modN conN (Nat × stamp)) (b : Prop) (v : v) :
    BOOL b v → check_shape c (PrimA BoolT) v := by
  rintro rfl
  by_cases h : b <;> simp [check_shape, check_type, BOOL_v,h]

/- HOL4: CHAR ch v ⇒ check_shape c (PrimA CharT) v -/
theorem CHAR_check_shape (c : «namespace» modN conN (Nat × stamp)) (ch : char) (v : v) :
    CHAR ch v → check_shape c (PrimA CharT) v := by
  rintro rfl
  simp [check_shape, check_type, CHAR_v]

/- HOL4: STRING_TYPE str v ⇒ check_shape c (PrimA StrT) v -/
theorem STRING_TYPE_check_shape (c : «namespace» modN conN (Nat × stamp)) (str : mlstring) (v : v) :
    STRING_TYPE str v → check_shape c (PrimA StrT) v := by
  rintro rfl
  simp [check_shape, check_type, STRING_v]

/- HOL4: (∀x v. a x v ⇒ check_shape c sa v) ⇒
  ∀l v. LIST_TYPE a l v ⇒ check_shape c (ListA sa) v -/
theorem LIST_TYPE_check_shape (c : «namespace» modN conN (Nat × stamp)) (a : α → v → Prop) (sa : shape_assert) :
    (∀ x v, a x v → check_shape c sa v) → ∀ l v, LIST_TYPE a l v → check_shape c (ListA sa) v := by
  intro f l u h
  obtain ⟨ys,he,hu,hr⟩ := listRep h
  rw [check_shape,he]
  clear he h hu
  induction l generalizing ys with
  | nil => cases ys <;> simp_all [LIST_REL,EVERY]
  | cons x xs ih =>
    cases ys with
    | nil => simp [LIST_REL] at hr
    | cons y ys =>
      rw [LIST_REL] at hr
      exact ⟨f _ _ hr.1,ih _ hr.2⟩

/- HOL4: (∀x v. a x v ⇒ check_shape c sa v) ⇒
  (∀y v. b y v ⇒ check_shape c sb v) ⇒
  ∀p v. PAIR_TYPE a b p v ⇒ check_shape c (TupleA [sa; sb]) v -/
theorem PAIR_TYPE_check_shape (c : «namespace» modN conN (Nat × stamp))
    (a : α → v → Prop)
    (b : β → v → Prop)
    (sa sb : shape_assert) :
    (∀ x v, a x v → check_shape c sa v) →
    (∀ y v, b y v → check_shape c sb v) →
    ∀ p v, PAIR_TYPE a b p v → check_shape c (TupleA [sa, sb]) v := by
  intro f g p w
  rintro ⟨x,y,rfl,hx,hy⟩
  simp only [check_shape, check_shapes]
  exact ⟨f _ _ hx,g _ _ hy,trivial⟩

/- HOL4: nsLookup c cn = SOME (n, stamp) ∧
  v = Conv (SOME stamp') vs ∧ same_type stamp stamp' ∧
  (same_ctor stamp stamp' ⇒ LENGTH vs = n) ⇒
  check_shape c (ConsA cn) v -/
theorem check_shape_ConsA (c : «namespace» modN conN (Nat × stamp))
    (cn : «namespace».id modN conN)
    (n : Nat)
    (stamp stamp' : semanticPrimitives.stamp)
    (vs : List v)
    (v : v) :
    nsLookup c cn = some (n,stamp) ∧ v = Conv (some stamp') vs ∧ same_type stamp stamp' ∧
    (same_ctor stamp stamp' → LENGTH vs = n) →
    check_shape c (ConsA cn) v := by
  rintro ⟨h,rfl,hs,hc⟩
  rw [check_shape,con_arity,h]
  simp only [pmatch,h,hs,Aux.REPLICATE_eq,LENGTH,List.length_replicate,true_and,if_true]
  by_cases he : same_ctor stamp stamp'
  · simp [he,← hc he,← Aux.REPLICATE_eq,anyMatch]
  · simp [he]

/- HOL4: !b1 b2 b3. (b1 /\ b2 ==> b3) ==> b1 ==> PreImp b2 b3 -/
theorem IMP_PreImp :
    ∀ b1 b2 b3, (b1 ∧ b2 → b3) → b1 → PreImp b2 b3 := by
  exact fun _ _ _ h a b => h ⟨a,b⟩

/- HOL4: !f. UNCURRY f = \x. case x of (x,y) => f x y -/
theorem UNCURRY1 {γ : Type} :
    ∀ f : α → β → γ, UNCURRY f = fun x => match x with | (u,y) => f u y := by
  intro f
  funext p
  cases p
  rfl

/- HOL4: !x y f. pair_CASE x f y  = pair_CASE x (\z1 z2. f z1 z2 y) -/
theorem UNCURRY2 {γ δ : Type} :
    ∀ (x : α × β) (y : γ) (f : α → β → γ → δ),
      pair_CASE x f y = pair_CASE x (fun z1 z2 => f z1 z2 y) := by
  intros
  rfl

/- HOL4: (∀f. UNCURRY f = (λx'. case x' of (x,y) => f x y)) ∧ (∀x y f. pair_CASE x f y = case x of (z1,z2) => f z1 z2 y) ∧
  ∀y x f. pair_CASE (x,y) f = f x y -/
theorem UNCURRY_SIMP {γ δ : Type} :
    (∀ f : α → β → γ, UNCURRY f = fun x' => match x' with | (x,y) => f x y) ∧
    (∀ (x : α × β) (y : γ) (f : α → β → γ → δ),
      pair_CASE x f y = (match x with | (z1,z2) => f z1 z2 y)) ∧
    ∀ (y : β) (x : α) (f : α → β → γ), pair_CASE (x,y) f = f x y := by
  refine ⟨UNCURRY1,?_,fun _ _ _ => rfl⟩
  rintro ⟨_,_⟩ _ _
  rfl

/- HOL4: num_CASE = \n b f. if n = 0 then b else f (n-1) -/
theorem num_case_thm :
    @num_CASE α = (fun n b f => if n = 0 then b else f (n - 1)) := by
  rfl

/- HOL4: !P Q. (!x. P x ==> Q x) ==> (!x. P x) ==> (!x. Q x) -/
theorem PUSH_FORALL_INTO_IMP :
    ∀ P Q : α → Prop, (∀ x, P x → Q x) → (∀ x, P x) → ∀ x, Q x := by
  exact fun _ _ h g x => h x (g x)

/- HOL4: Eval env False_ast (BOOL FALSE) -/
theorem Eval_Val_BOOL_FALSE (env : sem_env v) :
    Eval env (App (Test (Compare Lt) IntT) [Lit (IntLit 0), Lit (IntLit 0)]) (BOOL FALSE) := by
  exact Eval_Val_BOOL_F env

/- HOL4: Eval env True_ast (BOOL TRUE) -/
theorem Eval_Val_BOOL_TRUE (env : sem_env v) :
    Eval env (App (Test (Compare Leq) IntT) [Lit (IntLit 0), Lit (IntLit 0)]) (BOOL TRUE) := by
  exact Eval_Val_BOOL_T env

/- HOL4: !ys x. MEM x ys = MEMBER x ys -/
theorem MEM_EQ_MEMBER :
    ∀ (ys : List α) x, MEM x ys = MEMBER x ys := by
  exact fun _ _ => rfl

/- HOL4: (MEM = MEMBER) /\ (MEM x = MEMBER x) /\ (MEM x ys = MEMBER x ys) -/
theorem MEMBER_INTRO (x : α) (ys : List α) :
    (@MEM β = @MEMBER β) ∧ (MEM x = MEMBER x) ∧ (MEM x ys ↔ MEMBER x ys) := by
  exact ⟨rfl,rfl,Iff.rfl⟩

/- HOL4: !funs n x env name env1.
      (lookup_cons name (write n x env) = lookup_cons name env) /\
      (lookup_cons name (write_rec funs env1 env) = lookup_cons name env) -/
theorem lookup_cons_write :
    ∀ funs n x env name env1,
    lookup_cons name (write n x env) = lookup_cons name env ∧
    lookup_cons name (write_rec funs env1 env) = lookup_cons name env := by
  intro fs n x e name e1
  refine ⟨rfl,?_⟩
  unfold write_rec
  generalize fs = l
  suffices ∀ xs : List (varN × varN × ast.exp),
      lookup_cons name (xs.foldr (fun f z => write f.1 (Recclosure e1 l f.1) z) e) =
      lookup_cons name e from this l
  intro xs
  induction xs <;> simp_all [write,lookup_cons]

/- HOL4: (DISJOINT (set []) s <=> T) /\
    (DISJOINT (set (x::xs)) s <=> ~(x IN s) /\ DISJOINT (set xs) s) -/
theorem DISJOINT_set_SIMP (s : HOL.set α) (x : α) (xs : List α) :
    (DISJOINT (LIST_TO_SET []) s ↔ True) ∧ (DISJOINT (LIST_TO_SET (x::xs)) s ↔ x ∉ s ∧ DISJOINT (LIST_TO_SET xs) s) := by
  simp only [Aux.DISJOINT_iff,LIST_TO_SET,List.mem_cons,List.not_mem_nil]
  change _ ∧ (_ ↔ ¬ s x ∧ _)
  grind

/- HOL4: !xs ys.
      ALL_DISTINCT (MAP FST xs) /\
      EVERY (\y. ~(MEM y (MAP FST ys))) (MAP FST xs) ==>
      (ASHADOW (xs ++ ys) = xs ++ ASHADOW ys) -/
theorem ASHADOW_PREFIX :
    ∀ (xs : List (α × β)) ys,
    ALL_DISTINCT (MAP Prod.fst xs) ∧
    EVERY (fun y => ¬(MEM y (MAP Prod.fst ys))) (MAP Prod.fst xs) →
    (ASHADOW (xs ++ ys) = xs ++ ASHADOW ys) := by
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro ys
    simp only [Aux.ALL_DISTINCT_iff,MAP,List.map_cons,List.nodup_cons,EVERY,MEM]
    rintro ⟨⟨hn,hd⟩,hp,he⟩
    have hf : (xs ++ ys).filter (fun y => decide (x.1 ≠ y.1)) = xs ++ ys := by
      apply List.filter_eq_self.mpr
      intro y hy
      simp only [decide_eq_true_eq]
      intro hh
      rw [hh] at hn hp
      rcases List.mem_append.mp hy with h|h
      · exact hn (List.mem_map_of_mem h)
      · exact hp (List.mem_map_of_mem h)
    rw [List.cons_append,ASHADOW,hf,ih ys ⟨(Aux.ALL_DISTINCT_iff _).mpr hd,he⟩]
    rfl

/- HOL4: !xs y. MEM y (MAP FST (ASHADOW xs)) = MEM y (MAP FST xs) -/
theorem MEM_MAP_ASHADOW :
    ∀ (xs : List (α × β)) y, MEM y (MAP Prod.fst (ASHADOW xs)) = MEM y (MAP Prod.fst xs) := by
  intro xs
  induction xs using ashInd with
  | nil => simp [ASHADOW]
  | cons x xs ih =>
    intro y
    rw [ASHADOW]
    change (y ∈ x.1 :: MAP Prod.fst (ASHADOW _)) = (y ∈ x.1 :: MAP Prod.fst xs)
    simp only [List.mem_cons]
    rw [show (y ∈ MAP Prod.fst (ASHADOW _)) = _ from ih y]
    simp [MAP]
    <;> grind

/- HOL4: !xs. ALL_DISTINCT (MAP FST xs) ==>
         EVERY (\ (x,y,z). ALOOKUP xs x = SOME (y,z)) xs -/
theorem EVERY_ALOOKUP_LEMMA {γ : Type} :
    ∀ xs : List (α × β × γ), ALL_DISTINCT (MAP Prod.fst xs) →
    EVERY (fun (x,y,z) => ALOOKUP xs x = some (y,z)) xs := by
  intro xs
  induction xs with
  | nil => simp [EVERY]
  | cons p xs ih =>
    obtain ⟨x,y,z⟩ := p
    simp only [Aux.ALL_DISTINCT_iff,MAP,List.map_cons,List.nodup_cons]
    rintro ⟨hn,hd⟩
    rw [Aux.EVERY_iff]
    rintro ⟨a,b,c⟩ ha
    rcases List.mem_cons.mp ha with he|he
    · cases he; simp [Aux.ALOOKUP_cons]
    · have hne : x ≠ a := fun e => hn (e.symm ▸ List.mem_map_of_mem he)
      rw [Aux.ALOOKUP_cons,if_neg hne]
      exact (Aux.EVERY_iff _ _).mp (ih ((Aux.ALL_DISTINCT_iff _).mpr hd)) _ he

/- HOL4: !t a q. q <> a ==> (ALOOKUP (FILTER (\y. q <> FST y) t) a = ALOOKUP t a) -/
theorem ALOOKUP_FILTER :
    ∀ (t : List (α × β)) a q, q ≠ a → (ALOOKUP (FILTER (fun y => q ≠ Prod.fst y) t) a = ALOOKUP t a) := by
  intro t a q h
  induction t with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨x,y⟩ := p
    by_cases he : q = x
    · subst x; simp [FILTER,Aux.ALOOKUP_cons,h,ih]
    · simp [FILTER,he,Aux.ALOOKUP_cons,ih]

/- HOL4: !xs a. ALOOKUP (ASHADOW xs) a = ALOOKUP xs a -/
theorem ALOOKUP_ASHADOW :
    ∀ (xs : List (α × β)) a, ALOOKUP (ASHADOW xs) a = ALOOKUP xs a := by
  intro xs
  induction xs using ashInd with
  | nil => simp [ASHADOW]
  | cons x xs ih =>
    intro a
    obtain ⟨k,y⟩ := x
    rw [ASHADOW,Aux.ALOOKUP_cons,Aux.ALOOKUP_cons,ih]
    split
    · rfl
    · rename_i h
      simpa [Aux.FILTER_eq] using ALOOKUP_FILTER xs a k h

/- HOL4: !xs. ALL_DISTINCT (MAP FST (ASHADOW xs)) -/
theorem ALL_DISTINCT_MAP_FST_ASHADOW :
    ∀ xs : List (α × β), ALL_DISTINCT (MAP Prod.fst (ASHADOW xs)) := by
  intro xs
  induction xs using ashInd with
  | nil => simp [ASHADOW,ALL_DISTINCT,MAP]
  | cons x xs ih =>
    rw [ASHADOW]
    change ALL_DISTINCT (x.1 :: MAP Prod.fst (ASHADOW _))
    rw [Aux.ALL_DISTINCT_iff,List.nodup_cons]
    refine ⟨?_,(Aux.ALL_DISTINCT_iff _).mp ih⟩
    change ¬ MEM x.1 (MAP Prod.fst (ASHADOW _))
    rw [MEM_MAP_ASHADOW]
    simp [MEM,MAP]
    <;> grind

/- HOL4: !ds names .
      type_names ds names =
      (FLAT (REVERSE (MAP (\d.
                case d of
                  Dlet _ v6 v7 => []
                | Dletrec _ v8 => []
                | Dmod _ ds => []
                | Dtype _ tds => MAP (\ (tvs,tn,ctors). tn) tds
                | Dtabbrev _ tvs tn t => []
                | Dlocal _ _ => []
                | Dopen _ _ => []
                | Denv _ => []
                | Dexn _ v10 v11 => []) ds))) ++ names -/
theorem type_names_eq :
    ∀ ds names, type_names ds names =
    FLAT (REVERSE (MAP (fun d => match d with
      | Dlet _ _ _ => []
      | Dletrec _ _ => []
      | Dmod _ _ => []
      | Dtype _ tds => MAP (fun (_,tn,_) => tn) tds
      | Dtabbrev _ _ _ _ => []
      | Dlocal _ _ => []
      | Dopen _ _ => []
      | Denv _ => []
      | Dexn _ _ _ => []) ds)) ++ names := by
  intro ds
  induction ds with
  | nil => simp [type_names,FLAT,REVERSE,MAP]
  | cons d ds ih =>
    intro names
    cases d <;> simp [type_names,ih,Aux.FLAT_eq,REVERSE,MAP,List.append_assoc]

/- HOL4: !xs ys n. ~(MEM n (MAP FST ys)) ==>
              (ALOOKUP (xs ++ ys) n = ALOOKUP xs n) -/
theorem lookup_APPEND :
    ∀ (xs : List (α × β)) ys n, ¬(MEM n (MAP Prod.fst ys)) →
    (ALOOKUP (xs ++ ys) n = ALOOKUP xs n) := by
  intro xs ys n hn
  rw [Aux.ALOOKUP_append,(Aux.ALOOKUP_none_iff ys n).mpr hn]
  cases ALOOKUP xs n <;> rfl

/- HOL4: FEVERY P (DRESTRICT (f |+ (x,y)) (COMPL s)) <=>
    (~(x IN s) ==> P (x,y)) /\
    FEVERY P (DRESTRICT f (COMPL (x INSERT s))) -/
theorem FEVERY_DRESTRICT_FUPDATE [Nonempty β] (P : α × β → Prop) (f : fmap α β) (x : α) (y : β) (s : HOL.set α) :
    FEVERY P (DRESTRICT (FUPDATE f (x,y)) (COMPL s)) ↔ (x ∉ s → P (x,y)) ∧ FEVERY P (DRESTRICT f (COMPL (INSERT x s))) := by
  simp only [FEVERY,FDOM,FAPPLY,DRESTRICT,FUPDATE,COMPL,INSERT]
  change _ ↔ (¬ s x → _) ∧ _
  constructor
  · intro h
    constructor
    · intro hn; simpa [hn] using h x
    · intro a ha
      by_cases he : a = x
      · simp [he] at ha
      · simpa [he] using h a (by simpa [he] using ha)
  · rintro ⟨h,g⟩ a ha
    by_cases he : a = x
    · subst a
      by_cases hs : s x
      · simp [hs] at ha
      · simpa [hs] using h hs
    · simpa [he] using g a (by simpa [he] using ha)

/- HOL4: (Q ==> ?x. P x) <=> ?x. Q ==> P x -/
theorem PULL_EXISTS_EXTRA [Nonempty α] (P : α → Prop) (Q : Prop) :
    (Q → ∃ x, P x) ↔ ∃ x, Q → P x := by
  constructor
  · intro h
    by_cases hq : Q
    · obtain ⟨x,hx⟩ := h hq
      exact ⟨x,fun _ => hx⟩
    · exact ⟨Classical.choice ‹Nonempty α›,fun g => False.elim (hq g)⟩
  · rintro ⟨x,h⟩ g
    exact ⟨x,h g⟩

/- HOL4: Eval env (Fun n exp) P <=> P (Closure env n exp) -/
theorem Eval_Fun_rw (env : sem_env v) (exp : exp) (P : v → Prop) (n : mlstring) :
    Eval env (Fun n exp) P ↔ P (Closure env n exp) := by
  exact funIff

/- HOL4: eval_rel s env (Var id) s' r <=>
    ?v. nsLookup env.v id = SOME r ∧ s' = s -/
theorem evaluate_Var_nsLookup [Nonempty β] (s s' : state α)
    (env : sem_env v)
    (r : v)
    (id : «namespace».id modN varN) :
    eval_rel s env (Var id) s' r ↔
    ∃ v : β, nsLookup env.v id = some r ∧ s' = s := by
  constructor
  · rintro ⟨hc,k,j,h⟩
    rw [evaluate_def.2.2.2.2.2.2.1] at h
    cases he : nsLookup env.v id with
    | none => simp [he] at h
    | some u =>
      rw [he] at h
      obtain ⟨eq,hx⟩ := Prod.mk.inj h
      have ht := congrArg (fun t : state α => {t with clock := s.clock}) eq.symm
      exact ⟨Classical.choice ‹Nonempty β›,by simpa using hx,by cases s; cases s'; simp [state.mk.injEq] at ht hc ⊢; grind⟩
  · rintro ⟨_,h,rfl⟩
    exact ⟨rfl,0,0,by rw [evaluate_def.2.2.2.2.2.2.1,h]⟩

/- HOL4: eval_rel s env (Var (Short n)) s' r <=>
    ?v. lookup_var n env = SOME r ∧ s' = s -/
theorem evaluate_Var [Nonempty β] (s s' : state α) (env : sem_env v) (r : v) (n : mlstring) :
    eval_rel s env (Var (Short n)) s' r ↔
    ∃ v : β, lookup_var n env = some r ∧ s' = s := by
  exact evaluate_Var_nsLookup (β := β) s s' env r _

/- HOL4: Eval env (Var id) P <=> case nsLookup env.v id of NONE => F | SOME v => P v -/
theorem Eval_Var_nsLookup (env : sem_env v) (id : «namespace».id modN varN) (P : v → Prop) :
    Eval env (Var id) P ↔ match nsLookup env.v id with | none => False | some v => P v := by
  rw [varIff]
  split <;> simp_all

/- HOL4: Eval env (Var (Short n)) P <=>
   ?v. lookup_var n env = SOME v /\ P v -/
theorem Eval_Var (env : sem_env v) (n : mlstring) (P : v → Prop) :
    Eval env (Var (Short n)) P ↔ ∃ v, lookup_var n env = some v ∧ P v := by
  exact varIff

/- HOL4: Eval cl_env (Fun n exp) P ==>
   ∀name. LOOKUP_VAR name env (Closure cl_env n exp) ==>
   Eval env (Var (Short name)) P -/
theorem Eval_Fun_Var_intro (cl_env : sem_env v) (n : mlstring) (exp : exp) (P : v → Prop) (env : sem_env v) :
    Eval cl_env (Fun n exp) P → ∀ name, LOOKUP_VAR name env (Closure cl_env n exp) → Eval env (Var (Short name)) P := by
  exact fun h name hv => varIff.mpr ⟨_,hv,funIff.mp h⟩

/- HOL4: (!env. LOOKUP_VAR name env v ==> Eval env (Var (Short name)) P) ==> P v -/
theorem Eval_Var_LOOKUP_VAR_elim (name : mlstring) (P : v → Prop) (v : v) :
    (∀ env, LOOKUP_VAR name env v → Eval env (Var (Short name)) P) → P v := by
  intro h
  have g := h (write name v empty_env) (by unfold LOOKUP_VAR lookup_var; rw [lookupWrite, if_pos rfl])
  simpa [varIff,lookupWrite] using g

/- HOL4: PRECONDITION T ⇔ T -/
theorem PRECONDITION_T :
    PRECONDITION True ↔ True := by
  rfl

/- HOL4: (∀(s:'ffi state) env es s1 vs.
     evaluate s env es = (s1,Rval vs) ∧ EVERY no_change_refs es ⇒
     s1.refs = s.refs) ∧
  (∀(s:'ffi state) env v pes errv s1 vs.
     evaluate_match s env v pes errv = (s1,Rval vs) ∧ EVERY no_change_refs (MAP SND pes) ⇒
     s1.refs = s.refs) -/
theorem evaluate_no_change_refs {φ : Type} :
    (∀ (s : state φ) env es s1 vs, evaluate s env es = (s1,Rval vs) ∧ EVERY no_change_refs es → s1.refs = s.refs) ∧
    ∀ (s : state φ) env v pes errv s1 vs,
    evaluate_match s env v pes errv = (s1,Rval vs) ∧ EVERY no_change_refs (MAP Prod.snd pes) → s1.refs = s.refs := by
  apply evaluate_ind (@steady φ) (@steadyMatch φ)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro s e t vs ⟨h,_⟩
    rw [evaluate_def.1] at h; cases h; rfl
  · rintro s e a b l ⟨f,g⟩ t vs ⟨h,hn⟩
    rw [EVERY] at hn
    rw [evaluate_def.2.1] at h
    split at h
    · rename_i u ws he
      split at h
      · rename_i r zs hr
        cases h
        exact (f u ws he _ zs ⟨hr,hn.2⟩).trans (g _ _ ⟨he,by simp [EVERY,hn.1]⟩)
      · cases h
    · cases h
  · rintro s e l t vs ⟨h,_⟩
    rw [evaluate_def.2.2.1] at h; cases h; rfl
  · rintro s e a _ t vs ⟨h,_⟩
    rw [evaluate_def.2.2.2.1] at h; split at h <;> cases h
  · rintro s e a ps _ t vs ⟨_,h⟩; simp [EVERY,no_change_refs] at h
  · rintro s e c xs f t vs ⟨h,hn⟩
    rw [evaluate_def.2.2.2.2.2.1] at h
    split at h
    · rename_i hc
      split at h
      · rename_i u ws he
        have hr := f hc u ws ⟨he,by simpa [EVERY,no_change_refs,REVERSE,Aux.EVERY_iff] using hn⟩
        split at h <;> cases h
        exact hr
      · cases h
    · cases h
  · rintro s e n t vs ⟨h,_⟩
    rw [evaluate_def.2.2.2.2.2.2.1] at h; split at h <;> cases h; rfl
  · rintro s e n a t vs ⟨h,_⟩
    rw [evaluate_def.2.2.2.2.2.2.2.1] at h; cases h; rfl
  · rintro s e o xs ⟨_,_,g⟩ t vs ⟨h,hn⟩
    have ho := (show no_change_refs (App o xs) ∧ True from hn).1
    obtain ⟨ha,hb,hc,hd⟩ := pureOps ho
    rw [evaluate_def.2.2.2.2.2.2.2.2.1] at h
    split at h
    · rename_i u ws he
      have hr := g u ws ⟨he,hd⟩
      rw [if_neg ha,if_neg hb,if_neg hc] at h
      split at h
      · split at h <;> try (cases h; done)
        split at h <;> cases h
        exact hr
      · split at h
        · cases h
        · rename_i rs ff r hg
          have hx := appRefs _ _ _ _ _ _ _ _ ho hg
          exact (congrArg state.refs (Prod.mk.inj h).1.symm).trans (hx.trans hr)
    · cases h
  · rintro s e l a b _ t vs ⟨_,h⟩; simp [EVERY,no_change_refs] at h
  · rintro s e a b c ⟨f,g⟩ t vs ⟨h,hn⟩
    simp only [EVERY,no_change_refs,and_true] at hn
    rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.1] at h
    split at h
    · rename_i u ws he
      split at h
      · cases h
      · rename_i d hd
        have hv : no_change_refs d := by
          rcases _root_.Aux.do_if_exp hd with rfl|rfl
          · exact hn.2.1
          · exact hn.2.2
        exact (f u ws d ⟨he,hd⟩ _ _ ⟨h,by simp [EVERY,hv]⟩).trans (g _ _ ⟨he,by simp [EVERY,hn.1]⟩)
    · cases h
  · rintro s e a ps ⟨f,g⟩ t vs ⟨h,hn⟩
    simp only [EVERY,no_change_refs,and_true] at hn
    rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.1] at h
    split at h
    · rename_i u ws he
      split at h
      · rename_i hc
        have hm : EVERY no_change_refs (MAP Prod.snd ps) := by
          rw [Aux.EVERY_iff]
          intro x hx
          obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
          exact hn.2 _ hp
        exact (f u ws ⟨he,hc⟩ _ _ ⟨h,hm⟩).trans (g _ _ ⟨he,by simp [EVERY,hn.1]⟩)
      · cases h
    · cases h
  · rintro s e n a b ⟨f,g⟩ t vs ⟨h,hn⟩
    simp only [EVERY,no_change_refs,and_true] at hn
    rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
    split at h
    · rename_i u ws he
      exact (f u ws he _ _ ⟨h,by simp [EVERY,hn.2]⟩).trans (g _ _ ⟨he,by simp [EVERY,hn.1]⟩)
    · cases h
  · rintro s e fs a f t vs ⟨h,hn⟩
    rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h; split at h
    · rename_i hd
      exact f hd _ _ ⟨h,by simpa [EVERY,no_change_refs] using hn⟩
    · cases h
  · rintro s e a l f t vs ⟨h,hn⟩
    rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
    exact f _ _ ⟨h,by simpa [EVERY,no_change_refs] using hn⟩
  · rintro s e a l f t vs ⟨h,hn⟩
    rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
    exact f _ _ ⟨h,by simpa [EVERY,no_change_refs] using hn⟩
  · rintro s e n a _ t vs ⟨_,h⟩; simp [EVERY,no_change_refs] at h
  · rintro s e a l f t vs ⟨h,hn⟩
    rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
    split at h
    · rename_i u ws he
      split at h <;> cases h
      exact f _ _ ⟨he,by simpa [EVERY,no_change_refs] using hn⟩
    · cases h
  · rintro s e x er t vs ⟨h,_⟩
    rw [evaluate_match_def.1] at h
    cases h
  · rintro s e x p a ps er ⟨f,g⟩ t vs ⟨h,hn⟩
    simp only [MAP,List.map_cons,EVERY] at hn
    rw [evaluate_match_def.2] at h
    split at h
    · rename_i hd
      split at h
      · rename_i hp; exact g ⟨hd,hp⟩ _ _ ⟨h,hn.2⟩
      · cases h
      · rename_i vs' hp; exact f vs' ⟨hd,hp⟩ _ _ ⟨h,by simp [EVERY,hn.1]⟩
    · cases h

/- HOL4: !exp s1 s2 env res.
    eval_rel s1 env exp s2 res /\ no_change_refs exp ==> s1.refs = s2.refs -/
theorem eval_rel_no_change_refs :
    ∀ exp (s1 : state α) s2 env res, eval_rel s1 env exp s2 res ∧ no_change_refs exp → s1.refs = s2.refs := by
  rintro e s t env x ⟨⟨_,i,j,h⟩,hn⟩
  exact ((evaluate_no_change_refs.1 _ _ _ _ _ ⟨h,by simp [EVERY,hn]⟩)).symm

/- HOL4: !refs po.
    Eval env exp P ==>
    ?v refs' po'. eval_rel (build_state refs po) env exp
                           (build_state (refs ++ refs') po') v /\
                  (no_change_refs exp ==> refs' = []) -/
theorem Eval_constant (env : sem_env v) (exp : exp) (P : v → Prop) :
    ∀ refs po,
    Eval env exp P →
    ∃ v refs' po',
    eval_rel (build_state refs po) env exp (build_state (refs ++ refs') po') v ∧ (no_change_refs exp → refs' = []) := by
  intro rs po h
  obtain ⟨x,m,p,he,_⟩ := h rs po
  refine ⟨x,m,p,he,?_⟩
  intro hn
  have hx : rs = rs ++ m := eval_rel_no_change_refs _ _ _ _ _ ⟨he,hn⟩
  simpa using hx.symm

/- HOL4: EqualityType a ==> !x v1 v2. a x v1 /\ a x v2 ==> v1 = v2 -/
theorem EqualityType_IMP_unique (a : α → v → Prop) :
    EqualityType a → ∀ x v1 v2, a x v1 ∧ a x v2 → v1 = v2 := by
  exact fun h x _ _ g => (h.2.1 x _ x _ g).mpr rfl

/- HOL4: (!x v1 v2. a x v1 /\ a x v2 ==> v1 = v2) ==>
  !x v1 v2. VECTOR_TYPE a x v1 /\ VECTOR_TYPE a x v2 ==> v1 = v2 -/
theorem VECTOR_TYPE_unique (a : α → v → Prop) :
    (∀ x v1 v2, a x v1 ∧ a x v2 → v1 = v2) → ∀ x v1 v2, VECTOR_TYPE a x v1 ∧ VECTOR_TYPE a x v2 → v1 = v2 := by
  intro h x u w
  cases x with
  | Vector xs =>
    simp only [VECTOR_TYPE]
    rintro ⟨⟨ys,rfl,ly,hy⟩,⟨zs,rfl,lz,hz⟩⟩
    clear ly lz
    congr 1
    induction xs generalizing ys zs with
    | nil => cases ys <;> cases zs <;> simp_all [LIST_REL]
    | cons x xs ih =>
      cases ys <;> cases zs <;> simp only [LIST_REL] at * <;> try contradiction
      rw [h x _ _ ⟨hy.1,hz.1⟩, ih _ hy.2 _ hz.2]

/- HOL4: (!v1 v2. a x v1 /\ a x v2 ==> v1 = v2) ==>
  Eval env exp (a x) ==>
  ?v. a x v /\
      !refs po. ?refs' po'.
        eval_rel (build_state refs po) env exp
                 (build_state (refs ++ refs') po') v /\
        (no_change_refs exp ==> refs' = []) -/
theorem Eval_constant_unique (a : α → v → Prop) (x : α) (env : sem_env v) (exp : exp) :
    (∀ v1 v2, a x v1 ∧ a x v2 → v1 = v2) →
    Eval env exp (a x) →
    ∃ v, a x v ∧
    ∀ refs po, ∃ refs' po',
    eval_rel (build_state refs po) env exp (build_state (refs ++ refs') po') v ∧ (no_change_refs exp → refs' = []) := by
  intro f h
  obtain ⟨u,_,_,_,hu⟩ := h [] (fun _ _ => False)
  refine ⟨u,hu,?_⟩
  intro rs po
  obtain ⟨z,m,p,he,hz⟩ := h rs po
  rw [f u z ⟨hu,hz⟩]
  refine ⟨m,p,he,?_⟩
  intro hn
  have hx : rs = rs ++ m := eval_rel_no_change_refs _ _ _ _ _ ⟨he,hn⟩
  simpa using hx.symm

/- HOL4: no_ptr_eq exp ==>
  Eval env exp P ==>
  !refs. ?v. P v /\
    !po. ?refs' po'.
      eval_rel (build_state refs po) env exp
               (build_state (refs ++ refs') po') v /\
      (no_change_refs exp ==> refs' = []) -/
theorem Eval_constant_no_ptr_eq (env : sem_env v) (exp : exp) (P : v → Prop) :
    no_ptr_eq exp →
    Eval env exp P →
    ∀ refs, ∃ v,
    P v ∧
    ∀ po, ∃ refs' po',
    eval_rel (build_state refs po) env exp (build_state (refs ++ refs') po') v ∧ (no_change_refs exp → refs' = []) := by
  intro hn h rs
  obtain ⟨u,m,p,he,hu⟩ := h rs (fun _ _ => False)
  refine ⟨u,hu,?_⟩
  intro po
  refine ⟨m,po,?_,?_⟩
  · obtain ⟨_,i,j,g⟩ := he
    exact ⟨rfl,i,j,evaluate_no_ptr_eq_with_oracle _ _ _ _ _ po ⟨hn,g⟩⟩
  · intro hc
    have hx : rs = rs ++ m := eval_rel_no_change_refs _ _ _ _ _ ⟨he,hc⟩
    simpa using hx.symm

/- HOL4: Eval env exp P /\
    eval_rel s env exp s' v ==>
    P v -/
theorem Eval_evaluate_IMP (env : sem_env v) (exp : exp) (P : v → Prop) (s s' : state α) (v : v) :
    Eval env exp P ∧ eval_rel s env exp s' v → P v := by
  rintro ⟨h,g⟩
  obtain ⟨u,m,p,he,hu⟩ := h s.refs s.ptr_eq_oracle
  rw [← (eval_rel_11 _ _ _ _ _ _ _ ⟨evaluate_empty_state_IMP _ _ _ _ _ _ he,g⟩).2]
  exact hu

/- HOL4: !x y. pair_CASE x y = UNCURRY y x -/
theorem pair_CASE_UNCURRY {γ : Type} :
    ∀ (x : α × β) (y : α → β → γ), pair_CASE x y = UNCURRY y x := by
  rintro ⟨_,_⟩ _
  rfl

/- HOL4: (if T then x else y) = x:'a -/
theorem IF_T (x y : α) :
    (if True then x else y) = x := by
  simp

/- HOL4: (if F then x else y) = y:'a -/
theorem IF_F (x y : α) :
    (if False then x else y) = y := by
  simp

/- HOL4: (b1 ==> (x1 = x2)) /\ (x1 ==> y) ==> b1 /\ x2 ==> y -/
theorem sat_hyp_lemma (b1 x1 x2 y : Prop) :
    (b1 → (x1 ↔ x2)) ∧ (x1 → y) → b1 ∧ x2 → y := by
  exact fun h g => h.2 ((h.1 g.1).mpr g.2)

/- HOL4: ~b ==> (b = F) -/
theorem IMP_EQ_F (b : Prop) :
    ¬b → (b ↔ False) := by
  exact iff_false_intro

/- HOL4: b ==> (b = T) -/
theorem IMP_EQ_T (b : Prop) :
    b → (b ↔ True) := by
  exact iff_true_intro

/- HOL4: !b x y. b ==> ((if b then x else y) = x:'unlikely) -/
theorem IF_TAKEN :
    ∀ b (x y : α), b → (if b then x else y) = x := by
  exact fun _ _ _ h => if_pos h

/- HOL4: (b ==> c) ==> (c = if b then T else c) -/
theorem EQ_COND_INTRO (b c : Prop) :
    (b → c) → (c ↔ if b then True else c) := by
  intro h
  split <;> simp_all

/- HOL4: LIST_TYPE (And a P) = And (LIST_TYPE a) (EVERY (P:'a->bool)) -/
theorem LIST_TYPE_And (a : α → v → Prop) (P : α → Prop) :
    LIST_TYPE (And a P) = And (LIST_TYPE a) (EVERY P) := by
  funext xs u
  induction xs generalizing u with
  | nil => simp [LIST_TYPE, And, EVERY]
  | cons x xs ih =>
    simp only [LIST_TYPE, ih, And, EVERY]
    grind

/- HOL4: !P l. EVERY P l <=> !e. CONTAINER (MEM e l) ==> P (e:'a) -/
theorem EVERY_MEM_CONTAINER :
    ∀ (P : α → Prop) l, EVERY P l ↔ ∀ e, CONTAINER (MEM e l) → P e := by
  intro P l
  induction l <;> simp_all [EVERY,MEM,CONTAINER]

/- HOL4: (PRECONDITION p = CONTAINER p) /\
    (CONTAINER ~p = ~CONTAINER p) /\ CONTAINER T -/
theorem PRECONDITION_EQ_CONTAINER (p : Prop) :
    (PRECONDITION p ↔ CONTAINER p) ∧ (CONTAINER (¬p) ↔ ¬CONTAINER p) ∧ CONTAINER True := by
  exact ⟨Iff.rfl,Iff.rfl,trivial⟩

/- HOL4: !P. (~(CONTAINER (b = 0)) ==> P b) =
        !n. (CONTAINER (b = SUC n)) ==> P (SUC n:num) -/
theorem CONTAINER_NOT_ZERO (b : Nat) :
    ∀ P : Nat → Prop, (¬CONTAINER (b = 0) → P b) ↔ ∀ n, CONTAINER (b = Nat.succ n) → P (Nat.succ n) := by
  intro P
  cases b <;> simp [CONTAINER]

/- HOL4: !b1 b2 b3. (b1 ==> b3 ==> b2) ==> b3 ==> PreImp b1 b2 -/
theorem IMP_PreImp_LEMMA :
    ∀ b1 b2 b3, (b1 → b3 → b2) → b3 → PreImp b1 b2 := by
  exact fun _ _ _ h a b => h b a

/- HOL4: T /\ PRECONDITION b ==> PRECONDITION b -/
theorem PRE_IMP (b : Prop) :
    True ∧ PRECONDITION b → PRECONDITION b := by
  exact fun h => h.2

/- HOL4: PreImp b1 b2 /\ T ==> PreImp b1 b2 -/
theorem PreImp_IMP_T (b1 b2 : Prop) :
    PreImp b1 b2 ∧ True → PreImp b1 b2 := by
  exact fun h => h.1

/- HOL4: !b1 b2 b12 b3 b4 b34.
      (b1 /\ b2 ==> b12) /\ (b3 /\ b4 ==> b34) ==>
      ((b1 /\ b3) /\ (b2 /\ b4) ==> b12 /\ b34) -/
theorem CONJ_IMP (b1 b2 b3 b4 b12 b34 : Prop) :
    (b1 ∧ b2 → b12) ∧ (b3 ∧ b4 → b34) → (b1 ∧ b3) ∧ b2 ∧ b4 → b12 ∧ b34 := by
  exact fun h g => ⟨h.1 ⟨g.1.1,g.2.1⟩,h.2 ⟨g.1.2,g.2.2⟩⟩

/- HOL4: !b12 b3 b4 b34.
      (b12 = b12) /\ (b3 /\ b4 ==> b34) ==>
      ((b12 ==> b3) /\ (b12 ==> b4) ==> (b12 ==> b34)) -/
theorem IMP_SPLIT (b12 b3 b4 b34 : Prop) :
    (b12 ↔ b12) ∧ (b3 ∧ b4 → b34) → (b12 → b3) ∧ (b12 → b4) → b12 → b34 := by
  exact fun h g a => h.2 ⟨g.1 a,g.2 a⟩

/- HOL4: (!x. P1 x /\ P2 x ==> P (x:'a)) ==>
    ($! P1 ) /\ ($! P2 ) ==> $! P -/
theorem FORALL_SPLIT (P1 P2 P : α → Prop) :
    (∀ x, P1 x ∧ P2 x → P x) → HOL.FORALL P1 ∧ HOL.FORALL P2 → HOL.FORALL P := by
  exact fun h g x => h x ⟨g.1 x,g.2 x⟩

/- HOL4: !b1. b1 /\ b1 ==> b1 -/
theorem DEFAULT_IMP :
    ∀ b1, b1 ∧ b1 → b1 := by
  exact fun _ h => h.1

/- HOL4: !b1 b2 b3 b4. (b1 /\ b2 ==> b3) /\ (b3 ==> b4) ==> b2 ==> b1 ==> b4 -/
theorem combine_lemma :
    ∀ b1 b2 b3 b4, (b1 ∧ b2 → b3) ∧ (b3 → b4) → b2 → b1 → b4 := by
  exact fun _ _ _ _ h a b => h.2 (h.1 ⟨b,a⟩)

/- HOL4: (b ==> PreImp x y) ==> ((x ==> b) ==> PreImp x y) -/
theorem IMP_PreImp_THM (b x y : Prop) :
    (b → PreImp x y) → (x → b) → PreImp x y := by
  exact fun h g a => h (g a) a

/- HOL4: (PRECONDITION x ==> PreImp x y) ==> PreImp x y -/
theorem PreImp_IMP (x y : Prop) :
    (PRECONDITION x → PreImp x y) → PreImp x y := by
  exact fun h a => h a a

/- HOL4: (b1 ==> PreImp b1 b2) ==> PreImp b1 b2 -/
theorem PreImp_LEMMA (b1 b2 : Prop) :
    (b1 → PreImp b1 b2) → PreImp b1 b2 := by
  exact fun h a => h a a

/- HOL4: SUC n − 1 = n -/
theorem SUC_SUB1_LEMMA (n : Nat) :
    Nat.succ n - 1 = n := by
  rfl

/- HOL4: LENGTH xs = SUC n ==> xs <> [] -/
theorem LENGTH_EQ_SUC_IMP (xs : List α) (n : Nat) :
    LENGTH xs = Nat.succ n → xs ≠ [] := by
  intro h g
  simp [g,LENGTH] at h

/- HOL4: !l1 xs.
      MEM (x1,x2,x3,t1) full_ps /\ full_ps <> [] /\
      good_cons_env full_ps env /\ set l1 SUBSET set full_ps /\
      ~MEM t1 (MAP (SND o SND o SND) l1) ==>
      evaluate_match (s:'ffi state) env
        (Conv (SOME t1) vals)
        (MAP (λ(name,vars,x,t). (Pcon (SOME name)
           (MAP Pvar vars),x)) l1 ++ xs) err =
      evaluate_match s env (Conv (SOME t1) vals) xs err -/
theorem evaluate_match_MAP {φ : Type} :
    ∀ x3 x2 x1 vals t1 (s : state φ) full_ps err env l1 xs,
      MEM (x1,x2,x3,t1) full_ps ∧ full_ps ≠ [] ∧ good_cons_env full_ps env ∧
      SUBSET (LIST_TO_SET l1) (LIST_TO_SET full_ps) ∧
      ¬MEM t1 (MAP (Prod.snd ∘ Prod.snd ∘ Prod.snd) l1) →
      evaluate_match s env (Conv (some t1) vals)
        (MAP (fun (name,vars,x,_) => (Pcon (some name) (MAP Pvar vars),x)) l1 ++ xs) err =
      evaluate_match s env (Conv (some t1) vals) xs err := by
  rintro x3 x2 x1 vals t1 s full err e l xs ⟨hm,_,⟨hc,ht⟩,hs,hn⟩
  rw [Aux.EVERY_iff] at hc ht
  induction l with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨n,ns,d,t⟩ := p
    have hp : (n,ns,d,t) ∈ full := hs _ List.mem_cons_self
    obtain ⟨hd,hl⟩ := hc _ hp
    unfold lookup_cons at hl
    have he : same_type t t1 := stampsAgree (ht _ hp) (ht _ hm)
    simp only [MAP,List.map_cons,Function.comp_apply,MEM,List.mem_cons,not_or] at hn
    have hne : ¬same_ctor t t1 := Ne.symm hn.1
    simp only [MAP,List.map_cons,List.cons_append,evaluate_match_def.2]
    simp only [pat_bindings,if_pos hd,pmatch,hl,he,hne,LENGTH,List.length_map,
      and_self,if_true,if_false]
    exact ih (fun y hy => hs y (List.mem_cons_of_mem _ hy)) hn.2

/- HOL4: !vars vals aux.
      LENGTH vars = LENGTH vals ==>
      pmatch_list env refs (MAP Pvar vars) vals aux =
      Match (REVERSE (ZIP (vars, vals)) ++ aux) -/
theorem pmatch_list_MAP_Pvar (env : «namespace» modN conN (Nat × stamp)) (refs : store v) :
    ∀ vars vals aux,
    LENGTH vars = LENGTH vals → pmatch_list env refs (MAP Pvar vars) vals aux = Match (REVERSE (ZIP (vars,vals)) ++ aux) := by
  intro vars
  induction vars with
  | nil => intro vals aux h; cases vals <;> simp_all [LENGTH,pmatch_list,MAP,Aux.ZIP_eq,REVERSE]
  | cons x xs ih =>
    intro vals aux h
    cases vals with
    | nil => simp [LENGTH] at h
    | cons y ys =>
      have he : LENGTH xs = LENGTH ys := Nat.succ.inj h
      simp only [MAP,List.map_cons,pmatch_list,pmatch]
      rw [ih _ _ he]
      simp [REVERSE,Aux.ZIP_eq]

/- HOL4: !xs env.
      write_list xs (env:v sem_env) =
       (env with v := nsAppend (alist_to_ns (REVERSE xs)) env.v) -/
theorem write_list_thm :
    ∀ xs (env : sem_env v), write_list xs env =
      {env with v := nsAppend (alist_to_ns (REVERSE xs)) env.v} := by
  intro xs
  induction xs with
  | nil =>
    intro e; cases e with
    | mk vs cs => cases vs <;> simp [write_list,nsAppend,alist_to_ns,REVERSE]
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    intro e
    rw [write_list,ih]
    cases e with
    | mk vs cs => cases vs <;> simp [nsAppend,nsBind,alist_to_ns,REVERSE,write]

/- HOL4: !a (r1:'a) env exp r2 y.
      Eval env exp (a r1) /\
      (case y of
       | INL (vars,exp) =>
                   (ALL_DISTINCT (pats_bindings (MAP Pvar vars)) /\
                    (!v. a r1 v ==>
                         ?name vals t.
                           v = Conv NONE vals /\
                           LENGTH vals = LENGTH vars /\
                           Eval (write_list (ZIP (vars,vals)) env) exp r2))
       | INR ps => ALL_DISTINCT (MAP (SND o SND o SND) ps) /\
                   good_cons_env ps env /\
                   (!v. a r1 v ==>
                        ?name vals t vars exp.
                          v = Conv (SOME t) vals /\
                          MEM (name,vars,exp,t) ps /\
                          LENGTH vals = LENGTH vars /\
                          Eval (write_list (ZIP (vars,vals)) env) exp r2)) ==>
      Eval env (Mat exp (Mat_cases y)) r2 -/
theorem IMP_Eval_Mat_cases {γ : Type} [Nonempty β] [Nonempty γ] :
    ∀ (a : α → v → Prop) r1 env exp r2 y,
      Eval env exp (a r1) ∧
      (match y with
       | Sum.inl (vars,body) =>
         ALL_DISTINCT (pats_bindings (MAP Pvar vars)) ∧
         ∀ v, a r1 v → ∃ name : β, ∃ vals, ∃ t : γ,
           v = Conv none vals ∧ LENGTH vals = LENGTH vars ∧
           Eval (write_list (ZIP (vars,vals)) env) body r2
       | Sum.inr ps =>
         ALL_DISTINCT (MAP (Prod.snd ∘ Prod.snd ∘ Prod.snd) ps) ∧ good_cons_env ps env ∧
         ∀ v, a r1 v → ∃ name vals t vars body,
           v = Conv (some t) vals ∧ MEM (name,vars,body,t) ps ∧ LENGTH vals = LENGTH vars ∧
           Eval (write_list (ZIP (vars,vals)) env) body r2) →
      Eval env (Mat exp (Mat_cases y)) r2 := by
  rintro a r e x q y ⟨h,g⟩
  apply matEval h
  intro w hw s
  rcases y with ⟨vars,d⟩|ps
  · obtain ⟨hd,hg⟩ := g
    obtain ⟨_,vs,_,rfl,hl,hb⟩ := hg w hw
    have hp : pmatch e.c s.refs (Pcon none (MAP Pvar vars)) (Conv none vs) [] =
        Match (REVERSE (ZIP (vars,vs))) := by
      rw [pmatch, if_pos (by simpa [LENGTH,MAP] using hl.symm),pmatch_list_MAP_Pvar _ _ _ _ _ hl.symm,List.append_nil]
    refine ⟨?_,_,_,hb,?_⟩
    · simp [Mat_cases,MAP,can_pmatch_all,hp]
    · intro j
      simp only [Mat_cases,evaluate_match_def.2,pat_bindings,
        if_pos hd,hp,write_list_thm]
  · obtain ⟨hd,hc,hg⟩ := g
    obtain ⟨n,vs,t,vars,d,rfl,hm,hl,hb⟩ := hg w hw
    have hf := (Aux.EVERY_iff _ _).mp hc.1
    have ht := (Aux.EVERY_iff _ _).mp hc.2
    obtain ⟨l,u,he⟩ := List.append_of_mem hm
    rw [Aux.ALL_DISTINCT_iff] at hd
    have hdis : ∀ z ∈ l, ∀ z' ∈ (n,vars,d,t)::u, z.2.2.2 ≠ z'.2.2.2 := by
      rw [he] at hd
      simp only [MAP,List.map_append,List.nodup_append] at hd
      intro z hz z' hz'
      exact hd.2.2 _ (List.mem_map_of_mem hz) _ (List.mem_map_of_mem hz')
    have huniq (p : «namespace».id modN conN × List varN × exp × stamp)
        (hmem : p ∈ ps) (ha : p.2.2.2 = t) : p = (n,vars,d,t) := by
      rw [he] at hmem
      rcases List.mem_append.mp hmem with hg|hg
      · exact False.elim (hdis p hg _ List.mem_cons_self ha)
      rcases List.mem_cons.mp hg with heq|hu
      · exact heq
      rw [he] at hd
      simp only [MAP,List.map_append,List.nodup_append,List.map_cons,List.nodup_cons,Function.comp_apply] at hd
      apply False.elim
      apply hd.2.1.1
      exact List.mem_map.mpr ⟨p,hu,ha⟩
    refine ⟨?_,_,_,hb,?_⟩
    · rw [can_pmatch_all_EVERY,Aux.EVERY_iff]
      intro pat hpat
      obtain ⟨pair,hpair,rfl⟩ := List.mem_map.mp hpat
      rw [Mat_cases] at hpair
      obtain ⟨⟨n',ns,b,t'⟩,hp,rfl⟩ := List.mem_map.mp hpair
      obtain ⟨_,hg⟩ := hf _ hp
      unfold lookup_cons at hg
      have ha : same_type t' t := stampsAgree (ht _ hp) (ht _ hm)
      simp only [pmatch,hg,ha,LENGTH,List.length_map,and_self,if_true]
      split
      · rename_i hh
        have hh' := huniq _ hp hh
        cases hh'
        rw [if_pos hl,pmatch_list_MAP_Pvar _ _ _ _ _ hl.symm]
        simp
      · simp
    · intro j
      obtain ⟨ha,hg⟩ := hf _ hm
      unfold lookup_cons at hg
      have hne : ps ≠ [] := by intro hh; simp [MEM,hh] at hm
      have hs : SUBSET (LIST_TO_SET l) (LIST_TO_SET ps) := by
        intro y hy
        rw [he]
        exact List.mem_append_left _ hy
      have hn : ¬ MEM t (MAP (Prod.snd ∘ Prod.snd ∘ Prod.snd) l) := by
        intro ht'
        obtain ⟨y,hy,hty⟩ := List.mem_map.mp ht'
        exact hdis y hy _ List.mem_cons_self hty
      rw [Mat_cases,he,List.map_append]
      rw [evaluate_match_MAP d vars n vs t _ ps _ e l _ ⟨hm,hne,hc,hs,hn⟩]
      have hst : same_type t t := stampsAgree (ht _ hm) (ht _ hm)
      simp only [List.map_cons,evaluate_match_def.2,pat_bindings,if_pos ha,pmatch,hg,hst,
        LENGTH,List.length_map,and_self,if_true,same_ctor,if_pos hl,
        pmatch_list_MAP_Pvar _ _ _ _ _ hl.symm,List.append_nil,write_list_thm]

/- HOL4: !ps refs po.
      (∀p_1 p_2. MEM (p_1,p_2) ps ⇒ Eval env p_2 p_1) ==>
      ?ck1 ck2 refs' vals po'.
        [HOL4 proof text removed]
                                     ptr_eq_oracle := po|>) env
                 (MAP SND ps) =
        (empty_state with <|clock := ck2; refs := refs ⧺ refs';
                            ptr_eq_oracle := po'|>,Rval vals) /\
        LIST_REL (λ(p,x) v. p v) ps vals -/
theorem Eval_Con_lemma (env : sem_env v) :
    ∀ ps refs po, (∀ p₁ p₂, MEM (p₁,p₂) ps → Eval env p₂ p₁) →
    ∃ ck1 ck2 refs' vals po',
      evaluate {empty_state with clock := ck1, refs := refs, ptr_eq_oracle := po} env (MAP Prod.snd ps) =
        ({empty_state with clock := ck2, refs := refs ++ refs', ptr_eq_oracle := po'}, Rval vals) ∧
      LIST_REL (fun (p,_) v => p v) ps vals := by
  intro ps rs po h
  obtain ⟨m,vs,q,hr,hv⟩ := argsEval (env := env) ps rs po (fun ⟨p,x⟩ => h p x)
  obtain ⟨k,hk⟩ := hr 0
  exact ⟨k,0,m,vs,q,hk,hv⟩

/- HOL4: !ps stamp.
      lookup_cons name env = SOME (LENGTH ps,stamp) /\
      EVERY (\(p,x). Eval env x p) ps /\
      (!vals.
         LIST_REL (\(p,x) v. p v) ps vals ==>
         q (Conv (SOME stamp) vals)) ==>
      Eval env (Con (SOME name) (MAP SND ps)) q -/
theorem Eval_Con (env : sem_env v) (q : v → Prop) (name : «namespace».id modN conN) :
    ∀ ps stamp,
    lookup_cons name env = some (LENGTH ps,stamp) ∧ EVERY (fun (p,x) => Eval env x p) ps ∧
    (∀ vals, LIST_REL (fun (p,_) v => p v) ps vals → q (Conv (some stamp) vals)) →
    Eval env (Con (some name) (MAP Prod.snd ps)) q := by
  rintro ps st ⟨hn,h,g⟩ rs po
  obtain ⟨m,vs,p,hr,hv⟩ := argsEval (env := env) ps.reverse rs po
    (fun y hy => (Aux.EVERY_iff _ _).mp h y (List.mem_reverse.mp hy))
  obtain ⟨k,hk⟩ := hr 0
  have hh := relRev hv
  rw [List.reverse_reverse] at hh
  refine ⟨_,m,p,⟨rfl,k,0,?_⟩,g _ hh⟩
  unfold lookup_cons at hn
  rw [evaluate_def.2.2.2.2.2.1]
  simp only [do_con_check,hn,LENGTH,MAP,List.length_map,if_true,REVERSE,← List.map_reverse,hk,build_conv]

/- HOL4: !ps.
      EVERY (\(p,x). Eval env x p) ps /\
      (!vals.
         LIST_REL (\(p,x) v. p v) ps vals ==>
         q (Conv NONE vals)) ==>
      Eval env (Con NONE (MAP SND ps)) q -/
theorem Eval_Con_NONE (env : sem_env v) (q : v → Prop) :
    ∀ ps,
    EVERY (fun (p,x) => Eval env x p) ps ∧ (∀ vals, LIST_REL (fun (p,_) v => p v) ps vals → q (Conv none vals)) →
    Eval env (Con none (MAP Prod.snd ps)) q := by
  rintro ps ⟨h,g⟩ rs po
  obtain ⟨m,vs,p,hr,hv⟩ := argsEval (env := env) ps.reverse rs po
    (fun y hy => (Aux.EVERY_iff _ _).mp h y (List.mem_reverse.mp hy))
  obtain ⟨k,hk⟩ := hr 0
  have hh := relRev hv
  rw [List.reverse_reverse] at hh
  refine ⟨_,m,p,⟨rfl,k,0,?_⟩,g _ hh⟩
  rw [evaluate_def.2.2.2.2.2.1]
  simp only [do_con_check,MAP,if_true,REVERSE,← List.map_reverse,hk,build_conv]

/- HOL4: (∀v1 v2. a x v1 ∧ a x v2 ⇒ v1 = v2) ⇒
  Eval env e (a (x:'a)) ⇒
  no_change_refs e ⇒
  ∃init_v.
    a x init_v ∧
    ∀refs po.
      ∃po'.
        eval_rel (build_state refs po) env (App Opref [e])
                 (build_state (refs ++ [Refv init_v]) po')
                 (Loc T (LENGTH refs)) -/
theorem new_ref_thm (env : sem_env v) (e : exp) (a : α → v → Prop) (x : α) :
    (∀ v1 v2, a x v1 ∧ a x v2 → v1 = v2) →
    Eval env e (a x) →
    no_change_refs e →
    ∃ init_v,
    a x init_v ∧
    ∀ refs po, ∃ po',
    eval_rel (build_state refs po) env (App Opref [e]) (build_state (refs ++ [Refv init_v]) po') (Loc True (LENGTH refs)) := by
  intro g h hn
  obtain ⟨u,hu,f⟩ := Eval_constant_unique a x env e g h
  refine ⟨u,hu,?_⟩
  intro rs po
  obtain ⟨m,p,he,hc⟩ := f rs po
  rw [hc hn,List.append_nil] at he
  obtain ⟨k,hk⟩ := run he 0
  refine ⟨p,rfl,k,0,?_⟩
  rw [evaluate_def.2.2.2.2.2.2.2.2.1]
  simp only [REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append,hk,reduceCtorEq,if_false]
  <;> rfl

end ml_translator
