import CakeML.Candle.Standard.MlKernel.RuntimeCheck

noncomputable section
open Classical
namespace runtime_check_test
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And

/- HOL4: (∀t_'a_v. OPTION_v t_'a_v NONE = Conv (SOME (TypeStamp «None» 2 0)) []) ∧
  ∀t_'a_v a. OPTION_v t_'a_v (SOME a) = Conv (SOME (TypeStamp «Some» 2 1)) [t_'a_v a] -/
def OPTION_v (f : α → v) : Option α → v
  | .none => Conv (some (TypeStamp (mlit "None") 2 0)) []
  | .some a0 => Conv (some (TypeStamp (mlit "Some") 2 1)) [f a0]

/- HOL4: (∀a v. OPTION_TYPE a NONE v ⇔ v = Conv (SOME (TypeStamp «None» 2 0)) []) ∧
  ∀a x_1_x2_1_ v.
    OPTION_TYPE a (SOME x_1_x2_1_) v ⇔ ∃v1_1. v = Conv (SOME (TypeStamp «Some» 2 1)) [v1_1] ∧ a x_1_x2_1_ v1_1 -/
def OPTION_TYPE (f : α → v → Prop) : Option α → v → Prop
  | .none, u => u = Conv (some (TypeStamp (mlit "None") 2 0)) []
  | .some a0, u => ∃ b0, u = Conv (some (TypeStamp (mlit "Some") 2 1)) [b0] ∧ f a0 b0

/- HOL4: (∀t_'m_v t_'n_v n. NAMESPACE_ID_v t_'m_v t_'n_v (Short n) = Conv (SOME (TypeStamp «Short» 8 0)) [t_'n_v n]) ∧
  ∀t_'m_v t_'n_v m i.
    NAMESPACE_ID_v t_'m_v t_'n_v (Long m i) =
    Conv (SOME (TypeStamp «Long» 8 1)) [t_'m_v m; NAMESPACE_ID_v t_'m_v t_'n_v i] -/
def NAMESPACE_ID_v (f : α → v) (g : β → v) : «namespace».id α β → v
  | .Short a0 => Conv (some (TypeStamp (mlit "Short") 8 0)) [g a0]
  | .Long a0 a1 => Conv (some (TypeStamp (mlit "Long") 8 1)) [f a0,NAMESPACE_ID_v f g a1]

/- HOL4: (∀m n x_1_x1_1_ v.
     NAMESPACE_ID_TYPE m n (Short x_1_x1_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Short» 8 0)) [v2_1] ∧ n x_1_x1_1_ v2_1) ∧
  ∀m n x_3_x2_1_ x_2_x2_2_ v.
    NAMESPACE_ID_TYPE m n (Long x_3_x2_1_ x_2_x2_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Long» 8 1)) [v1_1; v1_2] ∧ m x_3_x2_1_ v1_1 ∧ NAMESPACE_ID_TYPE m n x_2_x2_2_ v1_2 -/
def NAMESPACE_ID_TYPE (f : α → v → Prop) (g : β → v → Prop) : «namespace».id α β → v → Prop
  | .Short a0, u => ∃ b0, u = Conv (some (TypeStamp (mlit "Short") 8 0)) [b0] ∧ g a0 b0
  | .Long a0 a1, u => ∃ b0 b1, u = Conv (some (TypeStamp (mlit "Long") 8 1)) [b0,b1] ∧ f a0 b0 ∧ NAMESPACE_ID_TYPE f g a1 b1

/- HOL4: (∀m. HOLSYNTAX_v_v (Tyvar m) = Conv (SOME (TypeStamp «Tyvar» 3 0)) [STRING_v m]) ∧
  (∀m l. HOLSYNTAX_v_v (Tyapp m l) = Conv (SOME (TypeStamp «Tyapp» 3 1)) [STRING_v m; HOLSYNTAX_v_v_aux_1 l]) ∧
  HOLSYNTAX_v_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h. HOLSYNTAX_v_v_aux_1 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [HOLSYNTAX_v_v h; HOLSYNTAX_v_v_aux_1 t] -/
def HOLSYNTAX_v_v : holSyntax.type → v
  | .Tyvar n => Conv (some (TypeStamp (mlit "Tyvar") 3 0)) [STRING_v n]
  | .Tyapp n l =>
    Conv (some (TypeStamp (mlit "Tyapp") 3 1)) [STRING_v n,LIST_v id (l.map HOLSYNTAX_v_v)]

/- HOL4: (∀m. HOLSYNTAX_v_v (Tyvar m) = Conv (SOME (TypeStamp «Tyvar» 3 0)) [STRING_v m]) ∧
  (∀m l. HOLSYNTAX_v_v (Tyapp m l) = Conv (SOME (TypeStamp «Tyapp» 3 1)) [STRING_v m; HOLSYNTAX_v_v_aux_1 l]) ∧
  HOLSYNTAX_v_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h. HOLSYNTAX_v_v_aux_1 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [HOLSYNTAX_v_v h; HOLSYNTAX_v_v_aux_1 t] -/
def HOLSYNTAX_v_v_aux_1 := LIST_v HOLSYNTAX_v_v

/- HOL4: (∀x_1_x1_1_ v.
     HOLSYNTAX_TYPE_TYPE (Tyvar x_1_x1_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Tyvar» 3 0)) [v2_1] ∧ STRING_TYPE x_1_x1_1_ v2_1) ∧
  ∀x_3_x2_1_ x_2_x2_2_ v.
    HOLSYNTAX_TYPE_TYPE (Tyapp x_3_x2_1_ x_2_x2_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Tyapp» 3 1)) [v1_1; v1_2] ∧ STRING_TYPE x_3_x2_1_ v1_1 ∧
      LIST_TYPE HOLSYNTAX_TYPE_TYPE x_2_x2_2_ v1_2 -/
def HOLSYNTAX_TYPE_TYPE (x : holSyntax.type) (u : v) := u = HOLSYNTAX_v_v x

/- HOL4: (∀m t. HOLSYNTAX_TERM_v (Var m t) = Conv (SOME (TypeStamp «Var» 4 0)) [STRING_v m; HOLSYNTAX_v_v t]) ∧
  (∀m t. HOLSYNTAX_TERM_v (Const m t) = Conv (SOME (TypeStamp «Const» 4 1)) [STRING_v m; HOLSYNTAX_v_v t]) ∧
  (∀t t0. HOLSYNTAX_TERM_v (Comb t t0) = Conv (SOME (TypeStamp «Comb» 4 2)) [HOLSYNTAX_TERM_v t; HOLSYNTAX_TERM_v t0]) ∧
  ∀t t0. HOLSYNTAX_TERM_v (Abs t t0) = Conv (SOME (TypeStamp «Abs» 4 3)) [HOLSYNTAX_TERM_v t; HOLSYNTAX_TERM_v t0] -/
def HOLSYNTAX_TERM_v : holSyntax.term → v
  | .Var a0 a1 => Conv (some (TypeStamp (mlit "Var") 4 0)) [STRING_v a0,HOLSYNTAX_v_v a1]
  | .Const a0 a1 => Conv (some (TypeStamp (mlit "Const") 4 1)) [STRING_v a0,HOLSYNTAX_v_v a1]
  | .Comb a0 a1 => Conv (some (TypeStamp (mlit "Comb") 4 2)) [HOLSYNTAX_TERM_v a0,HOLSYNTAX_TERM_v a1]
  | .Abs a0 a1 => Conv (some (TypeStamp (mlit "Abs") 4 3)) [HOLSYNTAX_TERM_v a0,HOLSYNTAX_TERM_v a1]

/- HOL4: (∀x_2_x1_1_ x_1_x1_2_ v.
     HOLSYNTAX_TERM_TYPE (Var x_2_x1_1_ x_1_x1_2_) v ⇔
     ∃v4_1 v4_2.
       v = Conv (SOME (TypeStamp «Var» 4 0)) [v4_1; v4_2] ∧ STRING_TYPE x_2_x1_1_ v4_1 ∧
       HOLSYNTAX_TYPE_TYPE x_1_x1_2_ v4_2) ∧
  (∀x_4_x2_1_ x_3_x2_2_ v.
     HOLSYNTAX_TERM_TYPE (Const x_4_x2_1_ x_3_x2_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Const» 4 1)) [v3_1; v3_2] ∧ STRING_TYPE x_4_x2_1_ v3_1 ∧
       HOLSYNTAX_TYPE_TYPE x_3_x2_2_ v3_2) ∧
  (∀x_6_x3_1_ x_5_x3_2_ v.
     HOLSYNTAX_TERM_TYPE (Comb x_6_x3_1_ x_5_x3_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Comb» 4 2)) [v2_1; v2_2] ∧ HOLSYNTAX_TERM_TYPE x_6_x3_1_ v2_1 ∧
       HOLSYNTAX_TERM_TYPE x_5_x3_2_ v2_2) ∧
  ∀x_8_x4_1_ x_7_x4_2_ v.
    HOLSYNTAX_TERM_TYPE (Abs x_8_x4_1_ x_7_x4_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Abs» 4 3)) [v1_1; v1_2] ∧ HOLSYNTAX_TERM_TYPE x_8_x4_1_ v1_1 ∧
      HOLSYNTAX_TERM_TYPE x_7_x4_2_ v1_2 -/
def HOLSYNTAX_TERM_TYPE (x : holSyntax.term) (u : v) := u = HOLSYNTAX_TERM_v x

/- HOL4: ∀l t.
    HOLKERNEL_THM_v (Sequent l t) =
    Conv (SOME (TypeStamp «Sequent» 5 0)) [LIST_v HOLSYNTAX_TERM_v l; HOLSYNTAX_TERM_v t] -/
def HOLKERNEL_THM_v : holKernel.thm → v
  | .Sequent a0 a1 => Conv (some (TypeStamp (mlit "Sequent") 5 0)) [LIST_v HOLSYNTAX_TERM_v a0,HOLSYNTAX_TERM_v a1]

/- HOL4: ∀x_2_x1_1_ x_1_x1_2_ v.
    HOLKERNEL_THM_TYPE (Sequent x_2_x1_1_ x_1_x1_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Sequent» 5 0)) [v1_1; v1_2] ∧ LIST_TYPE HOLSYNTAX_TERM_TYPE x_2_x1_1_ v1_1 ∧
      HOLSYNTAX_TERM_TYPE x_1_x1_2_ v1_2 -/
def HOLKERNEL_THM_TYPE (x : holKernel.thm) (u : v) := u = HOLKERNEL_THM_v x

/- HOL4: AST_WORD_SIZE_v W64 = Conv (SOME (TypeStamp «W64» 6 1)) [] ∧ AST_WORD_SIZE_v W8 = Conv (SOME (TypeStamp «W8» 6 0)) [] -/
def AST_WORD_SIZE_v : ast.word_size → v
  | .W8 => Conv (some (TypeStamp (mlit "W8") 6 0)) []
  | .W64 => Conv (some (TypeStamp (mlit "W64") 6 1)) []

/- HOL4: (∀v. AST_WORD_SIZE_TYPE W8 v ⇔ v = Conv (SOME (TypeStamp «W8» 6 0)) []) ∧
  ∀v. AST_WORD_SIZE_TYPE W64 v ⇔ v = Conv (SOME (TypeStamp «W64» 6 1)) [] -/
def AST_WORD_SIZE_TYPE (x : ast.word_size) (u : v) := u = AST_WORD_SIZE_v x

/- HOL4: AST_PRIM_v_v BoolT = Conv (SOME (TypeStamp «Boolt» 7 0)) [] ∧
  AST_PRIM_v_v IntT = Conv (SOME (TypeStamp «Intt» 7 1)) [] ∧
  AST_PRIM_v_v CharT = Conv (SOME (TypeStamp «Chart» 7 2)) [] ∧
  AST_PRIM_v_v StrT = Conv (SOME (TypeStamp «Strt» 7 3)) [] ∧
  (∀w. AST_PRIM_v_v (WordT w) = Conv (SOME (TypeStamp «Wordt» 7 4)) [AST_WORD_SIZE_v w]) ∧
  AST_PRIM_v_v Float64T = Conv (SOME (TypeStamp «Float64t» 7 5)) [] -/
def AST_PRIM_v_v : ast.prim_type → v
  | .BoolT => Conv (some (TypeStamp (mlit "Boolt") 7 0)) []
  | .IntT => Conv (some (TypeStamp (mlit "Intt") 7 1)) []
  | .CharT => Conv (some (TypeStamp (mlit "Chart") 7 2)) []
  | .StrT => Conv (some (TypeStamp (mlit "Strt") 7 3)) []
  | .WordT a0 => Conv (some (TypeStamp (mlit "Wordt") 7 4)) [AST_WORD_SIZE_v a0]
  | .Float64T => Conv (some (TypeStamp (mlit "Float64t") 7 5)) []

/- HOL4: (∀v. AST_PRIM_TYPE_TYPE BoolT v ⇔ v = Conv (SOME (TypeStamp «Boolt» 7 0)) []) ∧
  (∀v. AST_PRIM_TYPE_TYPE IntT v ⇔ v = Conv (SOME (TypeStamp «Intt» 7 1)) []) ∧
  (∀v. AST_PRIM_TYPE_TYPE CharT v ⇔ v = Conv (SOME (TypeStamp «Chart» 7 2)) []) ∧
  (∀v. AST_PRIM_TYPE_TYPE StrT v ⇔ v = Conv (SOME (TypeStamp «Strt» 7 3)) []) ∧
  (∀x_1_x5_1_ v.
     AST_PRIM_TYPE_TYPE (WordT x_1_x5_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Wordt» 7 4)) [v2_1] ∧ AST_WORD_SIZE_TYPE x_1_x5_1_ v2_1) ∧
  ∀v. AST_PRIM_TYPE_TYPE Float64T v ⇔ v = Conv (SOME (TypeStamp «Float64t» 7 5)) [] -/
def AST_PRIM_TYPE_TYPE (x : ast.prim_type) (u : v) := u = AST_PRIM_v_v x

/- HOL4: AST_SHAPE_ASSERT_v AnyA = Conv (SOME (TypeStamp «Anya» 9 0)) [] ∧
  (∀p. AST_SHAPE_ASSERT_v (PrimA p) = Conv (SOME (TypeStamp «Prima» 9 1)) [AST_PRIM_v_v p]) ∧
  (∀i. AST_SHAPE_ASSERT_v (ConsA i) = Conv (SOME (TypeStamp «Consa» 9 2)) [NAMESPACE_ID_v STRING_v STRING_v i]) ∧
  (∀l. AST_SHAPE_ASSERT_v (TupleA l) = Conv (SOME (TypeStamp «Tuplea» 9 3)) [AST_SHAPE_ASSERT_v_aux_1 l]) ∧
  (∀s. AST_SHAPE_ASSERT_v (ListA s) = Conv (SOME (TypeStamp «Lista» 9 4)) [AST_SHAPE_ASSERT_v s]) ∧
  AST_SHAPE_ASSERT_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h.
    AST_SHAPE_ASSERT_v_aux_1 (h::t) =
    Conv (SOME (TypeStamp «::» 1 1)) [AST_SHAPE_ASSERT_v h; AST_SHAPE_ASSERT_v_aux_1 t] -/
def AST_SHAPE_ASSERT_v : ast.shape_assert → v
  | .AnyA => Conv (some (TypeStamp (mlit "Anya") 9 0)) []
  | .PrimA a0 => Conv (some (TypeStamp (mlit "Prima") 9 1)) [AST_PRIM_v_v a0]
  | .ConsA a0 => Conv (some (TypeStamp (mlit "Consa") 9 2)) [NAMESPACE_ID_v STRING_v STRING_v a0]
  | .TupleA a0 => Conv (some (TypeStamp (mlit "Tuplea") 9 3)) [LIST_v id (a0.map AST_SHAPE_ASSERT_v)]
  | .ListA a0 => Conv (some (TypeStamp (mlit "Lista") 9 4)) [AST_SHAPE_ASSERT_v a0]

/- HOL4: AST_SHAPE_ASSERT_v AnyA = Conv (SOME (TypeStamp «Anya» 9 0)) [] ∧
  (∀p. AST_SHAPE_ASSERT_v (PrimA p) = Conv (SOME (TypeStamp «Prima» 9 1)) [AST_PRIM_v_v p]) ∧
  (∀i. AST_SHAPE_ASSERT_v (ConsA i) = Conv (SOME (TypeStamp «Consa» 9 2)) [NAMESPACE_ID_v STRING_v STRING_v i]) ∧
  (∀l. AST_SHAPE_ASSERT_v (TupleA l) = Conv (SOME (TypeStamp «Tuplea» 9 3)) [AST_SHAPE_ASSERT_v_aux_1 l]) ∧
  (∀s. AST_SHAPE_ASSERT_v (ListA s) = Conv (SOME (TypeStamp «Lista» 9 4)) [AST_SHAPE_ASSERT_v s]) ∧
  AST_SHAPE_ASSERT_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h.
    AST_SHAPE_ASSERT_v_aux_1 (h::t) =
    Conv (SOME (TypeStamp «::» 1 1)) [AST_SHAPE_ASSERT_v h; AST_SHAPE_ASSERT_v_aux_1 t] -/
def AST_SHAPE_ASSERT_v_aux_1 := LIST_v AST_SHAPE_ASSERT_v

/- HOL4: (∀v. AST_SHAPE_ASSERT_TYPE AnyA v ⇔ v = Conv (SOME (TypeStamp «Anya» 9 0)) []) ∧
  (∀x_1_x2_1_ v.
     AST_SHAPE_ASSERT_TYPE (PrimA x_1_x2_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Prima» 9 1)) [v4_1] ∧ AST_PRIM_TYPE_TYPE x_1_x2_1_ v4_1) ∧
  (∀x_2_x3_1_ v.
     AST_SHAPE_ASSERT_TYPE (ConsA x_2_x3_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Consa» 9 2)) [v3_1] ∧ NAMESPACE_ID_TYPE STRING_TYPE STRING_TYPE x_2_x3_1_ v3_1) ∧
  (∀x_3_x4_1_ v.
     AST_SHAPE_ASSERT_TYPE (TupleA x_3_x4_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Tuplea» 9 3)) [v2_1] ∧ LIST_TYPE AST_SHAPE_ASSERT_TYPE x_3_x4_1_ v2_1) ∧
  ∀x_4_x5_1_ v.
    AST_SHAPE_ASSERT_TYPE (ListA x_4_x5_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Lista» 9 4)) [v1_1] ∧ AST_SHAPE_ASSERT_TYPE x_4_x5_1_ v1_1 -/
def AST_SHAPE_ASSERT_TYPE (x : ast.shape_assert) (u : v) := u = AST_SHAPE_ASSERT_v x

/- HOL4: Definition rc_test_def:
  rc_test (tm:term) (tys:(type # type) list) (s:mlstring) = (0:num) -/
def rc_test (_ : holSyntax.term) (_ : List (holSyntax.type × holSyntax.type)) (_ : mlstring) : Nat := 0

/- HOL4: ∀ffi po.
    runtime_check_test_st_6 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 10; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def runtime_check_test_st_6 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [],
    ffi := x.1, next_type_stamp := 10, next_exn_stamp := 4, eval_state := none,
    ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

/- HOL4: ∀ffi po.
    runtime_check_test_st_5 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 9; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def runtime_check_test_st_5 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [],
    ffi := x.1, next_type_stamp := 9, next_exn_stamp := 4, eval_state := none,
    ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

/- HOL4: ∀ffi po.
    runtime_check_test_st_4 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 8; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def runtime_check_test_st_4 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [],
    ffi := x.1, next_type_stamp := 8, next_exn_stamp := 4, eval_state := none,
    ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

/- HOL4: ∀ffi po.
    runtime_check_test_st_3 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 7; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def runtime_check_test_st_3 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [],
    ffi := x.1, next_type_stamp := 7, next_exn_stamp := 4, eval_state := none,
    ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

/- HOL4: ∀ffi po.
    runtime_check_test_st_2 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 6; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def runtime_check_test_st_2 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [],
    ffi := x.1, next_type_stamp := 6, next_exn_stamp := 4, eval_state := none,
    ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

/- HOL4: ∀ffi po.
    runtime_check_test_st_1 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 5; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def runtime_check_test_st_1 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [],
    ffi := x.1, next_type_stamp := 5, next_exn_stamp := 4, eval_state := none,
    ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

/- HOL4: ∀ffi po.
    runtime_check_test_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 4; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def runtime_check_test_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [],
    ffi := x.1, next_type_stamp := 4, next_exn_stamp := 4, eval_state := none,
    ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

/- HOL4: ∀ffi po.
    runtime_check_test_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def runtime_check_test_st (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [],
    ffi := x.1, next_type_stamp := 3, next_exn_stamp := 4, eval_state := none,
    ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

/- HOL4: runtime_check_test_env =
  write_cons «Some» (1,TypeStamp «Some» 2 1) (write_cons «None» (0,TypeStamp «None» 2 0) empty_env) -/
def runtime_check_test_env : sem_env v :=
  write_cons (mlit "Some") (1,TypeStamp (mlit "Some") 2 1) (write_cons (mlit "None") (0,TypeStamp (mlit "None") 2 0) empty_env)

/- HOL4: runtime_check_test_env_0 =
  write_cons «Tyapp» (2,TypeStamp «Tyapp» 3 1) (write_cons «Tyvar» (1,TypeStamp «Tyvar» 3 0) runtime_check_test_env) -/
def runtime_check_test_env_0 : sem_env v :=
  write_cons (mlit "Tyapp") (2,TypeStamp (mlit "Tyapp") 3 1) (write_cons (mlit "Tyvar") (1,TypeStamp (mlit "Tyvar") 3 0) runtime_check_test_env)

/- HOL4: runtime_check_test_env_1 =
  write_cons «Abs» (2,TypeStamp «Abs» 4 3)
    (write_cons «Comb» (2,TypeStamp «Comb» 4 2)
       (write_cons «Const» (2,TypeStamp «Const» 4 1) (write_cons «Var» (2,TypeStamp «Var» 4 0) runtime_check_test_env_0))) -/
def runtime_check_test_env_1 : sem_env v :=
  write_cons (mlit "Abs") (2,TypeStamp (mlit "Abs") 4 3)
      (write_cons (mlit "Comb") (2,TypeStamp (mlit "Comb") 4 2)
         (write_cons (mlit "Const") (2,TypeStamp (mlit "Const") 4 1) (write_cons (mlit "Var") (2,TypeStamp (mlit "Var") 4 0) runtime_check_test_env_0)))

/- HOL4: runtime_check_test_env_2 = write_cons «Sequent» (2,TypeStamp «Sequent» 5 0) runtime_check_test_env_1 -/
def runtime_check_test_env_2 : sem_env v :=
  write_cons (mlit "Sequent") (2,TypeStamp (mlit "Sequent") 5 0) runtime_check_test_env_1

/- HOL4: runtime_check_test_env_3 =
  write_cons «W64» (0,TypeStamp «W64» 6 1) (write_cons «W8» (0,TypeStamp «W8» 6 0) runtime_check_test_env_2) -/
def runtime_check_test_env_3 : sem_env v :=
  write_cons (mlit "W64") (0,TypeStamp (mlit "W64") 6 1) (write_cons (mlit "W8") (0,TypeStamp (mlit "W8") 6 0) runtime_check_test_env_2)

/- HOL4: runtime_check_test_env_4 =
  write_cons «Float64t» (0,TypeStamp «Float64t» 7 5)
    (write_cons «Wordt» (1,TypeStamp «Wordt» 7 4)
       (write_cons «Strt» (0,TypeStamp «Strt» 7 3)
          (write_cons «Chart» (0,TypeStamp «Chart» 7 2)
             (write_cons «Intt» (0,TypeStamp «Intt» 7 1)
                (write_cons «Boolt» (0,TypeStamp «Boolt» 7 0) runtime_check_test_env_3))))) -/
def runtime_check_test_env_4 : sem_env v :=
  write_cons (mlit "Float64t") (0,TypeStamp (mlit "Float64t") 7 5)
      (write_cons (mlit "Wordt") (1,TypeStamp (mlit "Wordt") 7 4)
         (write_cons (mlit "Strt") (0,TypeStamp (mlit "Strt") 7 3)
            (write_cons (mlit "Chart") (0,TypeStamp (mlit "Chart") 7 2)
               (write_cons (mlit "Intt") (0,TypeStamp (mlit "Intt") 7 1)
                  (write_cons (mlit "Boolt") (0,TypeStamp (mlit "Boolt") 7 0) runtime_check_test_env_3)))))

/- HOL4: runtime_check_test_env_5 =
  write_cons «Long» (2,TypeStamp «Long» 8 1) (write_cons «Short» (1,TypeStamp «Short» 8 0) runtime_check_test_env_4) -/
def runtime_check_test_env_5 : sem_env v :=
  write_cons (mlit "Long") (2,TypeStamp (mlit "Long") 8 1) (write_cons (mlit "Short") (1,TypeStamp (mlit "Short") 8 0) runtime_check_test_env_4)

/- HOL4: runtime_check_test_env_6 =
  write_cons «Lista» (1,TypeStamp «Lista» 9 4)
    (write_cons «Tuplea» (1,TypeStamp «Tuplea» 9 3)
       (write_cons «Consa» (1,TypeStamp «Consa» 9 2)
          (write_cons «Prima» (1,TypeStamp «Prima» 9 1)
             (write_cons «Anya» (0,TypeStamp «Anya» 9 0) runtime_check_test_env_5)))) -/
def runtime_check_test_env_6 : sem_env v :=
  write_cons (mlit "Lista") (1,TypeStamp (mlit "Lista") 9 4)
      (write_cons (mlit "Tuplea") (1,TypeStamp (mlit "Tuplea") 9 3)
         (write_cons (mlit "Consa") (1,TypeStamp (mlit "Consa") 9 2)
            (write_cons (mlit "Prima") (1,TypeStamp (mlit "Prima") 9 1)
               (write_cons (mlit "Anya") (0,TypeStamp (mlit "Anya") 9 0) runtime_check_test_env_5))))

/- HOL4: rc_test_v =
  Closure (merge_env runtime_check_test_env_6 init_env) «v2»
    (Fun «v3»
       (Fun «v1»
          (Let NONE (Assert (Var (Short «v2»)) (ConsA (Short «Const»)))
             (Let NONE (Assert (Var (Short «v3»)) (ListA (TupleA [ConsA (Short «Tyvar»); ConsA (Short «Tyvar»)])))
                (Let NONE (Assert (Var (Short «v1»)) (PrimA StrT)) (Lit (IntLit 0))))))) -/
def rc_test_v : v :=
  Closure (merge_env runtime_check_test_env_6 init_env) (mlit "v2")
      (Fun (mlit "v3")
         (Fun (mlit "v1")
            (Let none (Assert (ast.Ident («namespace».Short (mlit "v2"))) (ConsA («namespace».Short (mlit "Const"))))
               (Let none (Assert (ast.Ident («namespace».Short (mlit "v3"))) (ListA (TupleA [ConsA («namespace».Short (mlit "Tyvar")), ConsA («namespace».Short (mlit "Tyvar"))])))
                  (Let none (Assert (ast.Ident («namespace».Short (mlit "v1"))) (PrimA StrT)) (Lit (IntLit 0)))))))

/- HOL4: runtime_check_test_env_7 = write «rc_test» rc_test_v runtime_check_test_env_6 -/
def runtime_check_test_env_7 : sem_env v :=
  write (mlit "rc_test") rc_test_v runtime_check_test_env_6

/- HOL4: runtime_check_test$@temp____rc_test_code____ -/
opaque temp_rc_test_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: (HOLSYNTAX_TERM_TYPE --> LIST_TYPE (PAIR_TYPE HOLSYNTAX_TYPE_TYPE HOLSYNTAX_TYPE_TYPE) --> STRING_TYPE --> NUM) rc_test
  rc_test_v -/
theorem rc_test_v_thm :
    Arrow HOLSYNTAX_TERM_TYPE
      (Arrow (LIST_TYPE (PAIR_TYPE HOLSYNTAX_TYPE_TYPE HOLSYNTAX_TYPE_TYPE))
        (Arrow STRING_TYPE NUM)) rc_test rc_test_v := by
  let e := merge_env runtime_check_test_env_6 init_env
  have hc : nsLookup e.c (Short (mlit "Const")) = some (2,TypeStamp (mlit "Const") 4 1) := by
    simp +decide [e,merge_env,runtime_check_test_env_6,runtime_check_test_env_5,
      runtime_check_test_env_4,runtime_check_test_env_3,runtime_check_test_env_2,
      runtime_check_test_env_1,runtime_check_test_env_0,runtime_check_test_env,
      write_cons,empty_env,nsAppend,nsSing,nsEmpty,nsLookup,ALOOKUP,mlit,HOL.lit,init_env]
  have ht : nsLookup e.c (Short (mlit "Tyvar")) = some (1,TypeStamp (mlit "Tyvar") 3 0) := by
    simp +decide [e,merge_env,runtime_check_test_env_6,runtime_check_test_env_5,
      runtime_check_test_env_4,runtime_check_test_env_3,runtime_check_test_env_2,
      runtime_check_test_env_1,runtime_check_test_env_0,runtime_check_test_env,
      write_cons,empty_env,nsAppend,nsSing,nsEmpty,nsLookup,ALOOKUP,mlit,HOL.lit,init_env]
  have ty : ∀ x w, HOLSYNTAX_TYPE_TYPE x w → check_shape e.c (ConsA (Short (mlit "Tyvar"))) w := by
    rintro x w rfl
    cases x <;> simp [check_shape,con_arity,ht,HOLSYNTAX_v_v,pmatch,pmatch_list,
      same_type,same_ctor,REPLICATE,LENGTH]
  have tm : ∀ x w, HOLSYNTAX_TERM_TYPE x w → check_shape e.c (ConsA (Short (mlit "Const"))) w := by
    rintro x w rfl
    cases x <;> simp [check_shape,con_arity,hc,HOLSYNTAX_TERM_v,pmatch,pmatch_list,
      same_type,same_ctor,REPLICATE,LENGTH]
  unfold rc_test_v
  apply (Eval_Fun_rw ..).mp
  apply Eval_Fun
  intro u x hx
  apply Eval_Fun
  intro v l hl
  apply Eval_Fun
  intro w s hs
  let env := write (mlit "v1") w (write (mlit "v3") v (write (mlit "v2") u e))
  have look (n) : nsLookup env.v (Short n) =
      if mlit "v1" = n then some w else if mlit "v3" = n then some v else
      if mlit "v2" = n then some u else nsLookup e.v (Short n) := by
    unfold env write
    cases h : e.v
    simp [nsBind,nsLookup,ALOOKUP]
  refine Eval_pure_seq env _ _ HOLSYNTAX_TERM_TYPE NUM x 0 ?_ ?_
  · apply Eval_Assert _ _ _ _ _ AnyA
    exact ⟨Eval_Var_Short _ _ hx _ _ (by rw [look]; simp +decide [mlit,HOL.lit]),tm x⟩
  refine Eval_pure_seq env _ _ (LIST_TYPE (PAIR_TYPE HOLSYNTAX_TYPE_TYPE HOLSYNTAX_TYPE_TYPE)) NUM l 0 ?_ ?_
  · apply Eval_Assert _ _ _ _ _ AnyA
    exact ⟨Eval_Var_Short _ _ hl _ _ (by rw [look]; simp +decide [mlit,HOL.lit]),
      LIST_TYPE_check_shape e.c _ _ (PAIR_TYPE_check_shape e.c _ _ _ _ ty ty) l⟩
  refine Eval_pure_seq env _ _ STRING_TYPE NUM s 0 ?_ (Eval_Val_NUM _ 0)
  apply Eval_Assert _ _ _ _ _ AnyA
  exact ⟨Eval_Var_Short _ _ hs _ _ (by rw [look]; simp),STRING_TYPE_check_shape e.c s⟩

end runtime_check_test
