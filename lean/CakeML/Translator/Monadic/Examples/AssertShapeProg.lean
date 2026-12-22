import CakeML.Translator.Monadic.MlMonadTranslator
import CakeML.Prelude.BasisSizes

noncomputable section
open Classical
namespace assert_shapeProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open cfHeapsBase set_sep ml_monadBase
open ml_monad_translator (handle_all)
open ml_monad_translatorBase
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: (∀t_'a_v. OPTION_v t_'a_v NONE = Conv (SOME (TypeStamp «None» 2 0)) []) ∧
  ∀t_'a_v a. OPTION_v t_'a_v (SOME a) = Conv (SOME (TypeStamp «Some» 2 1)) [t_'a_v a] -/
def OPTION_v (a : α → v) : Option α → v
  | none => Conv (some (TypeStamp (mlit "None") 2 0)) []
  | some x => Conv (some (TypeStamp (mlit "Some") 2 1)) [a x]
/- HOL4: (∀a v. OPTION_TYPE a NONE v ⇔ v = Conv (SOME (TypeStamp «None» 2 0)) []) ∧
  ∀a x_1_x2_1_ v.
    OPTION_TYPE a (SOME x_1_x2_1_) v ⇔ ∃v1_1. v = Conv (SOME (TypeStamp «Some» 2 1)) [v1_1] ∧ a x_1_x2_1_ v1_1 -/
def OPTION_TYPE (a : α → v → Prop) : Option α → v → Prop
  | none, w => w = Conv (some (TypeStamp (mlit "None") 2 0)) []
  | some x, w => ∃ u, w = Conv (some (TypeStamp (mlit "Some") 2 1)) [u] ∧ a x u
/- HOL4: Datatype:
  state_exn = Fail string
End -/
inductive state_exn where
  | Fail : string → state_exn
  deriving Nonempty
export state_exn (Fail)
/- HOL4: ∀e1. failwith e1 = (λstate. (M_failure (Fail e1),state)) -/
def raise_Fail (x0 : string) : M Unit β state_exn := fun s => (M_failure (Fail x0),s)
/- HOL4: ∀x f.
    handle_Fail x f =
    (λstate. case x state of (M_success y,state) => (M_success y,state) | (M_failure (Fail e1),state) => f e1 state) -/
def handle_Fail (x : M Unit β state_exn) (f : string → M Unit β state_exn) : M Unit β state_exn := fun s =>
  match x s with
  | (.M_failure (.Fail x0),t) => f x0 t
  | r => r
/- HOL4: ∀s. STATE_EXN_v (Fail s) = Conv (SOME (ExnStamp 4)) [LIST_v CHAR_v s] -/
def STATE_EXN_v : state_exn → v
  | .Fail x0 => Conv (some (ExnStamp 4)) [LIST_v CHAR_v x0]
/- HOL4: ∀x_1_x1_1_ v.
    STATE_EXN_TYPE (Fail x_1_x1_1_) v ⇔ ∃v1_1. v = Conv (SOME (ExnStamp 4)) [v1_1] ∧ LIST_TYPE CHAR x_1_x1_1_ v1_1 -/
def STATE_EXN_TYPE : state_exn → v → Prop
  | .Fail x0,w => ∃ u0, w = Conv (some (ExnStamp 4)) [u0] ∧ LIST_TYPE CHAR x0 u0
/- HOL4: WORD_SIZE_v W64 = Conv (SOME (TypeStamp «W64» 3 1)) [] ∧ WORD_SIZE_v W8 = Conv (SOME (TypeStamp «W8» 3 0)) [] -/
def WORD_SIZE_v : word_size → v
  | .W8 => Conv (some (TypeStamp (mlit "W8") 3 0)) []
  | .W64 => Conv (some (TypeStamp (mlit "W64") 3 1)) []
/- HOL4: (∀v. WORD_SIZE_TYPE W8 v ⇔ v = Conv (SOME (TypeStamp «W8» 3 0)) []) ∧
  ∀v. WORD_SIZE_TYPE W64 v ⇔ v = Conv (SOME (TypeStamp «W64» 3 1)) [] -/
def WORD_SIZE_TYPE (x : word_size) (w : v) := w = WORD_SIZE_v x
/- HOL4: PRIM_v_v BoolT = Conv (SOME (TypeStamp «Boolt» 4 0)) [] ∧ PRIM_v_v IntT = Conv (SOME (TypeStamp «Intt» 4 1)) [] ∧
  PRIM_v_v CharT = Conv (SOME (TypeStamp «Chart» 4 2)) [] ∧ PRIM_v_v StrT = Conv (SOME (TypeStamp «Strt» 4 3)) [] ∧
  (∀w. PRIM_v_v (WordT w) = Conv (SOME (TypeStamp «Wordt» 4 4)) [WORD_SIZE_v w]) ∧
  PRIM_v_v Float64T = Conv (SOME (TypeStamp «Float64t» 4 5)) [] -/
def PRIM_v_v : prim_type → v
  | .BoolT => Conv (some (TypeStamp (mlit "Boolt") 4 0)) []
  | .IntT => Conv (some (TypeStamp (mlit "Intt") 4 1)) []
  | .CharT => Conv (some (TypeStamp (mlit "Chart") 4 2)) []
  | .StrT => Conv (some (TypeStamp (mlit "Strt") 4 3)) []
  | .WordT x => Conv (some (TypeStamp (mlit "Wordt") 4 4)) [WORD_SIZE_v x]
  | .Float64T => Conv (some (TypeStamp (mlit "Float64t") 4 5)) []
/- HOL4: (∀v. PRIM_TYPE_TYPE BoolT v ⇔ v = Conv (SOME (TypeStamp «Boolt» 4 0)) []) ∧
  (∀v. PRIM_TYPE_TYPE IntT v ⇔ v = Conv (SOME (TypeStamp «Intt» 4 1)) []) ∧
  (∀v. PRIM_TYPE_TYPE CharT v ⇔ v = Conv (SOME (TypeStamp «Chart» 4 2)) []) ∧
  (∀v. PRIM_TYPE_TYPE StrT v ⇔ v = Conv (SOME (TypeStamp «Strt» 4 3)) []) ∧
  (∀x_1_x5_1_ v.
     PRIM_TYPE_TYPE (WordT x_1_x5_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Wordt» 4 4)) [v2_1] ∧ WORD_SIZE_TYPE x_1_x5_1_ v2_1) ∧
  ∀v. PRIM_TYPE_TYPE Float64T v ⇔ v = Conv (SOME (TypeStamp «Float64t» 4 5)) [] -/
def PRIM_TYPE_TYPE (x : prim_type) (w : v) := w = PRIM_v_v x
/- HOL4: (∀t_'m_v t_'n_v n. ID_v t_'m_v t_'n_v (Short n) = Conv (SOME (TypeStamp «Short» 5 0)) [t_'n_v n]) ∧
  ∀t_'m_v t_'n_v m i.
    ID_v t_'m_v t_'n_v (Long m i) = Conv (SOME (TypeStamp «Long» 5 1)) [t_'m_v m; ID_v t_'m_v t_'n_v i] -/
def ID_v (a : α → v) (b : β → v) : «namespace».id α β → v
  | .Short x => Conv (some (TypeStamp (mlit "Short") 5 0)) [b x]
  | .Long x y => Conv (some (TypeStamp (mlit "Long") 5 1)) [a x, ID_v a b y]
/- HOL4: (∀m n x_1_x1_1_ v.
     ID_TYPE m n (Short x_1_x1_1_) v ⇔ ∃v2_1. v = Conv (SOME (TypeStamp «Short» 5 0)) [v2_1] ∧ n x_1_x1_1_ v2_1) ∧
  ∀m n x_3_x2_1_ x_2_x2_2_ v.
    ID_TYPE m n (Long x_3_x2_1_ x_2_x2_2_) v ⇔
    ∃v1_1 v1_2. v = Conv (SOME (TypeStamp «Long» 5 1)) [v1_1; v1_2] ∧ m x_3_x2_1_ v1_1 ∧ ID_TYPE m n x_2_x2_2_ v1_2 -/
def ID_TYPE (a : α → v → Prop) (b : β → v → Prop) : «namespace».id α β → v → Prop
  | .Short x,w => ∃ z, w = Conv (some (TypeStamp (mlit "Short") 5 0)) [z] ∧ b x z
  | .Long x y,w => ∃ u z, w = Conv (some (TypeStamp (mlit "Long") 5 1)) [u,z] ∧ a x u ∧ ID_TYPE a b y z
mutual
/- HOL4: SHAPE_ASSERT_v AnyA = Conv (SOME (TypeStamp «Anya» 6 0)) [] ∧
  (∀p. SHAPE_ASSERT_v (PrimA p) = Conv (SOME (TypeStamp «Prima» 6 1)) [PRIM_v_v p]) ∧
  (∀i. SHAPE_ASSERT_v (ConsA i) = Conv (SOME (TypeStamp «Consa» 6 2)) [ID_v STRING_v STRING_v i]) ∧
  (∀l. SHAPE_ASSERT_v (TupleA l) = Conv (SOME (TypeStamp «Tuplea» 6 3)) [SHAPE_ASSERT_v_aux_1 l]) ∧
  (∀s. SHAPE_ASSERT_v (ListA s) = Conv (SOME (TypeStamp «Lista» 6 4)) [SHAPE_ASSERT_v s]) ∧
  SHAPE_ASSERT_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h. SHAPE_ASSERT_v_aux_1 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [SHAPE_ASSERT_v h; SHAPE_ASSERT_v_aux_1 t] -/
def SHAPE_ASSERT_v : shape_assert → v
  | .AnyA => Conv (some (TypeStamp (mlit "Anya") 6 0)) []
  | .PrimA x => Conv (some (TypeStamp (mlit "Prima") 6 1)) [PRIM_v_v x]
  | .ConsA x => Conv (some (TypeStamp (mlit "Consa") 6 2)) [ID_v STRING_v STRING_v x]
  | .TupleA xs => Conv (some (TypeStamp (mlit "Tuplea") 6 3)) [SHAPE_ASSERT_v_aux_1 xs]
  | .ListA x => Conv (some (TypeStamp (mlit "Lista") 6 4)) [SHAPE_ASSERT_v x]
/- HOL4: SHAPE_ASSERT_v AnyA = Conv (SOME (TypeStamp «Anya» 6 0)) [] ∧
  (∀p. SHAPE_ASSERT_v (PrimA p) = Conv (SOME (TypeStamp «Prima» 6 1)) [PRIM_v_v p]) ∧
  (∀i. SHAPE_ASSERT_v (ConsA i) = Conv (SOME (TypeStamp «Consa» 6 2)) [ID_v STRING_v STRING_v i]) ∧
  (∀l. SHAPE_ASSERT_v (TupleA l) = Conv (SOME (TypeStamp «Tuplea» 6 3)) [SHAPE_ASSERT_v_aux_1 l]) ∧
  (∀s. SHAPE_ASSERT_v (ListA s) = Conv (SOME (TypeStamp «Lista» 6 4)) [SHAPE_ASSERT_v s]) ∧
  SHAPE_ASSERT_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h. SHAPE_ASSERT_v_aux_1 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [SHAPE_ASSERT_v h; SHAPE_ASSERT_v_aux_1 t] -/
def SHAPE_ASSERT_v_aux_1 : List shape_assert → v
  | [] => Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x::xs => Conv (some (TypeStamp (mlit "::") 1 1)) [SHAPE_ASSERT_v x, SHAPE_ASSERT_v_aux_1 xs]
end
/- HOL4: (∀v. SHAPE_ASSERT_TYPE AnyA v ⇔ v = Conv (SOME (TypeStamp «Anya» 6 0)) []) ∧
  (∀x_1_x2_1_ v.
     SHAPE_ASSERT_TYPE (PrimA x_1_x2_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Prima» 6 1)) [v4_1] ∧ PRIM_TYPE_TYPE x_1_x2_1_ v4_1) ∧
  (∀x_2_x3_1_ v.
     SHAPE_ASSERT_TYPE (ConsA x_2_x3_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Consa» 6 2)) [v3_1] ∧ ID_TYPE STRING_TYPE STRING_TYPE x_2_x3_1_ v3_1) ∧
  (∀x_3_x4_1_ v.
     SHAPE_ASSERT_TYPE (TupleA x_3_x4_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Tuplea» 6 3)) [v2_1] ∧ LIST_TYPE SHAPE_ASSERT_TYPE x_3_x4_1_ v2_1) ∧
  ∀x_4_x5_1_ v.
    SHAPE_ASSERT_TYPE (ListA x_4_x5_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Lista» 6 4)) [v1_1] ∧ SHAPE_ASSERT_TYPE x_4_x5_1_ v1_1 -/
def SHAPE_ASSERT_TYPE (x : shape_assert) (w : v) := w = SHAPE_ASSERT_v x
/- HOL4: ∀n xs.
    check_args n xs =
    pure_seq (assert_shape (PrimA IntT) n)
      (pure_seq (assert_shape (ListA (TupleA [PrimA IntT; PrimA StrT])) xs)
         (if n = 0 then failwith "zero" else st_ex_return n)) -/
def check_args (n : Nat) (xs : List (Int × mlstring)) : M Unit Nat state_exn :=
  pure_seq (assert_shape (PrimA IntT) n) (pure_seq (assert_shape (ListA (TupleA [PrimA IntT,PrimA StrT])) xs)
    (if n = 0 then raise_Fail (HOL.lit "zero") else st_ex_return n))
/- HOL4: assert_shapeProg_env =
  write_cons «Some» (1,TypeStamp «Some» 2 1) (write_cons «None» (0,TypeStamp «None» 2 0) empty_env) -/
def assert_shapeProg_env : sem_env v :=
  write_cons (mlit "Some") (1,TypeStamp (mlit "Some") 2 1) (write_cons (mlit "None") (0,TypeStamp (mlit "None") 2 0) empty_env)
/- HOL4: assert_shapeProg_env_0 =
  write_cons «Fail» (LENGTH [Atapp [Atapp [] (Short «char»)] (Short «list»)],ExnStamp 4) assert_shapeProg_env -/
def assert_shapeProg_env_0 : sem_env v :=
  write_cons (mlit "Fail") (LENGTH [ast.Atapp [ast.Atapp [] (Short (mlit "char"))] (Short (mlit "list"))],ExnStamp 4) assert_shapeProg_env
/- HOL4: assert_shapeProg_env_1 =
  write_cons «W64» (0,TypeStamp «W64» 3 1) (write_cons «W8» (0,TypeStamp «W8» 3 0) assert_shapeProg_env_0) -/
def assert_shapeProg_env_1 : sem_env v :=
  write_cons (mlit "W64") (0,TypeStamp (mlit "W64") 3 1) (write_cons (mlit "W8") (0,TypeStamp (mlit "W8") 3 0) assert_shapeProg_env_0)
/- HOL4: assert_shapeProg_env_2 =
  write_cons «Float64t» (0,TypeStamp «Float64t» 4 5)
    (write_cons «Wordt» (1,TypeStamp «Wordt» 4 4)
       (write_cons «Strt» (0,TypeStamp «Strt» 4 3)
          (write_cons «Chart» (0,TypeStamp «Chart» 4 2)
             (write_cons «Intt» (0,TypeStamp «Intt» 4 1)
                (write_cons «Boolt» (0,TypeStamp «Boolt» 4 0) assert_shapeProg_env_1))))) -/
def assert_shapeProg_env_2 : sem_env v :=
  write_cons (mlit "Float64t") (0,TypeStamp (mlit "Float64t") 4 5) (write_cons (mlit "Wordt") (1,TypeStamp (mlit "Wordt") 4 4) (write_cons (mlit "Strt") (0,TypeStamp (mlit "Strt") 4 3) (write_cons (mlit "Chart") (0,TypeStamp (mlit "Chart") 4 2) (write_cons (mlit "Intt") (0,TypeStamp (mlit "Intt") 4 1) (write_cons (mlit "Boolt") (0,TypeStamp (mlit "Boolt") 4 0) assert_shapeProg_env_1)))))
/- HOL4: assert_shapeProg_env_3 =
  write_cons «Long» (2,TypeStamp «Long» 5 1) (write_cons «Short» (1,TypeStamp «Short» 5 0) assert_shapeProg_env_2) -/
def assert_shapeProg_env_3 : sem_env v :=
  write_cons (mlit "Long") (2,TypeStamp (mlit "Long") 5 1) (write_cons (mlit "Short") (1,TypeStamp (mlit "Short") 5 0) assert_shapeProg_env_2)
/- HOL4: assert_shapeProg_env_4 =
  write_cons «Lista» (1,TypeStamp «Lista» 6 4)
    (write_cons «Tuplea» (1,TypeStamp «Tuplea» 6 3)
       (write_cons «Consa» (1,TypeStamp «Consa» 6 2)
          (write_cons «Prima» (1,TypeStamp «Prima» 6 1)
             (write_cons «Anya» (0,TypeStamp «Anya» 6 0) assert_shapeProg_env_3)))) -/
def assert_shapeProg_env_4 : sem_env v :=
  write_cons (mlit "Lista") (1,TypeStamp (mlit "Lista") 6 4) (write_cons (mlit "Tuplea") (1,TypeStamp (mlit "Tuplea") 6 3) (write_cons (mlit "Consa") (1,TypeStamp (mlit "Consa") 6 2) (write_cons (mlit "Prima") (1,TypeStamp (mlit "Prima") 6 1) (write_cons (mlit "Anya") (0,TypeStamp (mlit "Anya") 6 0) assert_shapeProg_env_3))))
/- HOL4: check_args_v =
  Closure (merge_env assert_shapeProg_env_4 init_env) «v1»
    (Fun «v2»
       (Let NONE (Assert (Var (Short «v1»)) (PrimA IntT))
          (Let NONE (Assert (Var (Short «v2»)) (ListA (TupleA [PrimA IntT; PrimA StrT])))
             (If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)])
                (Raise
                   (Con (SOME (Short «Fail»))
                      [Con (SOME (Short «::»))
                         [Lit (Char #"z");
                          Con (SOME (Short «::»))
                            [Lit (Char #"e");
                             Con (SOME (Short «::»))
                               [Lit (Char #"r"); Con (SOME (Short «::»)) [Lit (Char #"o"); Con (SOME (Short «[]»)) []]]]]]))
                (Var (Short «v1»)))))) -/
def check_args_v : v :=
  Closure (merge_env assert_shapeProg_env_4 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.Let none (ast.Assert (ast.Var (Short (mlit "v1"))) (PrimA IntT)) (ast.Let none (ast.Assert (ast.Var (Short (mlit "v2"))) (ListA (TupleA [PrimA IntT, PrimA StrT]))) (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 0)]) (ast.Raise (ast.Con (some (Short (mlit "Fail"))) [ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (HOL.CHR 122)), ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (HOL.CHR 101)), ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (HOL.CHR 114)), ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (HOL.CHR 111)), ast.Con (some (Short (mlit "[]"))) []]]]]])) (ast.Var (Short (mlit "v1")))))))
/- HOL4: assert_shapeProg_env_5 = write «check_args» check_args_v assert_shapeProg_env_4 -/
def assert_shapeProg_env_5 : sem_env v :=
  write (mlit "check_args") check_args_v assert_shapeProg_env_4
/- HOL4: ∀ffi po.
    assert_shapeProg_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def assert_shapeProg_st (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 3, next_exn_stamp := 4, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    assert_shapeProg_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def assert_shapeProg_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    assert_shapeProg_st_1 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 4; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def assert_shapeProg_st_1 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 4, next_exn_stamp := 5, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    assert_shapeProg_st_2 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 5; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def assert_shapeProg_st_2 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 5, next_exn_stamp := 5, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    assert_shapeProg_st_3 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 6; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def assert_shapeProg_st_3 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 6, next_exn_stamp := 5, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    assert_shapeProg_st_4 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 7; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def assert_shapeProg_st_4 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 7, next_exn_stamp := 5, ptr_eq_oracle := x.2}

private structure TemporaryCode where
  temp_check_args_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: assert_shapeProg$@temp____check_args_code____ : exp -/
def temp_check_args_code : ast.exp := temporaryCode.temp_check_args_code
/- HOL4: STATE_STORE = (λstate. emp) -/
/- HOL4: STATE_STORE = (λstate. emp) -/
def STATE_STORE (_ : Unit) : hprop := emp
/- HOL4: ∀a0 f. state_exn_CASE (Fail a0) f = f a0 -/
def state_exn_CASE {ρ : Type} (z : state_exn) (h0 : (string) → ρ) : ρ :=
  match z with
  | .Fail x0 => h0 x0
/- HOL4: ∀a0. state_exn_size (Fail a0) = 1 + list_size char_size a0 -/
/- HOL4: ∀a0. state_exn_size (Fail a0) = 1 + list_size char_size a0 -/
def state_exn_size : state_exn → Nat
  | .Fail x0 => 1 + list_size char_size x0
/- HOL4: (∀a. state_exn_ABS (state_exn_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_exn_REP (state_exn_ABS r) = r -/
private structure state_exnBij where
  abs : ((string)) → state_exn
  rep : state_exn → ((string))
  left : ∀ x, abs (rep x) = x
  right : ∀ y, rep (abs y) = y
private def state_exnFrom : ((string)) → state_exn
  | (x0) => .Fail x0
private def state_exnTo : state_exn → ((string))
  | .Fail x0 => (x0)
private def state_exnChoice : state_exnBij  :=
  Classical.choice ⟨⟨state_exnFrom, state_exnTo, by intro x; cases x <;> rfl, by
    intro y
    repeat' first | rfl | cases ‹_ ⊕ _› | cases ‹_ × _›
  ⟩⟩
/- HOL4: (∀a. state_exn_ABS (state_exn_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_exn_REP (state_exn_ABS r) = r -/
def state_exn_ABS := (state_exnChoice ).abs
/- HOL4: (∀a. state_exn_ABS (state_exn_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_exn_REP (state_exn_ABS r) = r -/
def state_exn_REP := (state_exnChoice ).rep
/- HOL4: state_exn_CONS = state_exn_ABS -/
/- HOL4: state_exn_CONS = state_exn_ABS -/
def state_exn_CONS := (state_exnChoice ).abs

/- HOL4: Overload failwith = ``raise_Fail`` -/
abbrev failwith : string → M Unit β state_exn := raise_Fail

end assert_shapeProg
