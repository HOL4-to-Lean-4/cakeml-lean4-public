-- Translation of CakeML `basis/SexpProgScript.sml` (milestone 7).
import CakeML.Basis.Pure.Mlsexp
import CakeML.Aux.M7PartC.Eval
import CakeML.Aux.M7PartC.Heap
import CakeML.Translator.MlTranslator
import CakeML.Translator.StdPrelude
import CakeML.Basis.MlbasicsProg
import CakeML.Basis.FsFFIProps
import CakeML.Basis.TextIOProg
import CakeML.Basis.TextIOProof

noncomputable section
open Classical
namespace SexpProg
open _root_.Aux.M7PartC
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open mlsexp TextIOProg
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {φ : Type}

mutual
/- HOL4: (∀m. SEXP_v (Atom m) = Conv (SOME (TypeStamp «Atom» 16 0)) [STRING_v m]) ∧
  (∀l. SEXP_v (Expr l) = Conv (SOME (TypeStamp «Expr» 16 1)) [SEXP_v_aux_1 l]) -/
def SEXP_v : sexp → v
  | .Atom m => Conv (some (TypeStamp (mlit "Atom") 16 0)) [STRING_v m]
  | .Expr l => Conv (some (TypeStamp (mlit "Expr") 16 1)) [SEXP_v_aux_1 l]
/- HOL4: SEXP_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h. SEXP_v_aux_1 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [SEXP_v h; SEXP_v_aux_1 t] -/
def SEXP_v_aux_1 : List sexp → v
  | [] => Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | h :: t => Conv (some (TypeStamp (mlit "::") 1 1)) [SEXP_v h, SEXP_v_aux_1 t]
end

mutual
/- HOL4: (∀x_1_x1_1_ v.
     SEXP_TYPE (Atom x_1_x1_1_) v ⇔ ∃v2_1. v = Conv (SOME (TypeStamp «Atom» 16 0)) [v2_1] ∧ STRING_TYPE x_1_x1_1_ v2_1) ∧
  ∀x_2_x2_1_ v.
    SEXP_TYPE (Expr x_2_x2_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Expr» 16 1)) [v1_1] ∧ LIST_TYPE SEXP_TYPE x_2_x2_1_ v1_1 -/
def SEXP_TYPE : sexp → v → Prop
  | .Atom x, v => ∃ v2_1, v = Conv (some (TypeStamp (mlit "Atom") 16 0)) [v2_1] ∧ STRING_TYPE x v2_1
  | .Expr x, v => ∃ v1_1, v = Conv (some (TypeStamp (mlit "Expr") 16 1)) [v1_1] ∧ Aux.SEXP_TYPE_list x v1_1
/- HOL4: LIST_TYPE SEXP_TYPE (the instance used above) -/
def Aux.SEXP_TYPE_list : List sexp → v → Prop
  | x :: xs, u => ∃ y z, u = Conv (some (TypeStamp (mlit "::") 1 1)) [y, z] ∧ SEXP_TYPE x y ∧ Aux.SEXP_TYPE_list xs z
  | [], u => u = Conv (some (TypeStamp (mlit "[]") 1 0)) []
end

mutual
/- HOL4: (∀m. STR_TREE_v (Str m) = Conv (SOME (TypeStamp «Str» 17 0)) [STRING_v m]) ∧
  (∀l. STR_TREE_v (Trees l) = Conv (SOME (TypeStamp «Trees» 17 1)) [STR_TREE_v_aux_1 l]) ∧
  (∀s. STR_TREE_v (GrabLine s) = Conv (SOME (TypeStamp «Grabline» 17 2)) [STR_TREE_v s]) -/
def STR_TREE_v : str_tree → v
  | .Str m => Conv (some (TypeStamp (mlit "Str") 17 0)) [STRING_v m]
  | .Trees l => Conv (some (TypeStamp (mlit "Trees") 17 1)) [STR_TREE_v_aux_1 l]
  | .GrabLine s => Conv (some (TypeStamp (mlit "Grabline") 17 2)) [STR_TREE_v s]
/- HOL4: STR_TREE_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h. STR_TREE_v_aux_1 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [STR_TREE_v h; STR_TREE_v_aux_1 t] -/
def STR_TREE_v_aux_1 : List str_tree → v
  | [] => Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | h :: t => Conv (some (TypeStamp (mlit "::") 1 1)) [STR_TREE_v h, STR_TREE_v_aux_1 t]
end

mutual
/- HOL4: (∀x_1_x1_1_ v.
     STR_TREE_TYPE (Str x_1_x1_1_) v ⇔ ∃v3_1. v = Conv (SOME (TypeStamp «Str» 17 0)) [v3_1] ∧ STRING_TYPE x_1_x1_1_ v3_1) ∧
  (∀x_2_x2_1_ v.
     STR_TREE_TYPE (Trees x_2_x2_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Trees» 17 1)) [v2_1] ∧ LIST_TYPE STR_TREE_TYPE x_2_x2_1_ v2_1) ∧
  ∀x_3_x3_1_ v.
    STR_TREE_TYPE (GrabLine x_3_x3_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Grabline» 17 2)) [v1_1] ∧ STR_TREE_TYPE x_3_x3_1_ v1_1 -/
def STR_TREE_TYPE : str_tree → v → Prop
  | .Str x, v => ∃ v3_1, v = Conv (some (TypeStamp (mlit "Str") 17 0)) [v3_1] ∧ STRING_TYPE x v3_1
  | .Trees x, v => ∃ v2_1, v = Conv (some (TypeStamp (mlit "Trees") 17 1)) [v2_1] ∧ Aux.STR_TREE_TYPE_list x v2_1
  | .GrabLine x, v => ∃ v1_1, v = Conv (some (TypeStamp (mlit "Grabline") 17 2)) [v1_1] ∧ STR_TREE_TYPE x v1_1
/- HOL4: LIST_TYPE STR_TREE_TYPE (the instance used above) -/
def Aux.STR_TREE_TYPE_list : List str_tree → v → Prop
  | x :: xs, u => ∃ y z, u = Conv (some (TypeStamp (mlit "::") 1 1)) [y, z] ∧ STR_TREE_TYPE x y ∧ Aux.STR_TREE_TYPE_list xs z
  | [], u => u = Conv (some (TypeStamp (mlit "[]") 1 0)) []
end

/- HOL4: MLSEXP_TOKEN_v OPEN = Conv (SOME (TypeStamp «Open» 18 0)) [] ∧
  MLSEXP_TOKEN_v CLOSE = Conv (SOME (TypeStamp «Close» 18 1)) [] ∧
  ∀m. MLSEXP_TOKEN_v (SYMBOL m) = Conv (SOME (TypeStamp «Symbol» 18 2)) [STRING_v m] -/
def MLSEXP_TOKEN_v : token → v
  | .OPEN => Conv (some (TypeStamp (mlit "Open") 18 0)) []
  | .CLOSE => Conv (some (TypeStamp (mlit "Close") 18 1)) []
  | .SYMBOL m => Conv (some (TypeStamp (mlit "Symbol") 18 2)) [STRING_v m]
/- HOL4: (∀v. MLSEXP_TOKEN_TYPE OPEN v ⇔ v = Conv (SOME (TypeStamp «Open» 18 0)) []) ∧
  (∀v. MLSEXP_TOKEN_TYPE CLOSE v ⇔ v = Conv (SOME (TypeStamp «Close» 18 1)) []) ∧
  ∀x_1_x3_1_ v.
    MLSEXP_TOKEN_TYPE (SYMBOL x_1_x3_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Symbol» 18 2)) [v1_1] ∧ STRING_TYPE x_1_x3_1_ v1_1 -/
def MLSEXP_TOKEN_TYPE : token → v → Prop
  | .OPEN, v => v = (Conv (some (TypeStamp (mlit "Open") 18 0)) [])
  | .CLOSE, v => v = (Conv (some (TypeStamp (mlit "Close") 18 1)) [])
  | .SYMBOL x_1_x3_1_, v => ∃ v1_1, (v = (Conv (some (TypeStamp (mlit "Symbol") 18 2)) [v1_1])) ∧ (STRING_TYPE x_1_x3_1_ v1_1)
/- HOL4: (∀p. MLSEXP_PRETTY_v (Parenthesis p) = Conv (SOME (TypeStamp «Parenthesis» 19 0)) [MLSEXP_PRETTY_v p]) ∧
  (∀m. MLSEXP_PRETTY_v (String m) = Conv (SOME (TypeStamp «String» 19 1)) [STRING_v m]) ∧
  (∀p b p0.
     MLSEXP_PRETTY_v (Append p b p0) =
     Conv (SOME (TypeStamp «Append_1» 19 2)) [MLSEXP_PRETTY_v p; BOOL_v b; MLSEXP_PRETTY_v p0]) ∧
  ∀n p. MLSEXP_PRETTY_v (Size n p) = Conv (SOME (TypeStamp «Size» 19 3)) [NUM_v n; MLSEXP_PRETTY_v p] -/
def MLSEXP_PRETTY_v : pretty → v
  | .Parenthesis p => Conv (some (TypeStamp (mlit "Parenthesis") 19 0)) [MLSEXP_PRETTY_v p]
  | .String m => Conv (some (TypeStamp (mlit "String") 19 1)) [STRING_v m]
  | .Append p b p0 => Conv (some (TypeStamp (mlit "Append_1") 19 2)) [MLSEXP_PRETTY_v p, BOOL_v b, MLSEXP_PRETTY_v p0]
  | .Size n p => Conv (some (TypeStamp (mlit "Size") 19 3)) [NUM_v n, MLSEXP_PRETTY_v p]
/- HOL4: (∀x_1_x1_1_ v.
     MLSEXP_PRETTY_TYPE (Parenthesis x_1_x1_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Parenthesis» 19 0)) [v4_1] ∧ MLSEXP_PRETTY_TYPE x_1_x1_1_ v4_1) ∧
  (∀x_2_x2_1_ v.
     MLSEXP_PRETTY_TYPE (String x_2_x2_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «String» 19 1)) [v3_1] ∧ STRING_TYPE x_2_x2_1_ v3_1) ∧
  (∀x_5_x3_1_ x_4_x3_2_ x_3_x3_3_ v.
     MLSEXP_PRETTY_TYPE (Append x_5_x3_1_ x_4_x3_2_ x_3_x3_3_) v ⇔
     ∃v2_1 v2_2 v2_3.
       v = Conv (SOME (TypeStamp «Append_1» 19 2)) [v2_1; v2_2; v2_3] ∧ MLSEXP_PRETTY_TYPE x_5_x3_1_ v2_1 ∧
       BOOL x_4_x3_2_ v2_2 ∧ MLSEXP_PRETTY_TYPE x_3_x3_3_ v2_3) ∧
  ∀x_7_x4_1_ x_6_x4_2_ v.
    MLSEXP_PRETTY_TYPE (Size x_7_x4_1_ x_6_x4_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Size» 19 3)) [v1_1; v1_2] ∧ NUM x_7_x4_1_ v1_1 ∧ MLSEXP_PRETTY_TYPE x_6_x4_2_ v1_2 -/
def MLSEXP_PRETTY_TYPE : pretty → v → Prop
  | .Parenthesis x_1_x1_1_, v => ∃ v4_1, (v = (Conv (some (TypeStamp (mlit "Parenthesis") 19 0)) [v4_1])) ∧ (MLSEXP_PRETTY_TYPE x_1_x1_1_ v4_1)
  | .String x_2_x2_1_, v => ∃ v3_1, (v = (Conv (some (TypeStamp (mlit "String") 19 1)) [v3_1])) ∧ (STRING_TYPE x_2_x2_1_ v3_1)
  | .Append x_5_x3_1_ x_4_x3_2_ x_3_x3_3_, v => ∃ v2_1 v2_2 v2_3, (v = (Conv (some (TypeStamp (mlit "Append_1") 19 2)) [v2_1, v2_2, v2_3])) ∧ ((MLSEXP_PRETTY_TYPE x_5_x3_1_ v2_1) ∧ ((BOOL x_4_x3_2_ v2_2) ∧ (MLSEXP_PRETTY_TYPE x_3_x3_3_ v2_3)))
  | .Size x_7_x4_1_ x_6_x4_2_, v => ∃ v1_1 v1_2, (v = (Conv (some (TypeStamp (mlit "Size") 19 3)) [v1_1, v1_2])) ∧ ((NUM x_7_x4_1_ v1_1) ∧ (MLSEXP_PRETTY_TYPE x_6_x4_2_ v1_2))

/- HOL4: lex_aux_ind ⇔
  ∀P. (∀v11 v12 v13.
         (∀x10_v10_ x9_v9_.
            v12 = STRING x10_v10_ x9_v9_ ⇒
            (isSpace x10_v10_ ⇒ P v11 x9_v9_ v13) ∧
            (¬isSpace x10_v10_ ⇒
             (x10_v10_ = #"(" ⇒ P (v11 + 1) x9_v9_ (OPEN::v13)) ∧
             (x10_v10_ ≠ #"(" ⇒
              (x10_v10_ = #")" ⇒
               ∀x1_n_. v11 = SUC x1_n_ ⇒ SUC x1_n_ ≠ 1 ⇒ P (SUC x1_n_ − 1) x9_v9_ (CLOSE::v13) ∧ 1 ≤ SUC x1_n_) ∧
              (x10_v10_ ≠ #")" ⇒
               (x10_v10_ = #"\"" ⇒
                ∀x5_v6_.
                  read_string x9_v9_ = INR x5_v6_ ⇒
                  ∀x4_v5_ x3_v4_.
                    x5_v6_ = (x4_v5_,x3_v4_) ⇒ ∀x2_n_. v11 = SUC x2_n_ ⇒ P (SUC x2_n_) x3_v4_ (SYMBOL x4_v5_::v13)) ∧
               (x10_v10_ ≠ #"\"" ⇒
                ∀x8_v8_ x7_v7_.
                  read_symbol x9_v9_ (STRING x10_v10_ "") = (x8_v8_,x7_v7_) ⇒
                  ∀x6_n_. v11 = SUC x6_n_ ⇒ P (SUC x6_n_) x7_v7_ (SYMBOL x8_v8_::v13)))))) ⇒
         P v11 v12 v13) ⇒
      ∀v11 v12 v13. P v11 v12 v13 -/
def lex_aux_ind : Prop :=
  ∀ P : Nat → List char → List token → Prop,
    (∀ v11 v12 v13,
      (∀ x10 x9, v12 = x10 :: x9 →
        (isSpace x10 → P v11 x9 v13) ∧
        (¬ isSpace x10 →
          (x10 = chr '(' → P (v11 + 1) x9 (OPEN :: v13)) ∧
          (x10 ≠ chr '(' →
            (x10 = chr ')' →
              ∀ x1, v11 = x1 + 1 → x1 + 1 ≠ 1 → P (x1 + 1 - 1) x9 (CLOSE :: v13) ∧ 1 ≤ x1 + 1) ∧
            (x10 ≠ chr ')' →
              (x10 = chr '"' →
                ∀ x5, read_string x9 = Sum.inr x5 →
                  ∀ x4 x3, x5 = (x4, x3) → ∀ x2, v11 = x2 + 1 → P (x2 + 1) x3 (SYMBOL x4 :: v13)) ∧
              (x10 ≠ chr '"' →
                ∀ x8 x7, read_symbol x9 [x10] = (x8, x7) →
                  ∀ x6, v11 = x6 + 1 → P (x6 + 1) x7 (SYMBOL x8 :: v13)))))) →
      P v11 v12 v13) →
    ∀ v11 v12 v13, P v11 v12 v13

/- HOL4: ∀a0 a1 a2.
    str_every_side a0 a1 a2 ⇔
    ∀x1_n_.
      a1 = SUC x1_n_ ⇒
      ((SUC x1_n_ < 1 + strlen a2 ∧ 0 < strlen a2) ∧ 1 ≤ SUC x1_n_) ∧
      (a0 (strsub a2 (SUC x1_n_ − 1)) ⇒ (T ∧ str_every_side a0 (SUC x1_n_ − 1) a2) ∧ 1 ≤ SUC x1_n_) -/
def str_every_side (a0 : char → Prop) : Nat → mlstring → Prop
  | 0, _ => True
  | n + 1, a2 =>
    ((n + 1 < 1 + strlen a2 ∧ 0 < strlen a2) ∧ 1 ≤ n + 1) ∧
    (a0 (strsub a2 n) → (True ∧ str_every_side a0 n a2) ∧ 1 ≤ n + 1)

/- HOL4: ∀v1. make_str_safe_side v1 ⇔ v1 ≠ «» ⇒ str_every_side is_safe_char (strlen v1) v1 -/
def make_str_safe_side (v1 : mlstring) : Prop := v1 ≠ mlit "" → str_every_side is_safe_char (strlen v1) v1

/- HOL4: SexpProg_env = write_cons «Expr» (1,TypeStamp «Expr» 16 1) (write_cons «Atom» (1,TypeStamp «Atom» 16 0) empty_env) -/
def SexpProg_env : sem_env v :=
  write_cons (mlit "Expr") (1, TypeStamp (mlit "Expr") 16 1) (write_cons (mlit "Atom") (1, TypeStamp (mlit "Atom") 16 0) empty_env)
/- HOL4: SexpProg_env_0 =
  write_cons «Grabline» (1,TypeStamp «Grabline» 17 2)
    (write_cons «Trees» (1,TypeStamp «Trees» 17 1) (write_cons «Str» (1,TypeStamp «Str» 17 0) SexpProg_env)) -/
def SexpProg_env_0 : sem_env v :=
  write_cons (mlit "Grabline") (1, TypeStamp (mlit "Grabline") 17 2) (write_cons (mlit "Trees") (1, TypeStamp (mlit "Trees") 17 1) (write_cons (mlit "Str") (1, TypeStamp (mlit "Str") 17 0) SexpProg_env))
/- HOL4: Sexp_pp_sexp_v =
  Recclosure (merge_env SexpProg_env_0 (merge_env TextIOProg_env_76 init_env))
    [(«pp_sexp»,«se»,
      Mat (Var (Short «se»))
        [(Pcon (SOME (Short «Atom»)) [Pvar «s»],
          Let (SOME « v1») (Con (SOME (Short «[]»)) [])
            (Let (SOME « v0») (App Opapp [Var (Long «PrettyPrinter» (Short «token»)); Var (Short «s»)])
               (Let (SOME « v2») (Con (SOME (Short «::»)) [Var (Short « v0»); Var (Short « v1»)])
                  (App Opapp
                     [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Atom»)];
                      Var (Short « v2»)]))));
         (Pcon (SOME (Short «Expr»)) [Pvar «ses»],
          Let (SOME « v4») (Con (SOME (Short «[]»)) [])
            (Let (SOME « v3»)
               (App Opapp
                  [App Opapp [Var (Long «PrettyPrinter» (Short «pp_list»)); Var (Short «pp_sexp»)]; Var (Short «ses»)])
               (Let (SOME « v5») (Con (SOME (Short «::»)) [Var (Short « v3»); Var (Short « v4»)])
                  (App Opapp
                     [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Expr»)];
                      Var (Short « v5»)]))))])] «pp_sexp» -/
def Sexp_pp_sexp_v : v :=
  Recclosure (merge_env SexpProg_env_0 (merge_env TextIOProg_env_76 init_env)) [((mlit "pp_sexp"), (mlit "se"), ast.Mat (ast.Var (Short (mlit "se"))) [(ast.Pcon (some (Short (mlit "Atom"))) [ast.Pvar (mlit "s")], ast.Let (some (mlit " v1")) (ast.Con (some (Short (mlit "[]"))) []) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "token"))), ast.Var (Short (mlit "s"))]) (ast.Let (some (mlit " v2")) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit " v0")), ast.Var (Short (mlit " v1"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Atom"))], ast.Var (Short (mlit " v2"))])))), (ast.Pcon (some (Short (mlit "Expr"))) [ast.Pvar (mlit "ses")], ast.Let (some (mlit " v4")) (ast.Con (some (Short (mlit "[]"))) []) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "pp_list"))), ast.Var (Short (mlit "pp_sexp"))], ast.Var (Short (mlit "ses"))]) (ast.Let (some (mlit " v5")) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit " v3")), ast.Var (Short (mlit " v4"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Expr"))], ast.Var (Short (mlit " v5"))]))))])] (mlit "pp_sexp")
/- HOL4: SexpProg_env_1 = write «pp_sexp» Sexp_pp_sexp_v SexpProg_env_0 -/
def SexpProg_env_1 : sem_env v :=
  write (mlit "pp_sexp") Sexp_pp_sexp_v SexpProg_env_0
/- HOL4: Sexp_pp_str_tree_v =
  Recclosure (merge_env SexpProg_env_1 (merge_env TextIOProg_env_76 init_env))
    [(«pp_str_tree»,«se»,
      Mat (Var (Short «se»))
        [(Pcon (SOME (Short «Str»)) [Pvar «s»],
          Let (SOME « v1») (Con (SOME (Short «[]»)) [])
            (Let (SOME « v0») (App Opapp [Var (Long «PrettyPrinter» (Short «token»)); Var (Short «s»)])
               (Let (SOME « v2») (Con (SOME (Short «::»)) [Var (Short « v0»); Var (Short « v1»)])
                  (App Opapp
                     [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Str»)]; Var (Short « v2»)]))));
         (Pcon (SOME (Short «Grabline»)) [Pvar «s»],
          Let (SOME « v4») (Con (SOME (Short «[]»)) [])
            (Let (SOME « v3») (App Opapp [Var (Short «pp_str_tree»); Var (Short «s»)])
               (Let (SOME « v5») (Con (SOME (Short «::»)) [Var (Short « v3»); Var (Short « v4»)])
                  (App Opapp
                     [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Grabline»)];
                      Var (Short « v5»)]))));
         (Pcon (SOME (Short «Trees»)) [Pvar «ses»],
          Let (SOME « v7») (Con (SOME (Short «[]»)) [])
            (Let (SOME « v6»)
               (App Opapp
                  [App Opapp [Var (Long «PrettyPrinter» (Short «pp_list»)); Var (Short «pp_str_tree»)];
                   Var (Short «ses»)])
               (Let (SOME « v8») (Con (SOME (Short «::»)) [Var (Short « v6»); Var (Short « v7»)])
                  (App Opapp
                     [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Trees»)];
                      Var (Short « v8»)]))))])] «pp_str_tree» -/
def Sexp_pp_str_tree_v : v :=
  Recclosure (merge_env SexpProg_env_1 (merge_env TextIOProg_env_76 init_env)) [((mlit "pp_str_tree"), (mlit "se"), ast.Mat (ast.Var (Short (mlit "se"))) [(ast.Pcon (some (Short (mlit "Str"))) [ast.Pvar (mlit "s")], ast.Let (some (mlit " v1")) (ast.Con (some (Short (mlit "[]"))) []) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "token"))), ast.Var (Short (mlit "s"))]) (ast.Let (some (mlit " v2")) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit " v0")), ast.Var (Short (mlit " v1"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Str"))], ast.Var (Short (mlit " v2"))])))), (ast.Pcon (some (Short (mlit "Grabline"))) [ast.Pvar (mlit "s")], ast.Let (some (mlit " v4")) (ast.Con (some (Short (mlit "[]"))) []) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.Var (Short (mlit "pp_str_tree")), ast.Var (Short (mlit "s"))]) (ast.Let (some (mlit " v5")) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit " v3")), ast.Var (Short (mlit " v4"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Grabline"))], ast.Var (Short (mlit " v5"))])))), (ast.Pcon (some (Short (mlit "Trees"))) [ast.Pvar (mlit "ses")], ast.Let (some (mlit " v7")) (ast.Con (some (Short (mlit "[]"))) []) (ast.Let (some (mlit " v6")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "pp_list"))), ast.Var (Short (mlit "pp_str_tree"))], ast.Var (Short (mlit "ses"))]) (ast.Let (some (mlit " v8")) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit " v6")), ast.Var (Short (mlit " v7"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Trees"))], ast.Var (Short (mlit " v8"))]))))])] (mlit "pp_str_tree")
/- HOL4: SexpProg_env_2 = write «pp_str_tree» Sexp_pp_str_tree_v SexpProg_env_1 -/
def SexpProg_env_2 : sem_env v :=
  write (mlit "pp_str_tree") Sexp_pp_str_tree_v SexpProg_env_1
/- HOL4: SexpProg_env_3 =
  write_cons «Symbol» (1,TypeStamp «Symbol» 18 2)
    (write_cons «Close» (0,TypeStamp «Close» 18 1) (write_cons «Open» (0,TypeStamp «Open» 18 0) empty_env)) -/
def SexpProg_env_3 : sem_env v :=
  write_cons (mlit "Symbol") (1, TypeStamp (mlit "Symbol") 18 2) (write_cons (mlit "Close") (0, TypeStamp (mlit "Close") 18 1) (write_cons (mlit "Open") (0, TypeStamp (mlit "Open") 18 0) empty_env))
/- HOL4: parse_aux_v =
  Recclosure (merge_env SexpProg_env_3 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env)))
    [(«parse_aux»,«v6»,
      Fun «v7»
        (Fun «v8»
           (Mat (Var (Short «v6»))
              [(Pcon (SOME (Short «[]»)) [],Var (Short «v7»));
               (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
                Mat (Var (Short «v5»))
                  [(Pcon (SOME (Short «Open»)) [],
                    Mat (Var (Short «v8»))
                      [(Pcon (SOME (Short «[]»)) [],
                        App Opapp
                          [App Opapp [App Opapp [Var (Short «parse_aux»); Var (Short «v4»)]; Var (Short «v7»)];
                           Var (Short «v8»)]);
                       (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                        App Opapp
                          [App Opapp
                             [App Opapp [Var (Short «parse_aux»); Var (Short «v4»)];
                              Con (SOME (Short «::»)) [Con (SOME (Short «Expr»)) [Var (Short «v7»)]; Var (Short «v2»)]];
                           Var (Short «v1»)])]);
                   (Pcon (SOME (Short «Close»)) [],
                    App Opapp
                      [App Opapp [App Opapp [Var (Short «parse_aux»); Var (Short «v4»)]; Con (SOME (Short «[]»)) []];
                       Con (SOME (Short «::»)) [Var (Short «v7»); Var (Short «v8»)]]);
                   (Pcon (SOME (Short «Symbol»)) [Pvar «v3»],
                    App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «parse_aux»); Var (Short «v4»)];
                          Con (SOME (Short «::»)) [Con (SOME (Short «Atom»)) [Var (Short «v3»)]; Var (Short «v7»)]];
                       Var (Short «v8»)])])])))] «parse_aux» -/
def parse_aux_v : v :=
  Recclosure (merge_env SexpProg_env_3 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env))) [((mlit "parse_aux"), (mlit "v6"), ast.Fun (mlit "v7") (ast.Fun (mlit "v8") (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Var (Short (mlit "v7"))), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")], ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "Open"))) [], ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "parse_aux")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v8"))]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "parse_aux")), ast.Var (Short (mlit "v4"))], ast.Con (some (Short (mlit "::"))) [ast.Con (some (Short (mlit "Expr"))) [ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v2"))]], ast.Var (Short (mlit "v1"))])]), (ast.Pcon (some (Short (mlit "Close"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "parse_aux")), ast.Var (Short (mlit "v4"))], ast.Con (some (Short (mlit "[]"))) []], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v8"))]]), (ast.Pcon (some (Short (mlit "Symbol"))) [ast.Pvar (mlit "v3")], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "parse_aux")), ast.Var (Short (mlit "v4"))], ast.Con (some (Short (mlit "::"))) [ast.Con (some (Short (mlit "Atom"))) [ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v7"))]], ast.Var (Short (mlit "v8"))])])])))] (mlit "parse_aux")
/- HOL4: SexpProg_env_4 = write «parse_aux» parse_aux_v SexpProg_env_3 -/
def SexpProg_env_4 : sem_env v :=
  write (mlit "parse_aux") parse_aux_v SexpProg_env_3
/- HOL4: read_string_aux_v =
  Recclosure (merge_env SexpProg_env_4 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env)))
    [(«read_string_aux»,«v5»,
      Fun «v6»
        (Mat (Var (Short «v5»))
           [(Pcon (SOME (Short «[]»)) [],
             Con (SOME (Short «Inl»))
               [Con NONE [Lit (StrLit «read_string_aux: unterminated string literal»); Con (SOME (Short «[]»)) []]]);
            (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
             If (App (Test Equal CharT) [Var (Short «v4»); Lit (Char #"\"")])
               (Con (SOME (Short «Inr»))
                  [Con NONE
                     [App Implode [App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v6»)]]; Var (Short «v3»)]])
               (If (App (Test Equal CharT) [Var (Short «v4»); Lit (Char #"\\")])
                  (Mat (Var (Short «v3»))
                     [(Pcon (SOME (Short «[]»)) [],
                       App Opapp [App Opapp [Var (Short «read_string_aux»); Var (Short «v3»)]; Var (Short «v6»)]);
                      (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                       If (App (Test Equal CharT) [Var (Short «v2»); Lit (Char #"\\")])
                         (App Opapp
                            [App Opapp [Var (Short «read_string_aux»); Var (Short «v1»)];
                             Con (SOME (Short «::»)) [Lit (Char #"\\"); Var (Short «v6»)]])
                         (If (App (Test Equal CharT) [Var (Short «v2»); Lit (Char #"\"")])
                            (App Opapp
                               [App Opapp [Var (Short «read_string_aux»); Var (Short «v1»)];
                                Con (SOME (Short «::»)) [Lit (Char #"\""); Var (Short «v6»)]])
                            (If (App (Test Equal CharT) [Var (Short «v2»); Lit (Char #"0")])
                               (App Opapp
                                  [App Opapp [Var (Short «read_string_aux»); Var (Short «v1»)];
                                   Con (SOME (Short «::»)) [Lit (Char #"\^@"); Var (Short «v6»)]])
                               (If (App (Test Equal CharT) [Var (Short «v2»); Lit (Char #"n")])
                                  (App Opapp
                                     [App Opapp [Var (Short «read_string_aux»); Var (Short «v1»)];
                                      Con (SOME (Short «::»)) [Lit (Char #"\n"); Var (Short «v6»)]])
                                  (If (App (Test Equal CharT) [Var (Short «v2»); Lit (Char #"r")])
                                     (App Opapp
                                        [App Opapp [Var (Short «read_string_aux»); Var (Short «v1»)];
                                         Con (SOME (Short «::»)) [Lit (Char #"\r"); Var (Short «v6»)]])
                                     (If (App (Test Equal CharT) [Var (Short «v2»); Lit (Char #"t")])
                                        (App Opapp
                                           [App Opapp [Var (Short «read_string_aux»); Var (Short «v1»)];
                                            Con (SOME (Short «::»)) [Lit (Char #"\t"); Var (Short «v6»)]])
                                        (Con (SOME (Short «Inl»))
                                           [Con NONE
                                              [Lit (StrLit «read_string_aux: unrecognised escape»); Var (Short «v1»)]])))))))])
                  (App Opapp
                     [App Opapp [Var (Short «read_string_aux»); Var (Short «v3»)];
                      Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v6»)]])))]))] «read_string_aux» -/
def read_string_aux_v : v :=
  Recclosure (merge_env SexpProg_env_4 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env))) [((mlit "read_string_aux"), (mlit "v5"), ast.Fun (mlit "v6") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "Inl"))) [ast.Con none [ast.Lit (ast.StrLit (mlit "read_string_aux: unterminated string literal")), ast.Con (some (Short (mlit "[]"))) []]]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.If (ast.App (ast.Test ast.Equal ast.CharT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.Char (chr '"'))]) (ast.Con (some (Short (mlit "Inr"))) [ast.Con none [ast.App ast.Implode [ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "rev"))), ast.Var (Short (mlit "v6"))]], ast.Var (Short (mlit "v3"))]]) (ast.If (ast.App (ast.Test ast.Equal ast.CharT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.Char (CHR 92))]) (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "read_string_aux")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v6"))]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App (ast.Test ast.Equal ast.CharT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.Char (CHR 92))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "read_string_aux")), ast.Var (Short (mlit "v1"))], ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (CHR 92)), ast.Var (Short (mlit "v6"))]]) (ast.If (ast.App (ast.Test ast.Equal ast.CharT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.Char (chr '"'))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "read_string_aux")), ast.Var (Short (mlit "v1"))], ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (chr '"')), ast.Var (Short (mlit "v6"))]]) (ast.If (ast.App (ast.Test ast.Equal ast.CharT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.Char (chr '0'))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "read_string_aux")), ast.Var (Short (mlit "v1"))], ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (CHR 0)), ast.Var (Short (mlit "v6"))]]) (ast.If (ast.App (ast.Test ast.Equal ast.CharT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.Char (chr 'n'))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "read_string_aux")), ast.Var (Short (mlit "v1"))], ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (CHR 10)), ast.Var (Short (mlit "v6"))]]) (ast.If (ast.App (ast.Test ast.Equal ast.CharT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.Char (chr 'r'))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "read_string_aux")), ast.Var (Short (mlit "v1"))], ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (CHR 13)), ast.Var (Short (mlit "v6"))]]) (ast.If (ast.App (ast.Test ast.Equal ast.CharT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.Char (chr 't'))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "read_string_aux")), ast.Var (Short (mlit "v1"))], ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (CHR 9)), ast.Var (Short (mlit "v6"))]]) (ast.Con (some (Short (mlit "Inl"))) [ast.Con none [ast.Lit (ast.StrLit (mlit "read_string_aux: unrecognised escape")), ast.Var (Short (mlit "v1"))]])))))))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "read_string_aux")), ast.Var (Short (mlit "v3"))], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v6"))]])))]))] (mlit "read_string_aux")
/- HOL4: SexpProg_env_5 = write «read_string_aux» read_string_aux_v SexpProg_env_4 -/
def SexpProg_env_5 : sem_env v :=
  write (mlit "read_string_aux") read_string_aux_v SexpProg_env_4
/- HOL4: read_string_v =
  Closure (merge_env SexpProg_env_5 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env))) «v1»
    (App Opapp [App Opapp [Var (Short «read_string_aux»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]) -/
def read_string_v : v :=
  Closure (merge_env SexpProg_env_5 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env))) (mlit "v1") (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "read_string_aux")), ast.Var (Short (mlit "v1"))], ast.Con (some (Short (mlit "[]"))) []])
/- HOL4: SexpProg_env_6 = write «read_string» read_string_v SexpProg_env_5 -/
def SexpProg_env_6 : sem_env v :=
  write (mlit "read_string") read_string_v SexpProg_env_5
/- HOL4: read_symbol_v =
  Recclosure (merge_env SexpProg_env_6 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env)))
    [(«read_symbol»,«v4»,
      Fun «v3»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],
             Con NONE
               [App Implode [App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v3»)]]; Con (SOME (Short «[]»)) []]);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             If
               (Log Orelse (App (Test Equal CharT) [Var (Short «v2»); Lit (Char #")")])
                  (Log Orelse (App (Test Equal IntT) [App (FromTo CharT IntT) [Var (Short «v2»)]; Lit (IntLit 32)])
                     (Log Andalso
                        (App (Test (Compare Leq) IntT) [Lit (IntLit 9); App (FromTo CharT IntT) [Var (Short «v2»)]])
                        (App (Test (Compare Leq) IntT) [App (FromTo CharT IntT) [Var (Short «v2»)]; Lit (IntLit 13)]))))
               (Con NONE
                  [App Implode [App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v3»)]];
                   Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]])
               (App Opapp
                  [App Opapp [Var (Short «read_symbol»); Var (Short «v1»)];
                   Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v3»)]]))]))] «read_symbol» -/
def read_symbol_v : v :=
  Recclosure (merge_env SexpProg_env_6 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env))) [((mlit "read_symbol"), (mlit "v4"), ast.Fun (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con none [ast.App ast.Implode [ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "rev"))), ast.Var (Short (mlit "v3"))]], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.Log ast.Orelse (ast.App (ast.Test ast.Equal ast.CharT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.Char (chr ')'))]) (ast.Log ast.Orelse (ast.App (ast.Test ast.Equal ast.IntT) [ast.App (ast.FromTo ast.CharT ast.IntT) [ast.Var (Short (mlit "v2"))], ast.Lit (ast.IntLit 32)]) (ast.Log ast.Andalso (ast.App (ast.Test (ast.Compare ast.Leq) ast.IntT) [ast.Lit (ast.IntLit 9), ast.App (ast.FromTo ast.CharT ast.IntT) [ast.Var (Short (mlit "v2"))]]) (ast.App (ast.Test (ast.Compare ast.Leq) ast.IntT) [ast.App (ast.FromTo ast.CharT ast.IntT) [ast.Var (Short (mlit "v2"))], ast.Lit (ast.IntLit 13)])))) (ast.Con none [ast.App ast.Implode [ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "rev"))), ast.Var (Short (mlit "v3"))]], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "read_symbol")), ast.Var (Short (mlit "v1"))], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))]]))]))] (mlit "read_symbol")
/- HOL4: SexpProg_env_7 = write «read_symbol» read_symbol_v SexpProg_env_6 -/
def SexpProg_env_7 : sem_env v :=
  write (mlit "read_symbol") read_symbol_v SexpProg_env_6
/- HOL4: lex_aux_v =
  Recclosure (merge_env SexpProg_env_7 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env)))
    [(«lex_aux»,«v11»,
      Fun «v12»
        (Fun «v13»
           (Mat (Var (Short «v12»))
              [(Pcon (SOME (Short «[]»)) [],
                If (App (Test Equal IntT) [Var (Short «v11»); Lit (IntLit 0)])
                  (Con (SOME (Short «Inr»)) [Con NONE [Var (Short «v13»); Con (SOME (Short «[]»)) []]])
                  (Con (SOME (Short «Inl»))
                     [Con NONE [Lit (StrLit «lex_aux: missing closing parenthesis»); Con (SOME (Short «[]»)) []]]));
               (Pcon (SOME (Short «::»)) [Pvar «v10»; Pvar «v9»],
                If (App Opapp [Var (Long «Char» (Short «isSpace»)); Var (Short «v10»)])
                  (App Opapp
                     [App Opapp [App Opapp [Var (Short «lex_aux»); Var (Short «v11»)]; Var (Short «v9»)];
                      Var (Short «v13»)])
                  (If (App (Test Equal CharT) [Var (Short «v10»); Lit (Char #"(")])
                     (App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «lex_aux»); App (Arith Add IntT) [Var (Short «v11»); Lit (IntLit 1)]];
                            Var (Short «v9»)];
                         Con (SOME (Short «::»)) [Con (SOME (Short «Open»)) []; Var (Short «v13»)]])
                     (If (App (Test Equal CharT) [Var (Short «v10»); Lit (Char #")")])
                        (If (App (Test Equal IntT) [Var (Short «v11»); Lit (IntLit 0)])
                           (Con (SOME (Short «Inl»))
                              [Con NONE [Lit (StrLit «lex_aux: too many closing parenthesis»); Var (Short «v9»)]])
                           (If (App (Test Equal IntT) [Var (Short «v11»); Lit (IntLit 1)])
                              (Con (SOME (Short «Inr»))
                                 [Con NONE
                                    [Con (SOME (Short «::»)) [Con (SOME (Short «Close»)) []; Var (Short «v13»)];
                                     Var (Short «v9»)]])
                              (App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [Var (Short «lex_aux»); App (Arith Sub IntT) [Var (Short «v11»); Lit (IntLit 1)]];
                                     Var (Short «v9»)];
                                  Con (SOME (Short «::»)) [Con (SOME (Short «Close»)) []; Var (Short «v13»)]])))
                        (If (App (Test Equal CharT) [Var (Short «v10»); Lit (Char #"\"")])
                           (Mat (App Opapp [Var (Short «read_string»); Var (Short «v9»)])
                              [(Pcon (SOME (Short «Inl»)) [Pvar «v3»],
                                Mat (Var (Short «v3»))
                                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                    Con (SOME (Short «Inl»)) [Con NONE [Var (Short «v2»); Var (Short «v1»)]])]);
                               (Pcon (SOME (Short «Inr»)) [Pvar «v6»],
                                Mat (Var (Short «v6»))
                                  [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                                    If (App (Test Equal IntT) [Var (Short «v11»); Lit (IntLit 0)])
                                      (Con (SOME (Short «Inr»))
                                         [Con NONE
                                            [Con (SOME (Short «::»))
                                               [Con (SOME (Short «Symbol»)) [Var (Short «v5»)];
                                                Con (SOME (Short «[]»)) []]; Var (Short «v4»)]])
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «lex_aux»); Var (Short «v11»)]; Var (Short «v4»)];
                                          Con (SOME (Short «::»))
                                            [Con (SOME (Short «Symbol»)) [Var (Short «v5»)]; Var (Short «v13»)]]))])])
                           (Mat
                              (App Opapp
                                 [App Opapp [Var (Short «read_symbol»); Var (Short «v9»)];
                                  Con (SOME (Short «::»)) [Var (Short «v10»); Con (SOME (Short «[]»)) []]])
                              [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                                If (App (Test Equal IntT) [Var (Short «v11»); Lit (IntLit 0)])
                                  (Con (SOME (Short «Inr»))
                                     [Con NONE
                                        [Con (SOME (Short «::»))
                                           [Con (SOME (Short «Symbol»)) [Var (Short «v8»)]; Con (SOME (Short «[]»)) []];
                                         Var (Short «v7»)]])
                                  (App Opapp
                                     [App Opapp [App Opapp [Var (Short «lex_aux»); Var (Short «v11»)]; Var (Short «v7»)];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Short «Symbol»)) [Var (Short «v8»)]; Var (Short «v13»)]]))])))))])))]
    «lex_aux» -/
def lex_aux_v : v :=
  Recclosure (merge_env SexpProg_env_7 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env))) [((mlit "lex_aux"), (mlit "v11"), ast.Fun (mlit "v12") (ast.Fun (mlit "v13") (ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.If (ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v11")), ast.Lit (ast.IntLit 0)]) (ast.Con (some (Short (mlit "Inr"))) [ast.Con none [ast.Var (Short (mlit "v13")), ast.Con (some (Short (mlit "[]"))) []]]) (ast.Con (some (Short (mlit "Inl"))) [ast.Con none [ast.Lit (ast.StrLit (mlit "lex_aux: missing closing parenthesis")), ast.Con (some (Short (mlit "[]"))) []]])), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9")], ast.If (ast.App ast.Opapp [ast.Var (Long (mlit "Char") (Short (mlit "isSpace"))), ast.Var (Short (mlit "v10"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "lex_aux")), ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v13"))]) (ast.If (ast.App (ast.Test ast.Equal ast.CharT) [ast.Var (Short (mlit "v10")), ast.Lit (ast.Char (chr '('))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "lex_aux")), ast.App (ast.Arith ast.Add ast.IntT) [ast.Var (Short (mlit "v11")), ast.Lit (ast.IntLit 1)]], ast.Var (Short (mlit "v9"))], ast.Con (some (Short (mlit "::"))) [ast.Con (some (Short (mlit "Open"))) [], ast.Var (Short (mlit "v13"))]]) (ast.If (ast.App (ast.Test ast.Equal ast.CharT) [ast.Var (Short (mlit "v10")), ast.Lit (ast.Char (chr ')'))]) (ast.If (ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v11")), ast.Lit (ast.IntLit 0)]) (ast.Con (some (Short (mlit "Inl"))) [ast.Con none [ast.Lit (ast.StrLit (mlit "lex_aux: too many closing parenthesis")), ast.Var (Short (mlit "v9"))]]) (ast.If (ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v11")), ast.Lit (ast.IntLit 1)]) (ast.Con (some (Short (mlit "Inr"))) [ast.Con none [ast.Con (some (Short (mlit "::"))) [ast.Con (some (Short (mlit "Close"))) [], ast.Var (Short (mlit "v13"))], ast.Var (Short (mlit "v9"))]]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "lex_aux")), ast.App (ast.Arith ast.Sub ast.IntT) [ast.Var (Short (mlit "v11")), ast.Lit (ast.IntLit 1)]], ast.Var (Short (mlit "v9"))], ast.Con (some (Short (mlit "::"))) [ast.Con (some (Short (mlit "Close"))) [], ast.Var (Short (mlit "v13"))]]))) (ast.If (ast.App (ast.Test ast.Equal ast.CharT) [ast.Var (Short (mlit "v10")), ast.Lit (ast.Char (chr '"'))]) (ast.Mat (ast.App ast.Opapp [ast.Var (Short (mlit "read_string")), ast.Var (Short (mlit "v9"))]) [(ast.Pcon (some (Short (mlit "Inl"))) [ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Inl"))) [ast.Con none [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]])]), (ast.Pcon (some (Short (mlit "Inr"))) [ast.Pvar (mlit "v6")], ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon none [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")], ast.If (ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v11")), ast.Lit (ast.IntLit 0)]) (ast.Con (some (Short (mlit "Inr"))) [ast.Con none [ast.Con (some (Short (mlit "::"))) [ast.Con (some (Short (mlit "Symbol"))) [ast.Var (Short (mlit "v5"))], ast.Con (some (Short (mlit "[]"))) []], ast.Var (Short (mlit "v4"))]]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "lex_aux")), ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v4"))], ast.Con (some (Short (mlit "::"))) [ast.Con (some (Short (mlit "Symbol"))) [ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v13"))]]))])]) (ast.Mat (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "read_symbol")), ast.Var (Short (mlit "v9"))], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v10")), ast.Con (some (Short (mlit "[]"))) []]]) [(ast.Pcon none [ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7")], ast.If (ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v11")), ast.Lit (ast.IntLit 0)]) (ast.Con (some (Short (mlit "Inr"))) [ast.Con none [ast.Con (some (Short (mlit "::"))) [ast.Con (some (Short (mlit "Symbol"))) [ast.Var (Short (mlit "v8"))], ast.Con (some (Short (mlit "[]"))) []], ast.Var (Short (mlit "v7"))]]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "lex_aux")), ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v7"))], ast.Con (some (Short (mlit "::"))) [ast.Con (some (Short (mlit "Symbol"))) [ast.Var (Short (mlit "v8"))], ast.Var (Short (mlit "v13"))]]))])))))])))] (mlit "lex_aux")
/- HOL4: SexpProg_env_8 = write «lex_aux» lex_aux_v SexpProg_env_7 -/
def SexpProg_env_8 : sem_env v :=
  write (mlit "lex_aux") lex_aux_v SexpProg_env_7
/- HOL4: lex_v =
  Closure (merge_env SexpProg_env_8 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env))) «v1»
    (App Opapp
       [App Opapp [App Opapp [Var (Short «lex_aux»); Lit (IntLit 0)]; Var (Short «v1»)]; Con (SOME (Short «[]»)) []]) -/
def lex_v : v :=
  Closure (merge_env SexpProg_env_8 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env))) (mlit "v1") (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "lex_aux")), ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit "v1"))], ast.Con (some (Short (mlit "[]"))) []])
/- HOL4: SexpProg_env_9 = write «lex» lex_v SexpProg_env_8 -/
def SexpProg_env_9 : sem_env v :=
  write (mlit "lex") lex_v SexpProg_env_8
/- HOL4: Sexp_read_string_aux_imp_v =
  Recclosure (merge_env SexpProg_env_9 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env)))
    [(«read_string_aux_imp»,«input»,
      Fun «acc»
        (Let (SOME « v0») (App Opapp [Var (Long «TextIO» (Short «input1»)); Var (Short «input»)])
           (Mat (Var (Short « v0»))
              [(Pcon (SOME (Short «None»)) [],
                Let (SOME « v1»)
                  (Con (SOME (Short «Fail»)) [Lit (StrLit «read_string_aux: unterminated string literal»)])
                  (Raise (Var (Short « v1»))));
               (Pcon (SOME (Short «Some»)) [Pvar «c»],
                Let (SOME « v2») (App Opapp [App Opapp [Var (Short «=»); Var (Short «c»)]; Lit (Char #"\"")])
                  (If (Var (Short « v2»))
                     (Let (SOME « v3») (App Opapp [Var (Long «List» (Short «rev»)); Var (Short «acc»)])
                        (App Opapp [Var (Long «String» (Short «implode»)); Var (Short « v3»)]))
                     (Let (SOME « v4») (App Opapp [App Opapp [Var (Short «=»); Var (Short «c»)]; Lit (Char #"\\")])
                        (If (Var (Short « v4»))
                           (Let (SOME « v5») (App Opapp [Var (Long «TextIO» (Short «input1»)); Var (Short «input»)])
                              (Mat (Var (Short « v5»))
                                 [(Pcon (SOME (Short «None»)) [],
                                   App Opapp
                                     [App Opapp [Var (Short «read_string_aux_imp»); Var (Short «input»)];
                                      Var (Short «acc»)]);
                                  (Pcon (SOME (Short «Some»)) [Pvar «e»],
                                   Let (SOME « v6»)
                                     (App Opapp [App Opapp [Var (Short «=»); Var (Short «e»)]; Lit (Char #"\\")])
                                     (If (Var (Short « v6»))
                                        (Let (SOME « v7»)
                                           (Con (SOME (Short «::»)) [Lit (Char #"\\"); Var (Short «acc»)])
                                           (App Opapp
                                              [App Opapp [Var (Short «read_string_aux_imp»); Var (Short «input»)];
                                               Var (Short « v7»)]))
                                        (Let (SOME « v8»)
                                           (App Opapp [App Opapp [Var (Short «=»); Var (Short «e»)]; Lit (Char #"\"")])
                                           (If (Var (Short « v8»))
                                              (Let (SOME « v9»)
                                                 (Con (SOME (Short «::»)) [Lit (Char #"\""); Var (Short «acc»)])
                                                 (App Opapp
                                                    [App Opapp [Var (Short «read_string_aux_imp»); Var (Short «input»)];
                                                     Var (Short « v9»)]))
                                              (Let (SOME « v10»)
                                                 (App Opapp
                                                    [App Opapp [Var (Short «=»); Var (Short «e»)]; Lit (Char #"0")])
                                                 (If (Var (Short « v10»))
                                                    (Let (SOME « v11»)
                                                       (Con (SOME (Short «::»)) [Lit (Char #"\^@"); Var (Short «acc»)])
                                                       (App Opapp
                                                          [App Opapp
                                                             [Var (Short «read_string_aux_imp»); Var (Short «input»)];
                                                           Var (Short « v11»)]))
                                                    (Let (SOME « v12»)
                                                       (App Opapp
                                                          [App Opapp [Var (Short «=»); Var (Short «e»)];
                                                           Lit (Char #"n")])
                                                       (If (Var (Short « v12»))
                                                          (Let (SOME « v13»)
                                                             (Con (SOME (Short «::»))
                                                                [Lit (Char #"\n"); Var (Short «acc»)])
                                                             (App Opapp
                                                                [App Opapp
                                                                   [Var (Short «read_string_aux_imp»);
                                                                    Var (Short «input»)]; Var (Short « v13»)]))
                                                          (Let (SOME « v14»)
                                                             (App Opapp
                                                                [App Opapp [Var (Short «=»); Var (Short «e»)];
                                                                 Lit (Char #"r")])
                                                             (If (Var (Short « v14»))
                                                                (Let (SOME « v15»)
                                                                   (Con (SOME (Short «::»))
                                                                      [Lit (Char #"\r"); Var (Short «acc»)])
                                                                   (App Opapp
                                                                      [App Opapp
                                                                         [Var (Short «read_string_aux_imp»);
                                                                          Var (Short «input»)]; Var (Short « v15»)]))
                                                                (Let (SOME « v16»)
                                                                   (App Opapp
                                                                      [App Opapp [Var (Short «=»); Var (Short «e»)];
                                                                       Lit (Char #"t")])
                                                                   (If (Var (Short « v16»))
                                                                      (Let (SOME « v17»)
                                                                         (Con (SOME (Short «::»))
                                                                            [Lit (Char #"\t"); Var (Short «acc»)])
                                                                         (App Opapp
                                                                            [App Opapp
                                                                               [Var (Short «read_string_aux_imp»);
                                                                                Var (Short «input»)];
                                                                             Var (Short « v17»)]))
                                                                      (Let (SOME « v18»)
                                                                         (Con (SOME (Short «Fail»))
                                                                            [Lit
                                                                               (StrLit
                                                                                  «read_string_aux: unrecognised escape»)])
                                                                         (Raise (Var (Short « v18»))))))))))))))))]))
                           (Let (SOME « v19») (Con (SOME (Short «::»)) [Var (Short «c»); Var (Short «acc»)])
                              (App Opapp
                                 [App Opapp [Var (Short «read_string_aux_imp»); Var (Short «input»)];
                                  Var (Short « v19»)]))))))])))] «read_string_aux_imp» -/
def Sexp_read_string_aux_imp_v : v :=
  Recclosure (merge_env SexpProg_env_9 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env))) [((mlit "read_string_aux_imp"), (mlit "input"), ast.Fun (mlit "acc") (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Long (mlit "TextIO") (Short (mlit "input1"))), ast.Var (Short (mlit "input"))]) (ast.Mat (ast.Var (Short (mlit " v0"))) [(ast.Pcon (some (Short (mlit "None"))) [], ast.Let (some (mlit " v1")) (ast.Con (some (Short (mlit "Fail"))) [ast.Lit (ast.StrLit (mlit "read_string_aux: unterminated string literal"))]) (ast.Raise (ast.Var (Short (mlit " v1"))))), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "c")], ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "c"))], ast.Lit (ast.Char (chr '"'))]) (ast.If (ast.Var (Short (mlit " v2"))) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "rev"))), ast.Var (Short (mlit "acc"))]) (ast.App ast.Opapp [ast.Var (Long (mlit "String") (Short (mlit "implode"))), ast.Var (Short (mlit " v3"))])) (ast.Let (some (mlit " v4")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "c"))], ast.Lit (ast.Char (CHR 92))]) (ast.If (ast.Var (Short (mlit " v4"))) (ast.Let (some (mlit " v5")) (ast.App ast.Opapp [ast.Var (Long (mlit "TextIO") (Short (mlit "input1"))), ast.Var (Short (mlit "input"))]) (ast.Mat (ast.Var (Short (mlit " v5"))) [(ast.Pcon (some (Short (mlit "None"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "read_string_aux_imp")), ast.Var (Short (mlit "input"))], ast.Var (Short (mlit "acc"))]), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "e")], ast.Let (some (mlit " v6")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "e"))], ast.Lit (ast.Char (CHR 92))]) (ast.If (ast.Var (Short (mlit " v6"))) (ast.Let (some (mlit " v7")) (ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (CHR 92)), ast.Var (Short (mlit "acc"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "read_string_aux_imp")), ast.Var (Short (mlit "input"))], ast.Var (Short (mlit " v7"))])) (ast.Let (some (mlit " v8")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "e"))], ast.Lit (ast.Char (chr '"'))]) (ast.If (ast.Var (Short (mlit " v8"))) (ast.Let (some (mlit " v9")) (ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (chr '"')), ast.Var (Short (mlit "acc"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "read_string_aux_imp")), ast.Var (Short (mlit "input"))], ast.Var (Short (mlit " v9"))])) (ast.Let (some (mlit " v10")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "e"))], ast.Lit (ast.Char (chr '0'))]) (ast.If (ast.Var (Short (mlit " v10"))) (ast.Let (some (mlit " v11")) (ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (CHR 0)), ast.Var (Short (mlit "acc"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "read_string_aux_imp")), ast.Var (Short (mlit "input"))], ast.Var (Short (mlit " v11"))])) (ast.Let (some (mlit " v12")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "e"))], ast.Lit (ast.Char (chr 'n'))]) (ast.If (ast.Var (Short (mlit " v12"))) (ast.Let (some (mlit " v13")) (ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (CHR 10)), ast.Var (Short (mlit "acc"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "read_string_aux_imp")), ast.Var (Short (mlit "input"))], ast.Var (Short (mlit " v13"))])) (ast.Let (some (mlit " v14")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "e"))], ast.Lit (ast.Char (chr 'r'))]) (ast.If (ast.Var (Short (mlit " v14"))) (ast.Let (some (mlit " v15")) (ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (CHR 13)), ast.Var (Short (mlit "acc"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "read_string_aux_imp")), ast.Var (Short (mlit "input"))], ast.Var (Short (mlit " v15"))])) (ast.Let (some (mlit " v16")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "e"))], ast.Lit (ast.Char (chr 't'))]) (ast.If (ast.Var (Short (mlit " v16"))) (ast.Let (some (mlit " v17")) (ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (CHR 9)), ast.Var (Short (mlit "acc"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "read_string_aux_imp")), ast.Var (Short (mlit "input"))], ast.Var (Short (mlit " v17"))])) (ast.Let (some (mlit " v18")) (ast.Con (some (Short (mlit "Fail"))) [ast.Lit (ast.StrLit (mlit "read_string_aux: unrecognised escape"))]) (ast.Raise (ast.Var (Short (mlit " v18")))))))))))))))))])) (ast.Let (some (mlit " v19")) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "c")), ast.Var (Short (mlit "acc"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "read_string_aux_imp")), ast.Var (Short (mlit "input"))], ast.Var (Short (mlit " v19"))]))))))])))] (mlit "read_string_aux_imp")
/- HOL4: SexpProg_env_10 = write «read_string_aux_imp» Sexp_read_string_aux_imp_v SexpProg_env_9 -/
def SexpProg_env_10 : sem_env v :=
  write (mlit "read_string_aux_imp") Sexp_read_string_aux_imp_v SexpProg_env_9
/- HOL4: Sexp_read_string_imp_v =
  Recclosure (merge_env SexpProg_env_10 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env)))
    [(«read_string_imp»,«input»,
      Let (SOME « v0») (Con (SOME (Short «[]»)) [])
        (App Opapp [App Opapp [Var (Short «read_string_aux_imp»); Var (Short «input»)]; Var (Short « v0»)]))]
    «read_string_imp» -/
def Sexp_read_string_imp_v : v :=
  Recclosure (merge_env SexpProg_env_10 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env))) [((mlit "read_string_imp"), (mlit "input"), ast.Let (some (mlit " v0")) (ast.Con (some (Short (mlit "[]"))) []) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "read_string_aux_imp")), ast.Var (Short (mlit "input"))], ast.Var (Short (mlit " v0"))]))] (mlit "read_string_imp")
/- HOL4: SexpProg_env_11 = write «read_string_imp» Sexp_read_string_imp_v SexpProg_env_10 -/
def SexpProg_env_11 : sem_env v :=
  write (mlit "read_string_imp") Sexp_read_string_imp_v SexpProg_env_10
/- HOL4: Sexp_read_symbol_imp_v =
  Recclosure (merge_env SexpProg_env_11 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env)))
    [(«read_symbol_imp»,«input»,
      Fun «acc»
        (Let (SOME « v0») (App Opapp [Var (Long «TextIO» (Short «peekChar»)); Var (Short «input»)])
           (Mat (Var (Short « v0»))
              [(Pcon (SOME (Short «None»)) [],
                Let (SOME « v1») (App Opapp [Var (Long «List» (Short «rev»)); Var (Short «acc»)])
                  (App Opapp [Var (Long «String» (Short «implode»)); Var (Short « v1»)]));
               (Pcon (SOME (Short «Some»)) [Pvar «c»],
                Let (SOME « v2») (App Opapp [App Opapp [Var (Short «=»); Var (Short «c»)]; Lit (Char #")")])
                  (Let (SOME « v4»)
                     (Log Orelse (Var (Short « v2»)) (App Opapp [Var (Long «Char» (Short «isSpace»)); Var (Short «c»)]))
                     (If (Var (Short « v4»))
                        (Let (SOME « v5») (App Opapp [Var (Long «List» (Short «rev»)); Var (Short «acc»)])
                           (App Opapp [Var (Long «String» (Short «implode»)); Var (Short « v5»)]))
                        (Let NONE (App Opapp [Var (Long «TextIO» (Short «input1»)); Var (Short «input»)])
                           (Let (SOME « v6») (Con (SOME (Short «::»)) [Var (Short «c»); Var (Short «acc»)])
                              (App Opapp
                                 [App Opapp [Var (Short «read_symbol_imp»); Var (Short «input»)]; Var (Short « v6»)]))))))])))]
    «read_symbol_imp» -/
def Sexp_read_symbol_imp_v : v :=
  Recclosure (merge_env SexpProg_env_11 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env))) [((mlit "read_symbol_imp"), (mlit "input"), ast.Fun (mlit "acc") (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Long (mlit "TextIO") (Short (mlit "peekChar"))), ast.Var (Short (mlit "input"))]) (ast.Mat (ast.Var (Short (mlit " v0"))) [(ast.Pcon (some (Short (mlit "None"))) [], ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "rev"))), ast.Var (Short (mlit "acc"))]) (ast.App ast.Opapp [ast.Var (Long (mlit "String") (Short (mlit "implode"))), ast.Var (Short (mlit " v1"))])), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "c")], ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "c"))], ast.Lit (ast.Char (chr ')'))]) (ast.Let (some (mlit " v4")) (ast.Log ast.Orelse (ast.Var (Short (mlit " v2"))) (ast.App ast.Opapp [ast.Var (Long (mlit "Char") (Short (mlit "isSpace"))), ast.Var (Short (mlit "c"))])) (ast.If (ast.Var (Short (mlit " v4"))) (ast.Let (some (mlit " v5")) (ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "rev"))), ast.Var (Short (mlit "acc"))]) (ast.App ast.Opapp [ast.Var (Long (mlit "String") (Short (mlit "implode"))), ast.Var (Short (mlit " v5"))])) (ast.Let none (ast.App ast.Opapp [ast.Var (Long (mlit "TextIO") (Short (mlit "input1"))), ast.Var (Short (mlit "input"))]) (ast.Let (some (mlit " v6")) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "c")), ast.Var (Short (mlit "acc"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "read_symbol_imp")), ast.Var (Short (mlit "input"))], ast.Var (Short (mlit " v6"))]))))))])))] (mlit "read_symbol_imp")
/- HOL4: SexpProg_env_12 = write «read_symbol_imp» Sexp_read_symbol_imp_v SexpProg_env_11 -/
def SexpProg_env_12 : sem_env v :=
  write (mlit "read_symbol_imp") Sexp_read_symbol_imp_v SexpProg_env_11
/- HOL4: Sexp_lex_aux_imp_v =
  Recclosure (merge_env SexpProg_env_12 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env)))
    [(«lex_aux_imp»,«depth»,
      Fun «input»
        (Fun «acc»
           (Let (SOME « v0») (App Opapp [Var (Long «TextIO» (Short «input1»)); Var (Short «input»)])
              (Mat (Var (Short « v0»))
                 [(Pcon (SOME (Short «None»)) [],
                   Let (SOME « v1») (App Opapp [App Opapp [Var (Short «=»); Var (Short «depth»)]; Lit (IntLit 0)])
                     (If (Var (Short « v1»)) (Var (Short «acc»))
                        (Let (SOME « v2»)
                           (Con (SOME (Short «Fail»)) [Lit (StrLit «lex_aux: missing closing parenthesis»)])
                           (Raise (Var (Short « v2»))))));
                  (Pcon (SOME (Short «Some»)) [Pvar «c»],
                   Let (SOME « v3») (App Opapp [Var (Long «Char» (Short «isSpace»)); Var (Short «c»)])
                     (If (Var (Short « v3»))
                        (App Opapp
                           [App Opapp [App Opapp [Var (Short «lex_aux_imp»); Var (Short «depth»)]; Var (Short «input»)];
                            Var (Short «acc»)])
                        (Let (SOME « v4») (App Opapp [App Opapp [Var (Short «=»); Var (Short «c»)]; Lit (Char #"(")])
                           (If (Var (Short « v4»))
                              (Let (SOME « v6») (Con (SOME (Short «Open»)) [])
                                 (Let (SOME « v7») (Con (SOME (Short «::»)) [Var (Short « v6»); Var (Short «acc»)])
                                    (Let (SOME « v5»)
                                       (App Opapp [App Opapp [Var (Short «+»); Var (Short «depth»)]; Lit (IntLit 1)])
                                       (App Opapp
                                          [App Opapp
                                             [App Opapp [Var (Short «lex_aux_imp»); Var (Short « v5»)];
                                              Var (Short «input»)]; Var (Short « v7»)]))))
                              (Let (SOME « v8»)
                                 (App Opapp [App Opapp [Var (Short «=»); Var (Short «c»)]; Lit (Char #")")])
                                 (If (Var (Short « v8»))
                                    (Let (SOME « v9»)
                                       (App Opapp [App Opapp [Var (Short «=»); Var (Short «depth»)]; Lit (IntLit 0)])
                                       (If (Var (Short « v9»))
                                          (Let (SOME « v10»)
                                             (Con (SOME (Short «Fail»))
                                                [Lit (StrLit «lex_aux: too many closing parenthesis»)])
                                             (Raise (Var (Short « v10»))))
                                          (Let (SOME « v11»)
                                             (App Opapp
                                                [App Opapp [Var (Short «=»); Var (Short «depth»)]; Lit (IntLit 1)])
                                             (If (Var (Short « v11»))
                                                (Let (SOME « v12») (Con (SOME (Short «Close»)) [])
                                                   (Con (SOME (Short «::»)) [Var (Short « v12»); Var (Short «acc»)]))
                                                (Let (SOME « v14») (Con (SOME (Short «Close»)) [])
                                                   (Let (SOME « v15»)
                                                      (Con (SOME (Short «::»)) [Var (Short « v14»); Var (Short «acc»)])
                                                      (Let (SOME « v13»)
                                                         (App Opapp
                                                            [App Opapp [Var (Short «-»); Var (Short «depth»)];
                                                             Lit (IntLit 1)])
                                                         (App Opapp
                                                            [App Opapp
                                                               [App Opapp
                                                                  [Var (Short «lex_aux_imp»); Var (Short « v13»)];
                                                                Var (Short «input»)]; Var (Short « v15»)]))))))))
                                    (Let (SOME « v16»)
                                       (App Opapp [App Opapp [Var (Short «=»); Var (Short «c»)]; Lit (Char #"\"")])
                                       (If (Var (Short « v16»))
                                          (Let (SOME «s»)
                                             (App Opapp [Var (Short «read_string_imp»); Var (Short «input»)])
                                             (Let (SOME « v17»)
                                                (App Opapp
                                                   [App Opapp [Var (Short «=»); Var (Short «depth»)]; Lit (IntLit 0)])
                                                (If (Var (Short « v17»))
                                                   (Let (SOME « v19») (Con (SOME (Short «[]»)) [])
                                                      (Let (SOME « v18») (Con (SOME (Short «Symbol»)) [Var (Short «s»)])
                                                         (Con (SOME (Short «::»))
                                                            [Var (Short « v18»); Var (Short « v19»)])))
                                                   (Let (SOME « v20») (Con (SOME (Short «Symbol»)) [Var (Short «s»)])
                                                      (Let (SOME « v21»)
                                                         (Con (SOME (Short «::»))
                                                            [Var (Short « v20»); Var (Short «acc»)])
                                                         (App Opapp
                                                            [App Opapp
                                                               [App Opapp
                                                                  [Var (Short «lex_aux_imp»); Var (Short «depth»)];
                                                                Var (Short «input»)]; Var (Short « v21»)]))))))
                                          (Let (SOME « v22») (Con (SOME (Short «[]»)) [])
                                             (Let (SOME « v23»)
                                                (Con (SOME (Short «::»)) [Var (Short «c»); Var (Short « v22»)])
                                                (Let (SOME «s»)
                                                   (App Opapp
                                                      [App Opapp [Var (Short «read_symbol_imp»); Var (Short «input»)];
                                                       Var (Short « v23»)])
                                                   (Let (SOME « v24»)
                                                      (App Opapp
                                                         [App Opapp [Var (Short «=»); Var (Short «depth»)];
                                                          Lit (IntLit 0)])
                                                      (If (Var (Short « v24»))
                                                         (Let (SOME « v26») (Con (SOME (Short «[]»)) [])
                                                            (Let (SOME « v25»)
                                                               (Con (SOME (Short «Symbol»)) [Var (Short «s»)])
                                                               (Con (SOME (Short «::»))
                                                                  [Var (Short « v25»); Var (Short « v26»)])))
                                                         (Let (SOME « v27»)
                                                            (Con (SOME (Short «Symbol»)) [Var (Short «s»)])
                                                            (Let (SOME « v28»)
                                                               (Con (SOME (Short «::»))
                                                                  [Var (Short « v27»); Var (Short «acc»)])
                                                               (App Opapp
                                                                  [App Opapp
                                                                     [App Opapp
                                                                        [Var (Short «lex_aux_imp»); Var (Short «depth»)];
                                                                      Var (Short «input»)]; Var (Short « v28»)]))))))))))))))))]))))]
    «lex_aux_imp» -/
def Sexp_lex_aux_imp_v : v :=
  Recclosure (merge_env SexpProg_env_12 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env))) [((mlit "lex_aux_imp"), (mlit "depth"), ast.Fun (mlit "input") (ast.Fun (mlit "acc") (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Long (mlit "TextIO") (Short (mlit "input1"))), ast.Var (Short (mlit "input"))]) (ast.Mat (ast.Var (Short (mlit " v0"))) [(ast.Pcon (some (Short (mlit "None"))) [], ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "depth"))], ast.Lit (ast.IntLit 0)]) (ast.If (ast.Var (Short (mlit " v1"))) (ast.Var (Short (mlit "acc"))) (ast.Let (some (mlit " v2")) (ast.Con (some (Short (mlit "Fail"))) [ast.Lit (ast.StrLit (mlit "lex_aux: missing closing parenthesis"))]) (ast.Raise (ast.Var (Short (mlit " v2"))))))), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "c")], ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.Var (Long (mlit "Char") (Short (mlit "isSpace"))), ast.Var (Short (mlit "c"))]) (ast.If (ast.Var (Short (mlit " v3"))) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "lex_aux_imp")), ast.Var (Short (mlit "depth"))], ast.Var (Short (mlit "input"))], ast.Var (Short (mlit "acc"))]) (ast.Let (some (mlit " v4")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "c"))], ast.Lit (ast.Char (chr '('))]) (ast.If (ast.Var (Short (mlit " v4"))) (ast.Let (some (mlit " v6")) (ast.Con (some (Short (mlit "Open"))) []) (ast.Let (some (mlit " v7")) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit " v6")), ast.Var (Short (mlit "acc"))]) (ast.Let (some (mlit " v5")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "depth"))], ast.Lit (ast.IntLit 1)]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "lex_aux_imp")), ast.Var (Short (mlit " v5"))], ast.Var (Short (mlit "input"))], ast.Var (Short (mlit " v7"))])))) (ast.Let (some (mlit " v8")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "c"))], ast.Lit (ast.Char (chr ')'))]) (ast.If (ast.Var (Short (mlit " v8"))) (ast.Let (some (mlit " v9")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "depth"))], ast.Lit (ast.IntLit 0)]) (ast.If (ast.Var (Short (mlit " v9"))) (ast.Let (some (mlit " v10")) (ast.Con (some (Short (mlit "Fail"))) [ast.Lit (ast.StrLit (mlit "lex_aux: too many closing parenthesis"))]) (ast.Raise (ast.Var (Short (mlit " v10"))))) (ast.Let (some (mlit " v11")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "depth"))], ast.Lit (ast.IntLit 1)]) (ast.If (ast.Var (Short (mlit " v11"))) (ast.Let (some (mlit " v12")) (ast.Con (some (Short (mlit "Close"))) []) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit " v12")), ast.Var (Short (mlit "acc"))])) (ast.Let (some (mlit " v14")) (ast.Con (some (Short (mlit "Close"))) []) (ast.Let (some (mlit " v15")) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit " v14")), ast.Var (Short (mlit "acc"))]) (ast.Let (some (mlit " v13")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "-")), ast.Var (Short (mlit "depth"))], ast.Lit (ast.IntLit 1)]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "lex_aux_imp")), ast.Var (Short (mlit " v13"))], ast.Var (Short (mlit "input"))], ast.Var (Short (mlit " v15"))])))))))) (ast.Let (some (mlit " v16")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "c"))], ast.Lit (ast.Char (chr '"'))]) (ast.If (ast.Var (Short (mlit " v16"))) (ast.Let (some (mlit "s")) (ast.App ast.Opapp [ast.Var (Short (mlit "read_string_imp")), ast.Var (Short (mlit "input"))]) (ast.Let (some (mlit " v17")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "depth"))], ast.Lit (ast.IntLit 0)]) (ast.If (ast.Var (Short (mlit " v17"))) (ast.Let (some (mlit " v19")) (ast.Con (some (Short (mlit "[]"))) []) (ast.Let (some (mlit " v18")) (ast.Con (some (Short (mlit "Symbol"))) [ast.Var (Short (mlit "s"))]) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit " v18")), ast.Var (Short (mlit " v19"))]))) (ast.Let (some (mlit " v20")) (ast.Con (some (Short (mlit "Symbol"))) [ast.Var (Short (mlit "s"))]) (ast.Let (some (mlit " v21")) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit " v20")), ast.Var (Short (mlit "acc"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "lex_aux_imp")), ast.Var (Short (mlit "depth"))], ast.Var (Short (mlit "input"))], ast.Var (Short (mlit " v21"))])))))) (ast.Let (some (mlit " v22")) (ast.Con (some (Short (mlit "[]"))) []) (ast.Let (some (mlit " v23")) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "c")), ast.Var (Short (mlit " v22"))]) (ast.Let (some (mlit "s")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "read_symbol_imp")), ast.Var (Short (mlit "input"))], ast.Var (Short (mlit " v23"))]) (ast.Let (some (mlit " v24")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "depth"))], ast.Lit (ast.IntLit 0)]) (ast.If (ast.Var (Short (mlit " v24"))) (ast.Let (some (mlit " v26")) (ast.Con (some (Short (mlit "[]"))) []) (ast.Let (some (mlit " v25")) (ast.Con (some (Short (mlit "Symbol"))) [ast.Var (Short (mlit "s"))]) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit " v25")), ast.Var (Short (mlit " v26"))]))) (ast.Let (some (mlit " v27")) (ast.Con (some (Short (mlit "Symbol"))) [ast.Var (Short (mlit "s"))]) (ast.Let (some (mlit " v28")) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit " v27")), ast.Var (Short (mlit "acc"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "lex_aux_imp")), ast.Var (Short (mlit "depth"))], ast.Var (Short (mlit "input"))], ast.Var (Short (mlit " v28"))]))))))))))))))))]))))] (mlit "lex_aux_imp")
/- HOL4: SexpProg_env_13 = write «lex_aux_imp» Sexp_lex_aux_imp_v SexpProg_env_12 -/
def SexpProg_env_13 : sem_env v :=
  write (mlit "lex_aux_imp") Sexp_lex_aux_imp_v SexpProg_env_12
/- HOL4: Sexp_lex_imp_v =
  Recclosure (merge_env SexpProg_env_13 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env)))
    [(«lex_imp»,«input»,
      Let (SOME « v0») (Con (SOME (Short «[]»)) [])
        (App Opapp
           [App Opapp [App Opapp [Var (Short «lex_aux_imp»); Lit (IntLit 0)]; Var (Short «input»)]; Var (Short « v0»)]))]
    «lex_imp» -/
def Sexp_lex_imp_v : v :=
  Recclosure (merge_env SexpProg_env_13 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env))) [((mlit "lex_imp"), (mlit "input"), ast.Let (some (mlit " v0")) (ast.Con (some (Short (mlit "[]"))) []) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "lex_aux_imp")), ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit "input"))], ast.Var (Short (mlit " v0"))]))] (mlit "lex_imp")
/- HOL4: SexpProg_env_14 = write «lex_imp» Sexp_lex_imp_v SexpProg_env_13 -/
def SexpProg_env_14 : sem_env v :=
  write (mlit "lex_imp") Sexp_lex_imp_v SexpProg_env_13
/- HOL4: parse_v =
  Closure
    (merge_env empty_env (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env))))
    «v9»
    (Mat (App Opapp [Var (Short «lex»); Var (Short «v9»)])
       [(Pcon (SOME (Short «Inl»)) [Pvar «v3»],
         Mat (Var (Short «v3»))
           [(Pcon NONE [Pvar «v2»; Pvar «v1»],Con (SOME (Short «Inl»)) [Con NONE [Var (Short «v2»); Var (Short «v1»)]])]);
        (Pcon (SOME (Short «Inr»)) [Pvar «v8»],
         Mat (Var (Short «v8»))
           [(Pcon NONE [Pvar «v7»; Pvar «v6»],
             Mat
               (App Opapp
                  [App Opapp [App Opapp [Var (Short «parse_aux»); Var (Short «v7»)]; Con (SOME (Short «[]»)) []];
                   Con (SOME (Short «[]»)) []])
               [(Pcon (SOME (Short «[]»)) [],
                 Con (SOME (Short «Inl»)) [Con NONE [Lit (StrLit «parse: empty input»); Var (Short «v6»)]]);
                (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
                 Con (SOME (Short «Inr»)) [Con NONE [Var (Short «v5»); Var (Short «v6»)]])])])]) -/
def parse_v : v :=
  Closure (merge_env empty_env (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env)))) (mlit "v9") (ast.Mat (ast.App ast.Opapp [ast.Var (Short (mlit "lex")), ast.Var (Short (mlit "v9"))]) [(ast.Pcon (some (Short (mlit "Inl"))) [ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Inl"))) [ast.Con none [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]])]), (ast.Pcon (some (Short (mlit "Inr"))) [ast.Pvar (mlit "v8")], ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon none [ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.Mat (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "parse_aux")), ast.Var (Short (mlit "v7"))], ast.Con (some (Short (mlit "[]"))) []], ast.Con (some (Short (mlit "[]"))) []]) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "Inl"))) [ast.Con none [ast.Lit (ast.StrLit (mlit "parse: empty input")), ast.Var (Short (mlit "v6"))]]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")], ast.Con (some (Short (mlit "Inr"))) [ast.Con none [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v6"))]])])])])
/- HOL4: SexpProg_env_15 = write «parse» parse_v empty_env -/
def SexpProg_env_15 : sem_env v :=
  write (mlit "parse") parse_v empty_env
/- HOL4: fromstring_v =
  Closure
    (merge_env SexpProg_env_15
       (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env)))) «v5»
    (Mat (App Opapp [Var (Short «parse»); App Explode [Var (Short «v5»)]])
       [(Pcon (SOME (Short «Inl»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Inr»)) [Pvar «v4»],
         Mat (Var (Short «v4»)) [(Pcon NONE [Pvar «v3»; Pvar «v2»],Con (SOME (Short «Some»)) [Var (Short «v3»)])])]) -/
def fromstring_v : v :=
  Closure (merge_env SexpProg_env_15 (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env)))) (mlit "v5") (ast.Mat (ast.App ast.Opapp [ast.Var (Short (mlit "parse")), ast.App ast.Explode [ast.Var (Short (mlit "v5"))]]) [(ast.Pcon (some (Short (mlit "Inl"))) [ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "None"))) []), (ast.Pcon (some (Short (mlit "Inr"))) [ast.Pvar (mlit "v4")], ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon none [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v3"))])])])
/- HOL4: SexpProg_env_16 = write «fromString» fromstring_v SexpProg_env_15 -/
def SexpProg_env_16 : sem_env v :=
  write (mlit "fromString") fromstring_v SexpProg_env_15
/- HOL4: Sexp_inputSexp_v =
  Recclosure
    (merge_env SexpProg_env_16
       (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env))))
    [(«inputSexp»,«input»,
      Let (SOME « v2») (Con (SOME (Short «[]»)) [])
        (Let (SOME « v1») (Con (SOME (Short «[]»)) [])
           (Let (SOME « v0») (App Opapp [Var (Short «lex_imp»); Var (Short «input»)])
              (Let (SOME « v3»)
                 (App Opapp
                    [App Opapp [App Opapp [Var (Short «parse_aux»); Var (Short « v0»)]; Var (Short « v1»)];
                     Var (Short « v2»)])
                 (Mat (Var (Short « v3»))
                    [(Pcon (SOME (Short «[]»)) [],
                      Let (SOME « v4») (Con (SOME (Short «Fail»)) [Lit (StrLit «parse: empty input»)])
                        (Raise (Var (Short « v4»)))); (Pcon (SOME (Short «::»)) [Pvar «v»; Pany],Var (Short «v»))])))))]
    «inputSexp» -/
def Sexp_inputSexp_v : v :=
  Recclosure (merge_env SexpProg_env_16 (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env)))) [((mlit "inputSexp"), (mlit "input"), ast.Let (some (mlit " v2")) (ast.Con (some (Short (mlit "[]"))) []) (ast.Let (some (mlit " v1")) (ast.Con (some (Short (mlit "[]"))) []) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "lex_imp")), ast.Var (Short (mlit "input"))]) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "parse_aux")), ast.Var (Short (mlit " v0"))], ast.Var (Short (mlit " v1"))], ast.Var (Short (mlit " v2"))]) (ast.Mat (ast.Var (Short (mlit " v3"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Let (some (mlit " v4")) (ast.Con (some (Short (mlit "Fail"))) [ast.Lit (ast.StrLit (mlit "parse: empty input"))]) (ast.Raise (ast.Var (Short (mlit " v4"))))), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v"), ast.Pany], ast.Var (Short (mlit "v")))])))))] (mlit "inputSexp")
/- HOL4: SexpProg_env_17 = write «inputSexp» Sexp_inputSexp_v SexpProg_env_16 -/
def SexpProg_env_17 : sem_env v :=
  write (mlit "inputSexp") Sexp_inputSexp_v SexpProg_env_16
/- HOL4: SexpProg_env_18 =
  write_cons «Size» (2,TypeStamp «Size» 19 3)
    (write_cons «Append_1» (3,TypeStamp «Append_1» 19 2)
       (write_cons «String» (1,TypeStamp «String» 19 1)
          (write_cons «Parenthesis» (1,TypeStamp «Parenthesis» 19 0) empty_env))) -/
def SexpProg_env_18 : sem_env v :=
  write_cons (mlit "Size") (2, TypeStamp (mlit "Size") 19 3) (write_cons (mlit "Append_1") (3, TypeStamp (mlit "Append_1") 19 2) (write_cons (mlit "String") (1, TypeStamp (mlit "String") 19 1) (write_cons (mlit "Parenthesis") (1, TypeStamp (mlit "Parenthesis") 19 0) empty_env)))
/- HOL4: flatten_v =
  Recclosure
    (merge_env SexpProg_env_18
       (merge_env SexpProg_env_17
          (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env)))))
    [(«flatten»,«v9»,
      Fun «v10»
        (Fun «v8»
           (Mat (Var (Short «v10»))
              [(Pcon (SOME (Short «Parenthesis»)) [Pvar «v1»],
                Con (SOME (Short «::»))
                  [Lit (StrLit «(»);
                   App Opapp
                     [App Opapp
                        [App Opapp
                           [Var (Short «flatten»);
                            App Strcat
                              [Con (SOME (Short «::»))
                                 [Var (Short «v9»);
                                  Con (SOME (Short «::»)) [Lit (StrLit «   »); Con (SOME (Short «[]»)) []]]]];
                         Var (Short «v1»)]; Con (SOME (Short «::»)) [Lit (StrLit «)»); Var (Short «v8»)]]]);
               (Pcon (SOME (Short «String»)) [Pvar «v2»],Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v8»)]);
               (Pcon (SOME (Short «Append_1»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «flatten»); Var (Short «v9»)]; Var (Short «v5»)];
                   Con (SOME (Short «::»))
                     [If (Var (Short «v4»)) (Var (Short «v9»)) (Lit (StrLit « »));
                      App Opapp
                        [App Opapp [App Opapp [Var (Short «flatten»); Var (Short «v9»)]; Var (Short «v3»)];
                         Var (Short «v8»)]]]);
               (Pcon (SOME (Short «Size»)) [Pvar «v7»; Pvar «v6»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «flatten»); Var (Short «v9»)]; Var (Short «v6»)]; Var (Short «v8»)])])))]
    «flatten» -/
def flatten_v : v :=
  Recclosure (merge_env SexpProg_env_18 (merge_env SexpProg_env_17 (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env))))) [((mlit "flatten"), (mlit "v9"), ast.Fun (mlit "v10") (ast.Fun (mlit "v8") (ast.Mat (ast.Var (Short (mlit "v10"))) [(ast.Pcon (some (Short (mlit "Parenthesis"))) [ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.StrLit (mlit "(")), ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "flatten")), ast.App ast.Strcat [ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v9")), ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.StrLit (mlit "   ")), ast.Con (some (Short (mlit "[]"))) []]]]], ast.Var (Short (mlit "v1"))], ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.StrLit (mlit ")")), ast.Var (Short (mlit "v8"))]]]), (ast.Pcon (some (Short (mlit "String"))) [ast.Pvar (mlit "v2")], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v8"))]), (ast.Pcon (some (Short (mlit "Append_1"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "flatten")), ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v5"))], ast.Con (some (Short (mlit "::"))) [ast.If (ast.Var (Short (mlit "v4"))) (ast.Var (Short (mlit "v9"))) (ast.Lit (ast.StrLit (mlit " "))), ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "flatten")), ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v8"))]]]), (ast.Pcon (some (Short (mlit "Size"))) [ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "flatten")), ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v8"))])])))] (mlit "flatten")
/- HOL4: SexpProg_env_19 = write «flatten» flatten_v SexpProg_env_18 -/
def SexpProg_env_19 : sem_env v :=
  write (mlit "flatten") flatten_v SexpProg_env_18
/- HOL4: get_size_v =
  Recclosure
    (merge_env SexpProg_env_19
       (merge_env SexpProg_env_17
          (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env)))))
    [(«get_size»,«v8»,
      Mat (Var (Short «v8»))
        [(Pcon (SOME (Short «Parenthesis»)) [Pvar «v1»],
          App (Arith Add IntT) [App Opapp [Var (Short «get_size»); Var (Short «v1»)]; Lit (IntLit 2)]);
         (Pcon (SOME (Short «String»)) [Pvar «v2»],Lit (IntLit 0));
         (Pcon (SOME (Short «Append_1»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»],
          App (Arith Add IntT)
            [App (Arith Add IntT)
               [App Opapp [Var (Short «get_size»); Var (Short «v5»)];
                App Opapp [Var (Short «get_size»); Var (Short «v3»)]]; Lit (IntLit 1)]);
         (Pcon (SOME (Short «Size»)) [Pvar «v7»; Pvar «v6»],Var (Short «v7»))])] «get_size» -/
def get_size_v : v :=
  Recclosure (merge_env SexpProg_env_19 (merge_env SexpProg_env_17 (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env))))) [((mlit "get_size"), (mlit "v8"), ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Parenthesis"))) [ast.Pvar (mlit "v1")], ast.App (ast.Arith ast.Add ast.IntT) [ast.App ast.Opapp [ast.Var (Short (mlit "get_size")), ast.Var (Short (mlit "v1"))], ast.Lit (ast.IntLit 2)]), (ast.Pcon (some (Short (mlit "String"))) [ast.Pvar (mlit "v2")], ast.Lit (ast.IntLit 0)), (ast.Pcon (some (Short (mlit "Append_1"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.App (ast.Arith ast.Add ast.IntT) [ast.App (ast.Arith ast.Add ast.IntT) [ast.App ast.Opapp [ast.Var (Short (mlit "get_size")), ast.Var (Short (mlit "v5"))], ast.App ast.Opapp [ast.Var (Short (mlit "get_size")), ast.Var (Short (mlit "v3"))]], ast.Lit (ast.IntLit 1)]), (ast.Pcon (some (Short (mlit "Size"))) [ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.Var (Short (mlit "v7")))])] (mlit "get_size")
/- HOL4: SexpProg_env_20 = write «get_size» get_size_v SexpProg_env_19 -/
def SexpProg_env_20 : sem_env v :=
  write (mlit "get_size") get_size_v SexpProg_env_19
/- HOL4: get_next_size_v =
  Recclosure
    (merge_env SexpProg_env_20
       (merge_env SexpProg_env_17
          (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env)))))
    [(«get_next_size»,«v8»,
      Mat (Var (Short «v8»))
        [(Pcon (SOME (Short «Parenthesis»)) [Pvar «v1»],
          App (Arith Add IntT) [App Opapp [Var (Short «get_next_size»); Var (Short «v1»)]; Lit (IntLit 2)]);
         (Pcon (SOME (Short «String»)) [Pvar «v2»],Lit (IntLit 0));
         (Pcon (SOME (Short «Append_1»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»],
          App Opapp [Var (Short «get_next_size»); Var (Short «v5»)]);
         (Pcon (SOME (Short «Size»)) [Pvar «v7»; Pvar «v6»],Var (Short «v7»))])] «get_next_size» -/
def get_next_size_v : v :=
  Recclosure (merge_env SexpProg_env_20 (merge_env SexpProg_env_17 (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env))))) [((mlit "get_next_size"), (mlit "v8"), ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Parenthesis"))) [ast.Pvar (mlit "v1")], ast.App (ast.Arith ast.Add ast.IntT) [ast.App ast.Opapp [ast.Var (Short (mlit "get_next_size")), ast.Var (Short (mlit "v1"))], ast.Lit (ast.IntLit 2)]), (ast.Pcon (some (Short (mlit "String"))) [ast.Pvar (mlit "v2")], ast.Lit (ast.IntLit 0)), (ast.Pcon (some (Short (mlit "Append_1"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.App ast.Opapp [ast.Var (Short (mlit "get_next_size")), ast.Var (Short (mlit "v5"))]), (ast.Pcon (some (Short (mlit "Size"))) [ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.Var (Short (mlit "v7")))])] (mlit "get_next_size")
/- HOL4: SexpProg_env_21 = write «get_next_size» get_next_size_v SexpProg_env_20 -/
def SexpProg_env_21 : sem_env v :=
  write (mlit "get_next_size") get_next_size_v SexpProg_env_20
/- HOL4: remove_all_v =
  Recclosure
    (merge_env SexpProg_env_21
       (merge_env SexpProg_env_17
          (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env)))))
    [(«remove_all»,«v8»,
      Mat (Var (Short «v8»))
        [(Pcon (SOME (Short «Parenthesis»)) [Pvar «v1»],
          Con (SOME (Short «Parenthesis»)) [App Opapp [Var (Short «remove_all»); Var (Short «v1»)]]);
         (Pcon (SOME (Short «String»)) [Pvar «v2»],Con (SOME (Short «String»)) [Var (Short «v2»)]);
         (Pcon (SOME (Short «Append_1»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»],
          Con (SOME (Short «Append_1»))
            [App Opapp [Var (Short «remove_all»); Var (Short «v5»)];
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             App Opapp [Var (Short «remove_all»); Var (Short «v3»)]]);
         (Pcon (SOME (Short «Size»)) [Pvar «v7»; Pvar «v6»],App Opapp [Var (Short «remove_all»); Var (Short «v6»)])])]
    «remove_all» -/
def remove_all_v : v :=
  Recclosure (merge_env SexpProg_env_21 (merge_env SexpProg_env_17 (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env))))) [((mlit "remove_all"), (mlit "v8"), ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Parenthesis"))) [ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Parenthesis"))) [ast.App ast.Opapp [ast.Var (Short (mlit "remove_all")), ast.Var (Short (mlit "v1"))]]), (ast.Pcon (some (Short (mlit "String"))) [ast.Pvar (mlit "v2")], ast.Con (some (Short (mlit "String"))) [ast.Var (Short (mlit "v2"))]), (ast.Pcon (some (Short (mlit "Append_1"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Con (some (Short (mlit "Append_1"))) [ast.App ast.Opapp [ast.Var (Short (mlit "remove_all")), ast.Var (Short (mlit "v5"))], ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)], ast.App ast.Opapp [ast.Var (Short (mlit "remove_all")), ast.Var (Short (mlit "v3"))]]), (ast.Pcon (some (Short (mlit "Size"))) [ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.App ast.Opapp [ast.Var (Short (mlit "remove_all")), ast.Var (Short (mlit "v6"))])])] (mlit "remove_all")
/- HOL4: SexpProg_env_22 = write «remove_all» remove_all_v SexpProg_env_21 -/
def SexpProg_env_22 : sem_env v :=
  write (mlit "remove_all") remove_all_v SexpProg_env_21
/- HOL4: smart_remove_v =
  Recclosure
    (merge_env SexpProg_env_22
       (merge_env SexpProg_env_17
          (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env)))))
    [(«smart_remove»,«v10»,
      Fun «v11»
        (Fun «v12»
           (Mat (Var (Short «v12»))
              [(Pcon (SOME (Short «Parenthesis»)) [Pvar «v1»],
                Con (SOME (Short «Parenthesis»))
                  [App Opapp
                     [App Opapp
                        [App Opapp
                           [Var (Short «smart_remove»); App (Arith Add IntT) [Var (Short «v10»); Lit (IntLit 1)]];
                         App (Arith Add IntT) [Var (Short «v11»); Lit (IntLit 1)]]; Var (Short «v1»)]]);
               (Pcon (SOME (Short «String»)) [Pvar «v2»],Con (SOME (Short «String»)) [Var (Short «v2»)]);
               (Pcon (SOME (Short «Append_1»)) [Pvar «v7»; Pvar «v6»; Pvar «v5»],
                Let (SOME «v4») (App Opapp [Var (Short «get_size»); Var (Short «v7»)])
                  (Let (SOME «v3») (App Opapp [Var (Short «get_next_size»); Var (Short «v5»)])
                     (If
                        (App (Test (Compare Lt) IntT)
                           [App (Arith Add IntT)
                              [App (Arith Add IntT) [Var (Short «v11»); Var (Short «v4»)]; Var (Short «v3»)];
                            Lit (IntLit 50)])
                        (Con (SOME (Short «Append_1»))
                           [App Opapp
                              [App Opapp [App Opapp [Var (Short «smart_remove»); Var (Short «v10»)]; Var (Short «v11»)];
                               Var (Short «v7»)]; App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                            App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «smart_remove»); Var (Short «v10»)];
                                  App (Arith Add IntT) [Var (Short «v11»); Var (Short «v4»)]]; Var (Short «v5»)]])
                        (Con (SOME (Short «Append_1»))
                           [App Opapp
                              [App Opapp [App Opapp [Var (Short «smart_remove»); Var (Short «v10»)]; Var (Short «v11»)];
                               Var (Short «v7»)]; App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                            App Opapp
                              [App Opapp [App Opapp [Var (Short «smart_remove»); Var (Short «v10»)]; Var (Short «v10»)];
                               Var (Short «v5»)]]))));
               (Pcon (SOME (Short «Size»)) [Pvar «v9»; Pvar «v8»],
                If
                  (App (Test (Compare Lt) IntT)
                     [App (Arith Add IntT) [Var (Short «v11»); Var (Short «v9»)]; Lit (IntLit 70)])
                  (App Opapp [Var (Short «remove_all»); Var (Short «v8»)])
                  (App Opapp
                     [App Opapp [App Opapp [Var (Short «smart_remove»); Var (Short «v10»)]; Var (Short «v11»)];
                      Var (Short «v8»)]))])))] «smart_remove» -/
def smart_remove_v : v :=
  Recclosure (merge_env SexpProg_env_22 (merge_env SexpProg_env_17 (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env))))) [((mlit "smart_remove"), (mlit "v10"), ast.Fun (mlit "v11") (ast.Fun (mlit "v12") (ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon (some (Short (mlit "Parenthesis"))) [ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Parenthesis"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "smart_remove")), ast.App (ast.Arith ast.Add ast.IntT) [ast.Var (Short (mlit "v10")), ast.Lit (ast.IntLit 1)]], ast.App (ast.Arith ast.Add ast.IntT) [ast.Var (Short (mlit "v11")), ast.Lit (ast.IntLit 1)]], ast.Var (Short (mlit "v1"))]]), (ast.Pcon (some (Short (mlit "String"))) [ast.Pvar (mlit "v2")], ast.Con (some (Short (mlit "String"))) [ast.Var (Short (mlit "v2"))]), (ast.Pcon (some (Short (mlit "Append_1"))) [ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5")], ast.Let (some (mlit "v4")) (ast.App ast.Opapp [ast.Var (Short (mlit "get_size")), ast.Var (Short (mlit "v7"))]) (ast.Let (some (mlit "v3")) (ast.App ast.Opapp [ast.Var (Short (mlit "get_next_size")), ast.Var (Short (mlit "v5"))]) (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.App (ast.Arith ast.Add ast.IntT) [ast.App (ast.Arith ast.Add ast.IntT) [ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.Lit (ast.IntLit 50)]) (ast.Con (some (Short (mlit "Append_1"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "smart_remove")), ast.Var (Short (mlit "v10"))], ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v7"))], ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "smart_remove")), ast.Var (Short (mlit "v10"))], ast.App (ast.Arith ast.Add ast.IntT) [ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v4"))]], ast.Var (Short (mlit "v5"))]]) (ast.Con (some (Short (mlit "Append_1"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "smart_remove")), ast.Var (Short (mlit "v10"))], ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v7"))], ast.App (ast.Test (ast.Compare ast.Leq) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "smart_remove")), ast.Var (Short (mlit "v10"))], ast.Var (Short (mlit "v10"))], ast.Var (Short (mlit "v5"))]])))), (ast.Pcon (some (Short (mlit "Size"))) [ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8")], ast.If (ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.App (ast.Arith ast.Add ast.IntT) [ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v9"))], ast.Lit (ast.IntLit 70)]) (ast.App ast.Opapp [ast.Var (Short (mlit "remove_all")), ast.Var (Short (mlit "v8"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "smart_remove")), ast.Var (Short (mlit "v10"))], ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v8"))]))])))] (mlit "smart_remove")
/- HOL4: SexpProg_env_23 = write «smart_remove» smart_remove_v SexpProg_env_22 -/
def SexpProg_env_23 : sem_env v :=
  write (mlit "smart_remove") smart_remove_v SexpProg_env_22
/- HOL4: annotate_v =
  Recclosure
    (merge_env SexpProg_env_23
       (merge_env SexpProg_env_17
          (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env)))))
    [(«annotate»,«v11»,
      Mat (Var (Short «v11»))
        [(Pcon (SOME (Short «Parenthesis»)) [Pvar «v2»],
          Let (SOME «v1») (App Opapp [Var (Short «annotate»); Var (Short «v2»)])
            (Con (SOME (Short «Size»))
               [App (Arith Add IntT) [App Opapp [Var (Short «get_size»); Var (Short «v1»)]; Lit (IntLit 2)];
                Con (SOME (Short «Parenthesis»)) [Var (Short «v1»)]]));
         (Pcon (SOME (Short «String»)) [Pvar «v3»],
          Con (SOME (Short «Size»)) [App Strlen [Var (Short «v3»)]; Con (SOME (Short «String»)) [Var (Short «v3»)]]);
         (Pcon (SOME (Short «Append_1»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»],
          Let (SOME «v5») (App Opapp [Var (Short «annotate»); Var (Short «v8»)])
            (Let (SOME «v4») (App Opapp [Var (Short «annotate»); Var (Short «v6»)])
               (Con (SOME (Short «Append_1»)) [Var (Short «v5»); Var (Short «v7»); Var (Short «v4»)])));
         (Pcon (SOME (Short «Size»)) [Pvar «v10»; Pvar «v9»],
          Con (SOME (Short «Size»)) [Var (Short «v10»); App Opapp [Var (Short «annotate»); Var (Short «v9»)]])])]
    «annotate» -/
def annotate_v : v :=
  Recclosure (merge_env SexpProg_env_23 (merge_env SexpProg_env_17 (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env))))) [((mlit "annotate"), (mlit "v11"), ast.Mat (ast.Var (Short (mlit "v11"))) [(ast.Pcon (some (Short (mlit "Parenthesis"))) [ast.Pvar (mlit "v2")], ast.Let (some (mlit "v1")) (ast.App ast.Opapp [ast.Var (Short (mlit "annotate")), ast.Var (Short (mlit "v2"))]) (ast.Con (some (Short (mlit "Size"))) [ast.App (ast.Arith ast.Add ast.IntT) [ast.App ast.Opapp [ast.Var (Short (mlit "get_size")), ast.Var (Short (mlit "v1"))], ast.Lit (ast.IntLit 2)], ast.Con (some (Short (mlit "Parenthesis"))) [ast.Var (Short (mlit "v1"))]])), (ast.Pcon (some (Short (mlit "String"))) [ast.Pvar (mlit "v3")], ast.Con (some (Short (mlit "Size"))) [ast.App ast.Strlen [ast.Var (Short (mlit "v3"))], ast.Con (some (Short (mlit "String"))) [ast.Var (Short (mlit "v3"))]]), (ast.Pcon (some (Short (mlit "Append_1"))) [ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.Let (some (mlit "v5")) (ast.App ast.Opapp [ast.Var (Short (mlit "annotate")), ast.Var (Short (mlit "v8"))]) (ast.Let (some (mlit "v4")) (ast.App ast.Opapp [ast.Var (Short (mlit "annotate")), ast.Var (Short (mlit "v6"))]) (ast.Con (some (Short (mlit "Append_1"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v4"))]))), (ast.Pcon (some (Short (mlit "Size"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9")], ast.Con (some (Short (mlit "Size"))) [ast.Var (Short (mlit "v10")), ast.App ast.Opapp [ast.Var (Short (mlit "annotate")), ast.Var (Short (mlit "v9"))]])])] (mlit "annotate")
/- HOL4: SexpProg_env_24 = write «annotate» annotate_v SexpProg_env_23 -/
def SexpProg_env_24 : sem_env v :=
  write (mlit "annotate") annotate_v SexpProg_env_23
/- HOL4: newlines_v =
  Recclosure
    (merge_env SexpProg_env_24
       (merge_env SexpProg_env_17
          (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env)))))
    [(«newlines»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «String»)) [Lit (StrLit «»)]);
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          Mat (Var (Short «v3»))
            [(Pcon (SOME (Short «[]»)) [],Var (Short «v4»));
             (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
              Con (SOME (Short «Append_1»))
                [Var (Short «v4»); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                 App Opapp [Var (Short «newlines»); Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]]])])])]
    «newlines» -/
def newlines_v : v :=
  Recclosure (merge_env SexpProg_env_24 (merge_env SexpProg_env_17 (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env))))) [((mlit "newlines"), (mlit "v5"), ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "String"))) [ast.Lit (ast.StrLit (mlit ""))]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Var (Short (mlit "v4"))), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Append_1"))) [ast.Var (Short (mlit "v4")), ast.App (ast.Test (ast.Compare ast.Leq) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)], ast.App ast.Opapp [ast.Var (Short (mlit "newlines")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]]])])])] (mlit "newlines")
/- HOL4: SexpProg_env_25 = write «newlines» newlines_v SexpProg_env_24 -/
def SexpProg_env_25 : sem_env v :=
  write (mlit "newlines") newlines_v SexpProg_env_24
/- HOL4: v2pretty_v =
  Recclosure
    (merge_env SexpProg_env_25
       (merge_env SexpProg_env_17
          (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env)))))
    [(«v2pretty»,«v4»,
      Mat (Var (Short «v4»))
        [(Pcon (SOME (Short «Str»)) [Pvar «v1»],Con (SOME (Short «String»)) [Var (Short «v1»)]);
         (Pcon (SOME (Short «Trees»)) [Pvar «v2»],
          Con (SOME (Short «Parenthesis»))
            [App Opapp [Var (Short «newlines»); App Opapp [Var (Short «vs2pretty»); Var (Short «v2»)]]]);
         (Pcon (SOME (Short «Grabline»)) [Pvar «v3»],
          Con (SOME (Short «Size»)) [Lit (IntLit 100000); App Opapp [Var (Short «v2pretty»); Var (Short «v3»)]])]);
     («vs2pretty»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «v2pretty»); Var (Short «v2»)];
             App Opapp [Var (Short «vs2pretty»); Var (Short «v1»)]])])] «v2pretty» -/
def v2pretty_v : v :=
  Recclosure (merge_env SexpProg_env_25 (merge_env SexpProg_env_17 (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env))))) [((mlit "v2pretty"), (mlit "v4"), ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "Str"))) [ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "String"))) [ast.Var (Short (mlit "v1"))]), (ast.Pcon (some (Short (mlit "Trees"))) [ast.Pvar (mlit "v2")], ast.Con (some (Short (mlit "Parenthesis"))) [ast.App ast.Opapp [ast.Var (Short (mlit "newlines")), ast.App ast.Opapp [ast.Var (Short (mlit "vs2pretty")), ast.Var (Short (mlit "v2"))]]]), (ast.Pcon (some (Short (mlit "Grabline"))) [ast.Pvar (mlit "v3")], ast.Con (some (Short (mlit "Size"))) [ast.Lit (ast.IntLit 100000), ast.App ast.Opapp [ast.Var (Short (mlit "v2pretty")), ast.Var (Short (mlit "v3"))]])]), ((mlit "vs2pretty"), (mlit "v3"), ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "[]"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "v2pretty")), ast.Var (Short (mlit "v2"))], ast.App ast.Opapp [ast.Var (Short (mlit "vs2pretty")), ast.Var (Short (mlit "v1"))]])])] (mlit "v2pretty")
/- HOL4: vs2pretty_v =
  Recclosure
    (merge_env SexpProg_env_25
       (merge_env SexpProg_env_17
          (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env)))))
    [(«v2pretty»,«v4»,
      Mat (Var (Short «v4»))
        [(Pcon (SOME (Short «Str»)) [Pvar «v1»],Con (SOME (Short «String»)) [Var (Short «v1»)]);
         (Pcon (SOME (Short «Trees»)) [Pvar «v2»],
          Con (SOME (Short «Parenthesis»))
            [App Opapp [Var (Short «newlines»); App Opapp [Var (Short «vs2pretty»); Var (Short «v2»)]]]);
         (Pcon (SOME (Short «Grabline»)) [Pvar «v3»],
          Con (SOME (Short «Size»)) [Lit (IntLit 100000); App Opapp [Var (Short «v2pretty»); Var (Short «v3»)]])]);
     («vs2pretty»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «v2pretty»); Var (Short «v2»)];
             App Opapp [Var (Short «vs2pretty»); Var (Short «v1»)]])])] «vs2pretty» -/
def vs2pretty_v : v :=
  Recclosure (merge_env SexpProg_env_25 (merge_env SexpProg_env_17 (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env))))) [((mlit "v2pretty"), (mlit "v4"), ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "Str"))) [ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "String"))) [ast.Var (Short (mlit "v1"))]), (ast.Pcon (some (Short (mlit "Trees"))) [ast.Pvar (mlit "v2")], ast.Con (some (Short (mlit "Parenthesis"))) [ast.App ast.Opapp [ast.Var (Short (mlit "newlines")), ast.App ast.Opapp [ast.Var (Short (mlit "vs2pretty")), ast.Var (Short (mlit "v2"))]]]), (ast.Pcon (some (Short (mlit "Grabline"))) [ast.Pvar (mlit "v3")], ast.Con (some (Short (mlit "Size"))) [ast.Lit (ast.IntLit 100000), ast.App ast.Opapp [ast.Var (Short (mlit "v2pretty")), ast.Var (Short (mlit "v3"))]])]), ((mlit "vs2pretty"), (mlit "v3"), ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "[]"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "v2pretty")), ast.Var (Short (mlit "v2"))], ast.App ast.Opapp [ast.Var (Short (mlit "vs2pretty")), ast.Var (Short (mlit "v1"))]])])] (mlit "vs2pretty")
/- HOL4: SexpProg_env_26 = write «v2pretty» v2pretty_v (write «vs2pretty» vs2pretty_v SexpProg_env_25) -/
def SexpProg_env_26 : sem_env v :=
  write (mlit "v2pretty") v2pretty_v (write (mlit "vs2pretty") vs2pretty_v SexpProg_env_25)
/- HOL4: str_every_v =
  Recclosure
    (merge_env SexpProg_env_26
       (merge_env SexpProg_env_17
          (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env)))))
    [(«str_every»,«v2»,
      Fun «v1»
        (Fun «v3»
           (If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)])
              (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
              (Log Andalso
                 (App Opapp
                    [Var (Short «v2»);
                     App Strsub [Var (Short «v3»); App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 1)]]])
                 (App Opapp
                    [App Opapp
                       [App Opapp [Var (Short «str_every»); Var (Short «v2»)];
                        App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 1)]]; Var (Short «v3»)])))))] «str_every» -/
def str_every_v : v :=
  Recclosure (merge_env SexpProg_env_26 (merge_env SexpProg_env_17 (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env))))) [((mlit "str_every"), (mlit "v2"), ast.Fun (mlit "v1") (ast.Fun (mlit "v3") (ast.If (ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 0)]) (ast.App (ast.Test (ast.Compare ast.Leq) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]) (ast.Log ast.Andalso (ast.App ast.Opapp [ast.Var (Short (mlit "v2")), ast.App ast.Strsub [ast.Var (Short (mlit "v3")), ast.App (ast.Arith ast.Sub ast.IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 1)]]]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "str_every")), ast.Var (Short (mlit "v2"))], ast.App (ast.Arith ast.Sub ast.IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 1)]], ast.Var (Short (mlit "v3"))])))))] (mlit "str_every")
/- HOL4: SexpProg_env_27 = write «str_every» str_every_v SexpProg_env_26 -/
def SexpProg_env_27 : sem_env v :=
  write (mlit "str_every") str_every_v SexpProg_env_26
/- HOL4: is_safe_char_v =
  Closure
    (merge_env SexpProg_env_27
       (merge_env SexpProg_env_17
          (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env))))) «v1»
    (Log Andalso
       (Log Andalso (App (Arith Not BoolT) [App (Test Equal CharT) [Var (Short «v1»); Lit (Char #"(")]])
          (Log Andalso (App (Arith Not BoolT) [App (Test Equal CharT) [Var (Short «v1»); Lit (Char #")")]])
             (Log Andalso (App (Arith Not BoolT) [App (Test Equal CharT) [Var (Short «v1»); Lit (Char #"\"")]])
                (App (Arith Not BoolT) [App (Test Equal CharT) [Var (Short «v1»); Lit (Char #"\^@")]]))))
       (App (Arith Not BoolT) [App Opapp [Var (Long «Char» (Short «isSpace»)); Var (Short «v1»)]])) -/
def is_safe_char_v : v :=
  Closure (merge_env SexpProg_env_27 (merge_env SexpProg_env_17 (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env))))) (mlit "v1") (ast.Log ast.Andalso (ast.Log ast.Andalso (ast.App (ast.Arith ast.Not ast.BoolT) [ast.App (ast.Test ast.Equal ast.CharT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.Char (chr '('))]]) (ast.Log ast.Andalso (ast.App (ast.Arith ast.Not ast.BoolT) [ast.App (ast.Test ast.Equal ast.CharT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.Char (chr ')'))]]) (ast.Log ast.Andalso (ast.App (ast.Arith ast.Not ast.BoolT) [ast.App (ast.Test ast.Equal ast.CharT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.Char (chr '"'))]]) (ast.App (ast.Arith ast.Not ast.BoolT) [ast.App (ast.Test ast.Equal ast.CharT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.Char (CHR 0))]])))) (ast.App (ast.Arith ast.Not ast.BoolT) [ast.App ast.Opapp [ast.Var (Long (mlit "Char") (Short (mlit "isSpace"))), ast.Var (Short (mlit "v1"))]]))
/- HOL4: SexpProg_env_28 = write «is_safe_char» is_safe_char_v SexpProg_env_27 -/
def SexpProg_env_28 : sem_env v :=
  write (mlit "is_safe_char") is_safe_char_v SexpProg_env_27
/- HOL4: make_str_safe_v =
  Closure
    (merge_env SexpProg_env_28
       (merge_env SexpProg_env_17
          (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env))))) «v1»
    (If (App (Test Equal StrT) [Var (Short «v1»); Lit (StrLit «»)]) (Lit (StrLit «\"\"»))
       (If
          (App Opapp
             [App Opapp [App Opapp [Var (Short «str_every»); Var (Short «is_safe_char»)]; App Strlen [Var (Short «v1»)]];
              Var (Short «v1»)]) (Var (Short «v1»))
          (App Opapp [Var (Long «String» (Short «escape_str»)); Var (Short «v1»)]))) -/
def make_str_safe_v : v :=
  Closure (merge_env SexpProg_env_28 (merge_env SexpProg_env_17 (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env))))) (mlit "v1") (ast.If (ast.App (ast.Test ast.Equal ast.StrT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.StrLit (mlit ""))]) (ast.Lit (ast.StrLit (mlit "\"\""))) (ast.If (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "str_every")), ast.Var (Short (mlit "is_safe_char"))], ast.App ast.Strlen [ast.Var (Short (mlit "v1"))]], ast.Var (Short (mlit "v1"))]) (ast.Var (Short (mlit "v1"))) (ast.App ast.Opapp [ast.Var (Long (mlit "String") (Short (mlit "escape_str"))), ast.Var (Short (mlit "v1"))])))
/- HOL4: SexpProg_env_29 = write «make_str_safe» make_str_safe_v SexpProg_env_28 -/
def SexpProg_env_29 : sem_env v :=
  write (mlit "make_str_safe") make_str_safe_v SexpProg_env_28
/- HOL4: sexp_to_app_list_v =
  Recclosure
    (merge_env SexpProg_env_29
       (merge_env SexpProg_env_17
          (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env)))))
    [(«sexp_to_app_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «Atom»)) [Pvar «v1»],
          Con (SOME (Short «List»))
            [Con (SOME (Short «::»))
               [App Opapp [Var (Short «make_str_safe»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Expr»)) [Pvar «v2»],
          Con (SOME (Short «Append»))
            [Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Lit (StrLit «(»); Con (SOME (Short «[]»)) []]];
             Con (SOME (Short «Append»))
               [App Opapp [Var (Short «sexps_to_app_list»); Var (Short «v2»)];
                Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Lit (StrLit «)»); Con (SOME (Short «[]»)) []]]]])]);
     («sexps_to_app_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «List»)) [Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          If (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v1»)])
            (App Opapp [Var (Short «sexp_to_app_list»); Var (Short «v2»)])
            (Con (SOME (Short «Append»))
               [App Opapp [Var (Short «sexp_to_app_list»); Var (Short «v2»)];
                Con (SOME (Short «Append»))
                  [Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Lit (StrLit « »); Con (SOME (Short «[]»)) []]];
                   App Opapp [Var (Short «sexps_to_app_list»); Var (Short «v1»)]]]))])] «sexp_to_app_list» -/
def sexp_to_app_list_v : v :=
  Recclosure (merge_env SexpProg_env_29 (merge_env SexpProg_env_17 (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env))))) [((mlit "sexp_to_app_list"), (mlit "v3"), ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Atom"))) [ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "List"))) [ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "make_str_safe")), ast.Var (Short (mlit "v1"))], ast.Con (some (Short (mlit "[]"))) []]]), (ast.Pcon (some (Short (mlit "Expr"))) [ast.Pvar (mlit "v2")], ast.Con (some (Short (mlit "Append"))) [ast.Con (some (Short (mlit "List"))) [ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.StrLit (mlit "(")), ast.Con (some (Short (mlit "[]"))) []]], ast.Con (some (Short (mlit "Append"))) [ast.App ast.Opapp [ast.Var (Short (mlit "sexps_to_app_list")), ast.Var (Short (mlit "v2"))], ast.Con (some (Short (mlit "List"))) [ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.StrLit (mlit ")")), ast.Con (some (Short (mlit "[]"))) []]]]])]), ((mlit "sexps_to_app_list"), (mlit "v3"), ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "List"))) [ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "null"))), ast.Var (Short (mlit "v1"))]) (ast.App ast.Opapp [ast.Var (Short (mlit "sexp_to_app_list")), ast.Var (Short (mlit "v2"))]) (ast.Con (some (Short (mlit "Append"))) [ast.App ast.Opapp [ast.Var (Short (mlit "sexp_to_app_list")), ast.Var (Short (mlit "v2"))], ast.Con (some (Short (mlit "Append"))) [ast.Con (some (Short (mlit "List"))) [ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.StrLit (mlit " ")), ast.Con (some (Short (mlit "[]"))) []]], ast.App ast.Opapp [ast.Var (Short (mlit "sexps_to_app_list")), ast.Var (Short (mlit "v1"))]]]))])] (mlit "sexp_to_app_list")
/- HOL4: sexps_to_app_list_v =
  Recclosure
    (merge_env SexpProg_env_29
       (merge_env SexpProg_env_17
          (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env)))))
    [(«sexp_to_app_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «Atom»)) [Pvar «v1»],
          Con (SOME (Short «List»))
            [Con (SOME (Short «::»))
               [App Opapp [Var (Short «make_str_safe»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Expr»)) [Pvar «v2»],
          Con (SOME (Short «Append»))
            [Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Lit (StrLit «(»); Con (SOME (Short «[]»)) []]];
             Con (SOME (Short «Append»))
               [App Opapp [Var (Short «sexps_to_app_list»); Var (Short «v2»)];
                Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Lit (StrLit «)»); Con (SOME (Short «[]»)) []]]]])]);
     («sexps_to_app_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «List»)) [Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          If (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v1»)])
            (App Opapp [Var (Short «sexp_to_app_list»); Var (Short «v2»)])
            (Con (SOME (Short «Append»))
               [App Opapp [Var (Short «sexp_to_app_list»); Var (Short «v2»)];
                Con (SOME (Short «Append»))
                  [Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Lit (StrLit « »); Con (SOME (Short «[]»)) []]];
                   App Opapp [Var (Short «sexps_to_app_list»); Var (Short «v1»)]]]))])] «sexps_to_app_list» -/
def sexps_to_app_list_v : v :=
  Recclosure (merge_env SexpProg_env_29 (merge_env SexpProg_env_17 (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env))))) [((mlit "sexp_to_app_list"), (mlit "v3"), ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Atom"))) [ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "List"))) [ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "make_str_safe")), ast.Var (Short (mlit "v1"))], ast.Con (some (Short (mlit "[]"))) []]]), (ast.Pcon (some (Short (mlit "Expr"))) [ast.Pvar (mlit "v2")], ast.Con (some (Short (mlit "Append"))) [ast.Con (some (Short (mlit "List"))) [ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.StrLit (mlit "(")), ast.Con (some (Short (mlit "[]"))) []]], ast.Con (some (Short (mlit "Append"))) [ast.App ast.Opapp [ast.Var (Short (mlit "sexps_to_app_list")), ast.Var (Short (mlit "v2"))], ast.Con (some (Short (mlit "List"))) [ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.StrLit (mlit ")")), ast.Con (some (Short (mlit "[]"))) []]]]])]), ((mlit "sexps_to_app_list"), (mlit "v3"), ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "List"))) [ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "null"))), ast.Var (Short (mlit "v1"))]) (ast.App ast.Opapp [ast.Var (Short (mlit "sexp_to_app_list")), ast.Var (Short (mlit "v2"))]) (ast.Con (some (Short (mlit "Append"))) [ast.App ast.Opapp [ast.Var (Short (mlit "sexp_to_app_list")), ast.Var (Short (mlit "v2"))], ast.Con (some (Short (mlit "Append"))) [ast.Con (some (Short (mlit "List"))) [ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.StrLit (mlit " ")), ast.Con (some (Short (mlit "[]"))) []]], ast.App ast.Opapp [ast.Var (Short (mlit "sexps_to_app_list")), ast.Var (Short (mlit "v1"))]]]))])] (mlit "sexps_to_app_list")
/- HOL4: SexpProg_env_30 =
  write «sexp_to_app_list» sexp_to_app_list_v (write «sexps_to_app_list» sexps_to_app_list_v SexpProg_env_29) -/
def SexpProg_env_30 : sem_env v :=
  write (mlit "sexp_to_app_list") sexp_to_app_list_v (write (mlit "sexps_to_app_list") sexps_to_app_list_v SexpProg_env_29)
/- HOL4: sexp2tree_v =
  Recclosure
    (merge_env SexpProg_env_30
       (merge_env SexpProg_env_17
          (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env)))))
    [(«sexp2tree»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «Atom»)) [Pvar «v1»],
          Con (SOME (Short «Str»)) [App Opapp [Var (Short «make_str_safe»); Var (Short «v1»)]]);
         (Pcon (SOME (Short «Expr»)) [Pvar «v2»],
          Con (SOME (Short «Trees»)) [App Opapp [Var (Short «sexp2trees»); Var (Short «v2»)]])]);
     («sexp2trees»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «sexp2tree»); Var (Short «v2»)];
             App Opapp [Var (Short «sexp2trees»); Var (Short «v1»)]])])] «sexp2tree» -/
def sexp2tree_v : v :=
  Recclosure (merge_env SexpProg_env_30 (merge_env SexpProg_env_17 (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env))))) [((mlit "sexp2tree"), (mlit "v3"), ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Atom"))) [ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Str"))) [ast.App ast.Opapp [ast.Var (Short (mlit "make_str_safe")), ast.Var (Short (mlit "v1"))]]), (ast.Pcon (some (Short (mlit "Expr"))) [ast.Pvar (mlit "v2")], ast.Con (some (Short (mlit "Trees"))) [ast.App ast.Opapp [ast.Var (Short (mlit "sexp2trees")), ast.Var (Short (mlit "v2"))]])]), ((mlit "sexp2trees"), (mlit "v3"), ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "[]"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "sexp2tree")), ast.Var (Short (mlit "v2"))], ast.App ast.Opapp [ast.Var (Short (mlit "sexp2trees")), ast.Var (Short (mlit "v1"))]])])] (mlit "sexp2tree")
/- HOL4: sexp2trees_v =
  Recclosure
    (merge_env SexpProg_env_30
       (merge_env SexpProg_env_17
          (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env)))))
    [(«sexp2tree»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «Atom»)) [Pvar «v1»],
          Con (SOME (Short «Str»)) [App Opapp [Var (Short «make_str_safe»); Var (Short «v1»)]]);
         (Pcon (SOME (Short «Expr»)) [Pvar «v2»],
          Con (SOME (Short «Trees»)) [App Opapp [Var (Short «sexp2trees»); Var (Short «v2»)]])]);
     («sexp2trees»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «sexp2tree»); Var (Short «v2»)];
             App Opapp [Var (Short «sexp2trees»); Var (Short «v1»)]])])] «sexp2trees» -/
def sexp2trees_v : v :=
  Recclosure (merge_env SexpProg_env_30 (merge_env SexpProg_env_17 (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env))))) [((mlit "sexp2tree"), (mlit "v3"), ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Atom"))) [ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Str"))) [ast.App ast.Opapp [ast.Var (Short (mlit "make_str_safe")), ast.Var (Short (mlit "v1"))]]), (ast.Pcon (some (Short (mlit "Expr"))) [ast.Pvar (mlit "v2")], ast.Con (some (Short (mlit "Trees"))) [ast.App ast.Opapp [ast.Var (Short (mlit "sexp2trees")), ast.Var (Short (mlit "v2"))]])]), ((mlit "sexp2trees"), (mlit "v3"), ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "[]"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "sexp2tree")), ast.Var (Short (mlit "v2"))], ast.App ast.Opapp [ast.Var (Short (mlit "sexp2trees")), ast.Var (Short (mlit "v1"))]])])] (mlit "sexp2trees")
/- HOL4: SexpProg_env_31 = write «sexp2tree» sexp2tree_v (write «sexp2trees» sexp2trees_v SexpProg_env_30) -/
def SexpProg_env_31 : sem_env v :=
  write (mlit "sexp2tree") sexp2tree_v (write (mlit "sexp2trees") sexp2trees_v SexpProg_env_30)
/- HOL4: str_tree_to_strs_v =
  Closure
    (merge_env empty_env
       (merge_env SexpProg_env_31
          (merge_env SexpProg_env_17
             (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env)))))) «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp
             [App Opapp [Var (Short «flatten»); Lit (StrLit «\n»)];
              App Opapp
                [App Opapp [App Opapp [Var (Short «smart_remove»); Lit (IntLit 0)]; Lit (IntLit 0)];
                 App Opapp [Var (Short «annotate»); App Opapp [Var (Short «v2pretty»); Var (Short «v2»)]]]];
           Con (SOME (Short «::»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []]])) -/
def str_tree_to_strs_v : v :=
  Closure (merge_env empty_env (merge_env SexpProg_env_31 (merge_env SexpProg_env_17 (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env)))))) (mlit "v1") (ast.Fun (mlit "v2") (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "flatten")), ast.Lit (ast.StrLit (mlit "\n"))], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "smart_remove")), ast.Lit (ast.IntLit 0)], ast.Lit (ast.IntLit 0)], ast.App ast.Opapp [ast.Var (Short (mlit "annotate")), ast.App ast.Opapp [ast.Var (Short (mlit "v2pretty")), ast.Var (Short (mlit "v2"))]]]], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v1")), ast.Con (some (Short (mlit "[]"))) []]]))
/- HOL4: SexpProg_env_32 = write «str_tree_to_strings» str_tree_to_strs_v empty_env -/
def SexpProg_env_32 : sem_env v :=
  write (mlit "str_tree_to_strings") str_tree_to_strs_v empty_env
/- HOL4: sexp_to_string_v =
  Closure
    (merge_env SexpProg_env_32
       (merge_env SexpProg_env_31
          (merge_env SexpProg_env_17
             (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env)))))) «v1»
    (App Strcat [App Opapp [Var (Short «append»); App Opapp [Var (Short «sexp_to_app_list»); Var (Short «v1»)]]]) -/
def sexp_to_string_v : v :=
  Closure (merge_env SexpProg_env_32 (merge_env SexpProg_env_31 (merge_env SexpProg_env_17 (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env)))))) (mlit "v1") (ast.App ast.Strcat [ast.App ast.Opapp [ast.Var (Short (mlit "append")), ast.App ast.Opapp [ast.Var (Short (mlit "sexp_to_app_list")), ast.Var (Short (mlit "v1"))]]])
/- HOL4: SexpProg_env_33 = write «toString» sexp_to_string_v SexpProg_env_32 -/
def SexpProg_env_33 : sem_env v :=
  write (mlit "toString") sexp_to_string_v SexpProg_env_32
/- HOL4: sexp_to_pretty_string_v =
  Closure
    (merge_env SexpProg_env_33
       (merge_env SexpProg_env_31
          (merge_env SexpProg_env_17
             (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env)))))) «v1»
    (App Strcat
       [App Opapp
          [App Opapp [Var (Short «str_tree_to_strings»); Lit (StrLit «\n»)];
           App Opapp [Var (Short «sexp2tree»); Var (Short «v1»)]]]) -/
def sexp_to_pretty_string_v : v :=
  Closure (merge_env SexpProg_env_33 (merge_env SexpProg_env_31 (merge_env SexpProg_env_17 (merge_env SexpProg_env_14 (merge_env SexpProg_env_2 (merge_env TextIOProg_env_76 init_env)))))) (mlit "v1") (ast.App ast.Strcat [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "str_tree_to_strings")), ast.Lit (ast.StrLit (mlit "\n"))], ast.App ast.Opapp [ast.Var (Short (mlit "sexp2tree")), ast.Var (Short (mlit "v1"))]]])
/- HOL4: SexpProg_env_34 = write «toPrettyString» sexp_to_pretty_string_v SexpProg_env_33 -/
def SexpProg_env_34 : sem_env v :=
  write (mlit "toPrettyString") sexp_to_pretty_string_v SexpProg_env_33
/- HOL4: SexpProg_env_35 = merge_env SexpProg_env_34 SexpProg_env_17 -/
def SexpProg_env_35 : sem_env v :=
  merge_env SexpProg_env_34 SexpProg_env_17
/- HOL4: SexpProg_env_36 = merge_env SexpProg_env_35 SexpProg_env_2 -/
def SexpProg_env_36 : sem_env v :=
  merge_env SexpProg_env_35 SexpProg_env_2
/- HOL4: SexpProg_env_37 = write_mod «Sexp» SexpProg_env_36 TextIOProg_env_76 -/
def SexpProg_env_37 : sem_env v :=
  write_mod (mlit "Sexp") SexpProg_env_36 TextIOProg_env_76
/- HOL4: ∀ffi po.
    SexpProg_st (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 17; next_exn_stamp := 9; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def SexpProg_st (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 17, next_exn_stamp := 9, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    SexpProg_st_0 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 18; next_exn_stamp := 9; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def SexpProg_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 18, next_exn_stamp := 9, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    SexpProg_st_1 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 19; next_exn_stamp := 9; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def SexpProg_st_1 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 19, next_exn_stamp := 9, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    SexpProg_st_2 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 20; next_exn_stamp := 9; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def SexpProg_st_2 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 20, next_exn_stamp := 9, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

private structure TemporaryCode where
  temp_str_tree_to_strs_code : ast.exp
  temp_sexp_to_string_code : ast.exp
  temp_sexp_to_pretty_string_code : ast.exp
  temp_read_string_code : ast.exp
  temp_parse_code : ast.exp
  temp_make_str_safe_code : ast.exp
  temp_lex_code : ast.exp
  temp_is_safe_char_code : ast.exp
  temp_fromstring_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: SexpProg$@temp____str_tree_to_strs_code____ : exp -/
def temp_str_tree_to_strs_code : ast.exp := temporaryCode.temp_str_tree_to_strs_code
/- HOL4: SexpProg$@temp____sexp_to_string_code____ : exp -/
def temp_sexp_to_string_code : ast.exp := temporaryCode.temp_sexp_to_string_code
/- HOL4: SexpProg$@temp____sexp_to_pretty_string_code____ : exp -/
def temp_sexp_to_pretty_string_code : ast.exp := temporaryCode.temp_sexp_to_pretty_string_code
/- HOL4: SexpProg$@temp____read_string_code____ : exp -/
def temp_read_string_code : ast.exp := temporaryCode.temp_read_string_code
/- HOL4: SexpProg$@temp____parse_code____ : exp -/
def temp_parse_code : ast.exp := temporaryCode.temp_parse_code
/- HOL4: SexpProg$@temp____make_str_safe_code____ : exp -/
def temp_make_str_safe_code : ast.exp := temporaryCode.temp_make_str_safe_code
/- HOL4: SexpProg$@temp____lex_code____ : exp -/
def temp_lex_code : ast.exp := temporaryCode.temp_lex_code
/- HOL4: SexpProg$@temp____is_safe_char_code____ : exp -/
def temp_is_safe_char_code : ast.exp := temporaryCode.temp_is_safe_char_code
/- HOL4: SexpProg$@temp____fromstring_code____ : exp -/
def temp_fromstring_code : ast.exp := temporaryCode.temp_fromstring_code

section Specifications
open cfHeapsBase set_sep fsFFI fsFFIProps TextIOProof mlbasicsProg

/- HOL4: Definition read_string_aux_imp_post_def:
  read_string_aux_imp_post s acc fs is fd =
    (case read_string_aux s acc of
     | INL (msg, rest) =>
         POSTe exn. SEP_EXISTS k.
           [HOL4 proof text removed]
           &(Fail_exn msg exn)
     | INR (slit, rest) =>
         POSTv slitv. SEP_EXISTS k.
           [HOL4 proof text removed]
           [HOL4 proof text removed]
           &(STRING_TYPE slit slitv)) -/
def read_string_aux_imp_post (s acc : List char) (fs : IO_fs) (is : v) (fd : Nat) : res → hprop :=
  match read_string_aux s acc with
  | .inl (msg, rest) =>
    POSTe fun exn => SEP_EXISTS fun k =>
      STAR (INSTREAM_STR fd is rest (forwardFD fs fd k)) (cond (Fail_exn msg exn))
  | .inr (slit, rest) =>
    POSTv fun slitv => SEP_EXISTS fun k =>
      STAR (STAR (STDIO (forwardFD fs fd k)) (INSTREAM_STR fd is rest (forwardFD fs fd k)))
        (cond (STRING_TYPE slit slitv))

/- HOL4: Definition lex_aux_imp_post_def:
  lex_aux_imp_post depth s acc fs is fd =
    (case lex_aux depth s acc of
     | INL (msg, rest) =>
         POSTe exn. SEP_EXISTS k.
           [HOL4 proof text removed]
           &(Fail_exn msg exn)
     | INR (toks, rest) =>
         POSTv tokvs. SEP_EXISTS k.
           [HOL4 proof text removed]
           [HOL4 proof text removed]
           &(LIST_TYPE MLSEXP_TOKEN_TYPE toks tokvs)) -/
def lex_aux_imp_post (depth : Nat) (s : List char) (acc : List token) (fs : IO_fs) (is : v) (fd : Nat) :
    res → hprop :=
  match lex_aux depth s acc with
  | .inl (msg, rest) =>
    POSTe fun exn => SEP_EXISTS fun k =>
      STAR (INSTREAM_STR fd is rest (forwardFD fs fd k)) (cond (Fail_exn msg exn))
  | .inr (toks, rest) =>
    POSTv fun tokvs => SEP_EXISTS fun k =>
      STAR (STAR (STDIO (forwardFD fs fd k)) (INSTREAM_STR fd is rest (forwardFD fs fd k)))
        (cond (LIST_TYPE MLSEXP_TOKEN_TYPE toks tokvs))

end Specifications

end SexpProg

namespace Aux.M7PartC
open HOL SexpProg mlsexp mlstring ast «namespace» semanticPrimitives ml_prog
open ml_translator hiding Eq And
variable {env : sem_env v} {e f g : exp} {x y : pretty}

theorem bindEval {U P : v → Prop} {n : mlstring} (h : Eval env e U)
    (k : ∀ u, U u → Eval (write n u env) f P) : Eval env (Let (some n) e f) P :=
  Eval_Let (fun _ : Unit => U) (fun _ : Unit => P) id _ _ _ _ () ⟨h,k⟩

theorem ppParenthesis (h : getName env.c (mlit "Parenthesis") =
    some (1,TypeStamp (mlit "Parenthesis") 19 0)) (hx : Eval env e (MLSEXP_PRETTY_TYPE x)) :
    Eval env (Con (some (Short (mlit "Parenthesis"))) [e]) (MLSEXP_PRETTY_TYPE (.Parenthesis x)) := by
  refine Eval_Con env _ (Short (mlit "Parenthesis")) [(MLSEXP_PRETTY_TYPE x,e)] _
    ⟨(lookup _ _).trans h, ⟨hx,trivial⟩,?_⟩
  rintro (_ | ⟨u, _ | _⟩) hu <;> simp [LIST_REL] at hu
  exact ⟨u,rfl,hu⟩

theorem ppString {t : mlstring} (h : getName env.c (mlit "String") =
    some (1,TypeStamp (mlit "String") 19 1)) (hx : Eval env e (STRING_TYPE t)) :
    Eval env (Con (some (Short (mlit "String"))) [e]) (MLSEXP_PRETTY_TYPE (.String t)) := by
  refine Eval_Con env _ (Short (mlit "String")) [(STRING_TYPE t,e)] _
    ⟨(lookup _ _).trans h, ⟨hx,trivial⟩,?_⟩
  rintro (_ | ⟨u, _ | _⟩) hu <;> simp [LIST_REL] at hu
  exact ⟨u,rfl,hu⟩

theorem ppAppend {b : Prop} (h : getName env.c (mlit "Append_1") =
    some (3,TypeStamp (mlit "Append_1") 19 2)) (hx : Eval env e (MLSEXP_PRETTY_TYPE x))
    (hb : Eval env f (BOOL b)) (hy : Eval env g (MLSEXP_PRETTY_TYPE y)) :
    Eval env (Con (some (Short (mlit "Append_1"))) [e,f,g]) (MLSEXP_PRETTY_TYPE (.Append x b y)) := by
  refine Eval_Con env _ (Short (mlit "Append_1"))
    [(MLSEXP_PRETTY_TYPE x,e),(BOOL b,f),(MLSEXP_PRETTY_TYPE y,g)] _
    ⟨(lookup _ _).trans h, ⟨hx,hb,hy,trivial⟩,?_⟩
  rintro (_ | ⟨u, _ | ⟨w, _ | ⟨t, _ | _⟩⟩⟩) hu <;> simp [LIST_REL] at hu
  exact ⟨u,w,t,rfl,hu⟩

theorem ppSize {k : Nat} (h : getName env.c (mlit "Size") = some (2,TypeStamp (mlit "Size") 19 3))
    (hk : Eval env e (NUM k)) (hx : Eval env f (MLSEXP_PRETTY_TYPE x)) :
    Eval env (Con (some (Short (mlit "Size"))) [e,f]) (MLSEXP_PRETTY_TYPE (.Size k x)) :=
  conTwo h hk hx (fun u t hu ht => ⟨u,t,rfl,hu,ht⟩)

theorem recL {k j n m : mlstring} {U P : v → Prop}
    (hne : findName k [(j,())] = none)
    (h : ∀ w, U w → Eval (write n w
      (build_rec_env [(k,n,e),(j,m,f)] env env.v |> fun vs => {env with v := vs})) e P) :
    AppReturns U (Recclosure env [(k,n,e),(j,m,f)] k) P := by
  have ne : k ≠ j := by intro he; subst j; simp [findName] at hne
  rw [AppReturns_thm]
  intro w hw
  refine ⟨write n w {env with v := build_rec_env [(k,n,e),(j,m,f)] env env.v},
    e, ?_, fun rs po => ?_⟩
  · simp [do_opapp, ALL_DISTINCT, MAP, find_recfun, ne, write]
  · obtain ⟨y,a,p,h₁,h₂⟩ := h w hw rs po
    exact ⟨a,p,y,h₁,h₂⟩

theorem recR {k j n m : mlstring} {U P : v → Prop}
    (hne : findName k [(j,())] = none)
    (h : ∀ w, U w → Eval (write m w
      (build_rec_env [(k,n,e),(j,m,f)] env env.v |> fun vs => {env with v := vs})) f P) :
    AppReturns U (Recclosure env [(k,n,e),(j,m,f)] j) P := by
  have ne : k ≠ j := by intro he; subst j; simp [findName] at hne
  rw [AppReturns_thm]
  intro w hw
  refine ⟨write m w {env with v := build_rec_env [(k,n,e),(j,m,f)] env env.v},
    f, ?_, fun rs po => ?_⟩
  · simp [do_opapp, ALL_DISTINCT, MAP, find_recfun, ne, write]
  · obtain ⟨y,a,p,h₁,h₂⟩ := h w hw rs po
    exact ⟨a,p,y,h₁,h₂⟩

theorem treeList (xs : List str_tree) :
    SexpProg.Aux.STR_TREE_TYPE_list xs = LIST_TYPE STR_TREE_TYPE xs := by
  induction xs <;> funext w <;> simp [SexpProg.Aux.STR_TREE_TYPE_list, LIST_TYPE, *]

mutual
theorem prettyOne (hn : Arrow (LIST_TYPE MLSEXP_PRETTY_TYPE) MLSEXP_PRETTY_TYPE newlines newlines_v) (p : str_tree) :
    AppReturns (STR_TREE_TYPE p) v2pretty_v (MLSEXP_PRETTY_TYPE (v2pretty p)) := by
  apply recL rfl
  intro t ht
  cases p with
  | Str s =>
    obtain ⟨z,rfl,hz⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact ppString rfl (variableEval hz rfl)
  | Trees xs =>
    obtain ⟨z,rfl,hz⟩ := ht
    rw [treeList] at hz
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact ppParenthesis rfl (call (hn _) rfl
      (call (prettyMany hn xs) rfl (variableEval hz rfl)))
  | GrabLine x =>
    obtain ⟨z,rfl,hz⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact ppSize rfl (Eval_Val_NUM _ 100000) (call (prettyOne hn x) rfl (variableEval hz rfl))
termination_by sizeOf p

theorem prettyMany (hn : Arrow (LIST_TYPE MLSEXP_PRETTY_TYPE) MLSEXP_PRETTY_TYPE newlines newlines_v) (xs : List str_tree) :
    AppReturns (LIST_TYPE STR_TREE_TYPE xs) vs2pretty_v (LIST_TYPE MLSEXP_PRETTY_TYPE (vs2pretty xs)) := by
  apply recR rfl
  intro t ht
  cases xs with
  | nil =>
    rw [LIST_TYPE] at ht
    subst t
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact nilEval _ rfl
  | cons x xs =>
    obtain ⟨u,w,rfl,hx,hw⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact consEval rfl (call (prettyOne hn x) rfl (variableEval hx rfl))
      (call (prettyMany hn xs) rfl (variableEval hw rfl))
termination_by sizeOf xs
end

theorem sexpList (xs : List sexp) :
    SexpProg.Aux.SEXP_TYPE_list xs = LIST_TYPE SEXP_TYPE xs := by
  induction xs <;> funext w <;> simp [SexpProg.Aux.SEXP_TYPE_list, LIST_TYPE, *]

theorem singleCon {U P : v → Prop} {n : mlstring} {s : stamp}
    (h : getName env.c n = some (1,s)) (hu : Eval env e U)
    (hp : ∀ u, U u → P (Conv (some s) [u])) : Eval env (Con (some (Short n)) [e]) P := by
  refine Eval_Con env _ (Short n) [(U,e)] _ ⟨(lookup _ _).trans h, ⟨hu,trivial⟩,?_⟩
  rintro (_ | ⟨u, _ | _⟩) hw <;> simp [LIST_REL] at hw
  exact hp _ hw

mutual
theorem treeOne (hs : Arrow STRING_TYPE STRING_TYPE make_str_safe make_str_safe_v) (p : sexp) :
    AppReturns (SEXP_TYPE p) sexp2tree_v (STR_TREE_TYPE (sexp2tree p)) := by
  apply recL rfl
  intro t ht
  cases p with
  | Atom s =>
    obtain ⟨z,rfl,hz⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact singleCon rfl (call (hs s) rfl (variableEval hz rfl)) (fun u hu => ⟨u,rfl,hu⟩)
  | Expr xs =>
    obtain ⟨z,rfl,hz⟩ := ht
    rw [sexpList] at hz
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact singleCon rfl (call (treeMany hs xs) rfl (variableEval hz rfl))
      (fun u hu => ⟨u,rfl,by rw [treeList]; exact hu⟩)
termination_by sizeOf p

theorem treeMany (hs : Arrow STRING_TYPE STRING_TYPE make_str_safe make_str_safe_v) (xs : List sexp) :
    AppReturns (LIST_TYPE SEXP_TYPE xs) sexp2trees_v (LIST_TYPE STR_TREE_TYPE (sexp2trees xs)) := by
  apply recR rfl
  intro t ht
  cases xs with
  | nil =>
    rw [LIST_TYPE] at ht
    subst t
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact nilEval _ rfl
  | cons x xs =>
    obtain ⟨u,w,rfl,hx,hw⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact consEval rfl (call (treeOne hs x) rfl (variableEval hx rfl))
      (call (treeMany hs xs) rfl (variableEval hw rfl))
termination_by sizeOf xs
end

open std_prelude (APP_LIST_TYPE)

theorem listPart {xs : List mlstring}
    (h : getName env.c (mlit "List") = some (1,TypeStamp (mlit "List") 5 0))
    (hx : Eval env e (LIST_TYPE STRING_TYPE xs)) :
    Eval env (Con (some (Short (mlit "List"))) [e]) (APP_LIST_TYPE STRING_TYPE (.List xs)) :=
  singleCon h hx (fun u hu => ⟨u,rfl,hu⟩)

theorem joinParts {l r : misc.app_list mlstring}
    (h : getName env.c (mlit "Append") = some (2,TypeStamp (mlit "Append") 5 1))
    (hl : Eval env e (APP_LIST_TYPE STRING_TYPE l)) (hr : Eval env f (APP_LIST_TYPE STRING_TYPE r)) :
    Eval env (Con (some (Short (mlit "Append"))) [e,f]) (APP_LIST_TYPE STRING_TYPE (.Append l r)) :=
  conTwo h hl hr (fun u t hu ht => ⟨u,t,rfl,hu,ht⟩)

theorem nullSexp : Arrow (LIST_TYPE SEXP_TYPE) BOOL HOL.NULL ListProg.null_v := by
  apply closure
  intro xs u hu
  cases xs with
  | nil =>
    rw [LIST_TYPE] at hu
    subst u
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [show HOL.NULL ([] : List sexp) = True by simp [HOL.NULL]]
    exact Eval_Val_BOOL_T _
  | cons x xs =>
    obtain ⟨v₁,v₂,rfl,_,_⟩ := hu
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [show HOL.NULL (x :: xs) = False by simp [HOL.NULL]]
    exact Eval_Val_BOOL_F _

mutual
theorem partsOne (hs : Arrow STRING_TYPE STRING_TYPE make_str_safe make_str_safe_v) (p : sexp) :
    AppReturns (SEXP_TYPE p) sexp_to_app_list_v (APP_LIST_TYPE STRING_TYPE (sexp_to_app_list p)) := by
  apply recL rfl
  intro t ht
  cases p with
  | Atom s =>
    obtain ⟨z,rfl,hz⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact listPart rfl (consEval rfl (call (hs s) rfl (variableEval hz rfl)) (nilEval _ rfl))
  | Expr xs =>
    obtain ⟨z,rfl,hz⟩ := ht
    rw [sexpList] at hz
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [sexp_to_app_list]
    exact joinParts rfl (listPart rfl (consEval rfl (Eval_Val_STRING _ _) (nilEval _ rfl)))
      (joinParts rfl (call (partsMany hs xs) rfl (variableEval hz rfl))
        (listPart rfl (consEval rfl (Eval_Val_STRING _ _) (nilEval _ rfl))))
termination_by sizeOf p

theorem partsMany (hs : Arrow STRING_TYPE STRING_TYPE make_str_safe make_str_safe_v) (xs : List sexp) :
    AppReturns (LIST_TYPE SEXP_TYPE xs) sexps_to_app_list_v
      (APP_LIST_TYPE STRING_TYPE (sexps_to_app_list xs)) := by
  apply recR rfl
  intro t ht
  cases xs with
  | nil =>
    rw [LIST_TYPE] at ht
    subst t
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact listPart rfl (nilEval _ rfl)
  | cons x xs =>
    obtain ⟨u,w,rfl,hx,hw⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [sexps_to_app_list]
    refine branch (applyArg (moduleEval nullSexp rfl) (variableEval hw rfl)) ?_ ?_
    · intro _; exact call (partsOne hs x) rfl (variableEval hx rfl)
    · intro _
      exact joinParts rfl (call (partsOne hs x) rfl (variableEval hx rfl))
        (joinParts rfl (listPart rfl (consEval rfl (Eval_Val_STRING _ _) (nilEval _ rfl)))
          (call (partsMany hs xs) rfl (variableEval hw rfl)))
termination_by sizeOf xs
end

theorem appendStrings : Arrow (APP_LIST_TYPE STRING_TYPE) (LIST_TYPE STRING_TYPE)
    misc.append std_prelude.append_v := by
  have aux : Arrow (APP_LIST_TYPE STRING_TYPE) (Arrow (LIST_TYPE STRING_TYPE) (LIST_TYPE STRING_TYPE))
      misc.append_aux std_prelude.append_aux_v := by
    intro p
    induction p with
    | Nil =>
      apply recur
      intro t ht
      rw [APP_LIST_TYPE] at ht
      subst t
      apply Eval_Fun
      intro u xs hu
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      exact variableEval hu rfl
    | List l =>
      apply recur
      intro t ht
      obtain ⟨z,rfl,hz⟩ := ht
      apply Eval_Fun
      intro u xs hu
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      rw [misc.append_aux]
      exact Eval_ListAppend _ _ _ _ _ _ (variableEval hz rfl) (variableEval hu rfl)
    | Append l r il ir =>
      apply recur
      intro t ht
      obtain ⟨z,w,rfl,hz,hw⟩ := ht
      apply Eval_Fun
      intro u xs hu
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      rw [misc.append_aux]
      exact applyArg (call il rfl (variableEval hz rfl))
        (applyArg (call ir rfl (variableEval hw rfl)) (variableEval hu rfl))
  apply closure
  intro p t ht
  unfold misc.append
  exact applyArg (call (aux p) rfl (variableEval ht rfl)) (nilEval _ rfl)

theorem evalBoth {p q : Prop} (a : Eval env e (BOOL p)) (b : Eval env f (BOOL q)) :
    Eval env (Log Andalso e f) (BOOL (p ∧ q)) :=
  Eval_And _ _ _ True True _ _ ⟨fun _ => a,fun _ => b⟩ ⟨trivial,fun _ => trivial⟩

theorem evalEither {p q : Prop} (a : Eval env e (BOOL p)) (b : Eval env f (BOOL q)) :
    Eval env (Log Orelse e f) (BOOL (p ∨ q)) :=
  Eval_Or _ _ _ True True _ _ ⟨fun _ => a,fun _ => b⟩ ⟨trivial,fun _ => trivial⟩

theorem spaceTest {c : char} (hc : Eval env e (CHAR c)) :
    Eval env (Log Orelse (App (Test ast.Equal IntT) [App (FromTo CharT IntT) [e], Lit (IntLit 32)])
      (Log Andalso (App (Test (Compare Leq) IntT) [Lit (IntLit 9), App (FromTo CharT IntT) [e]])
        (App (Test (Compare Leq) IntT) [App (FromTo CharT IntT) [e], Lit (IntLit 13)]))) (BOOL (isSpace c)) :=
  evalEither (Eval_NUM_EQ _ _ _ _ 32 (Eval_Ord _ _ _ hc) (Eval_Val_NUM _ 32))
    (evalBoth (Eval_NUM_LESS_EQ _ _ _ 9 _ (Eval_Val_NUM _ 9) (Eval_Ord _ _ _ hc))
      (Eval_NUM_LESS_EQ _ _ _ _ 13 (Eval_Ord _ _ _ hc) (Eval_Val_NUM _ 13)))

theorem spaceArrow : Arrow CHAR BOOL isSpace CharProg.isspace_v := by
  apply closure
  intro c t ht
  exact spaceTest (variableEval ht rfl)

theorem revArrow {α : Type} (A : α → v → Prop) :
    Arrow (LIST_TYPE A) (LIST_TYPE A) HOL.REVERSE ListProg.reverse_v := by
  have aux : Arrow (LIST_TYPE A) (Arrow (LIST_TYPE A) (LIST_TYPE A))
      (fun xs ys => xs.reverse ++ ys) ListProg.rev_v := by
    intro xs
    induction xs with
    | nil =>
      apply recur
      intro t ht
      rw [LIST_TYPE] at ht
      subst t
      apply Eval_Fun
      intro u ys hu
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      exact variableEval hu rfl
    | cons x xs ih =>
      apply recur
      intro t ht
      obtain ⟨z,w,rfl,hz,hw⟩ := ht
      apply Eval_Fun
      intro u ys hu
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
      exact applyArg (call ih rfl (variableEval hw rfl))
        (consEval rfl (variableEval hz rfl) (variableEval hu rfl))
  apply closure
  intro xs t ht
  change Eval _ _ (LIST_TYPE A xs.reverse)
  rw [← List.append_nil xs.reverse]
  exact applyArg (call (aux xs) rfl (variableEval ht rfl)) (nilEval A rfl)

theorem oneCon {n : mlstring} {s : stamp} {U P : v → Prop}
    (h : getName env.c n = some (1,s)) (hu : Eval env e U)
    (g : ∀ u, U u → P (Conv (some s) [u])) :
    Eval env (Con (some (Short n)) [e]) P := by
  refine Eval_Con env _ (Short n) [(U,e)] _ ⟨(lookup _ _).trans h,⟨hu,trivial⟩,?_⟩
  rintro (_ | ⟨u, _ | _⟩) hrel <;> simp [LIST_REL] at hrel
  exact g u hrel

theorem matchResult {U P : v → Prop} {ps : List (pat × exp)} (h : Eval env e U)
    (k : ∀ w, U w → (∀ rs, ready env rs w ps = true) ∧
      ∃ xs d, (∀ rs, selectCase env rs w ps = some (xs,d)) ∧ Eval (push env xs) d P) :
    Eval env (Mat e ps) P := by
  apply Aux.M5PartA.matEval h
  intro w hw st
  obtain ⟨ok,xs,d,sel,hb⟩ := k w hw
  exact ⟨ready_sound _ _ _ (ok _), _, _, hb, fun _ => selected _ _ _ (sel _)⟩

theorem flatChars : Arrow (LIST_TYPE (LIST_TYPE CHAR)) (LIST_TYPE CHAR) HOL.FLAT ListProg.flat_v := by
  intro xs
  induction xs with
  | nil =>
    apply recur
    intro t ht
    rw [LIST_TYPE] at ht
    subst t
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact nilEval CHAR rfl
  | cons x xs ih =>
    apply recur
    intro t ht
    obtain ⟨z,w,rfl,hz,hw⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [FLAT]
    exact Eval_ListAppend _ _ _ _ _ _ (variableEval hz rfl) (call ih rfl (variableEval hw rfl))

theorem mapChars : Arrow (Arrow CHAR (LIST_TYPE CHAR))
    (Arrow (LIST_TYPE CHAR) (LIST_TYPE (LIST_TYPE CHAR))) HOL.MAP ListProg.map_1_v := by
  intro f
  apply allArgs (W := fun xs => Arr (LIST_TYPE CHAR xs) (LIST_TYPE (LIST_TYPE CHAR) (MAP f xs)))
  intro xs
  induction xs with
  | nil =>
    apply recur
    intro t ht
    apply funStep
    intro w hw
    rw [LIST_TYPE] at hw
    subst w
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact nilEval _ rfl
  | cons x xs ih =>
    apply recur
    intro t ht
    apply funStep
    intro w hw
    obtain ⟨z,u,rfl,hz,hu⟩ := hw
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    refine bindEval (call (ht x) rfl (variableEval hz rfl)) ?_
    intro y hy
    exact consEval rfl (variableEval hy rfl)
      (appStep (call ih rfl (variableEval ht rfl)) (variableEval hu rfl))

theorem escapeSeq : Arrow CHAR (std_prelude.OPTION_TYPE STRING_TYPE)
    char_escape_seq StringProg.char_escape_seq_v := by
  apply closure
  intro c t ht
  unfold char_escape_seq
  repeat' first
    | refine branch (Eval_char_eq _ _ _ c _ (variableEval ht rfl) (Eval_Val_CHAR _ _)) ?_ ?_ <;> intro _
    | exact oneCon rfl (Eval_Val_STRING _ _) (fun z hz => ⟨z,rfl,hz⟩)
    | exact conZero rfl rfl

theorem escapedChar : Arrow CHAR (LIST_TYPE CHAR) char_escaped StringProg.char_escaped_v := by
  apply closure
  intro c t ht
  unfold char_escaped
  refine matchResult (call (escapeSeq c) rfl (variableEval ht rfl)) ?_
  intro w hw
  cases he : char_escape_seq c with
  | none =>
    rw [he, std_prelude.OPTION_TYPE] at hw
    subst w
    refine ⟨fun _ => rfl,_,_,fun _ => rfl,?_⟩
    exact consEval rfl (variableEval ht rfl) (nilEval CHAR rfl)
  | some s =>
    rw [he] at hw
    obtain ⟨z,rfl,hz⟩ := hw
    refine ⟨fun _ => rfl,_,_,fun _ => rfl,?_⟩
    exact Eval_explode s _ _ () (variableEval hz rfl)

theorem escapeString : Arrow STRING_TYPE STRING_TYPE escape_str StringProg.escape_str_v := by
  apply closure
  intro s t ht
  unfold escape_str
  refine Eval_implode _ _ _ (Eval_ListAppend _ _ _ _ _ _ (Eval_ListAppend _ _ _ _ _ _ ?_ ?_) ?_)
  · exact consEval rfl (Eval_Val_CHAR _ (CHR 34)) (nilEval CHAR rfl)
  · exact applyArg (moduleEval flatChars rfl)
      (applyArg (applyArg (moduleEval mapChars rfl) (variableEval escapedChar rfl))
        (Eval_explode s _ _ () (variableEval ht rfl)))
  · exact consEval rfl (Eval_Val_CHAR _ (CHR 34)) (nilEval CHAR rfl)

end Aux.M7PartC

namespace SexpProg
open _root_.Aux.M7PartC
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open mlsexp TextIOProg
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {φ : Type}

/- HOL4: (LIST_TYPE MLSEXP_TOKEN_TYPE ⟶ LIST_TYPE SEXP_TYPE ⟶ LIST_TYPE (LIST_TYPE SEXP_TYPE) ⟶ LIST_TYPE SEXP_TYPE) parse_aux
  parse_aux_v -/
theorem parse_aux_v_thm :
    Arrow (LIST_TYPE MLSEXP_TOKEN_TYPE) (Arrow (LIST_TYPE SEXP_TYPE)
      (Arrow (LIST_TYPE (LIST_TYPE SEXP_TYPE)) (LIST_TYPE SEXP_TYPE))) parse_aux parse_aux_v := by
  intro ts
  induction ts with
  | nil =>
    apply recur
    intro t ht
    rw [LIST_TYPE] at ht
    subst t
    apply Eval_Fun
    intro u xs hu
    apply Eval_Fun
    intro w ys hw
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact variableEval hu rfl
  | cons tok ts ih =>
    apply recur
    intro t ht
    obtain ⟨i,j,rfl,hi,hj⟩ := ht
    apply Eval_Fun
    intro u xs hu
    apply Eval_Fun
    intro w ys hw
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    cases tok with
    | CLOSE =>
      rw [MLSEXP_TOKEN_TYPE] at hi
      subst i
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      rw [parse_aux]
      exact applyArg (applyArg (call ih rfl (variableEval hj rfl)) (nilEval _ rfl))
        (consEval rfl (variableEval hu rfl) (variableEval hw rfl))
    | OPEN =>
      rw [MLSEXP_TOKEN_TYPE] at hi
      subst i
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      cases ys with
      | nil =>
        rw [LIST_TYPE] at hw
        subst w
        refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
        rw [parse_aux]
        exact applyArg (applyArg (call ih rfl (variableEval hj rfl)) (variableEval hu rfl))
          (variableEval (show LIST_TYPE (LIST_TYPE SEXP_TYPE) [] _ from rfl) rfl)
      | cons y ys =>
        obtain ⟨m,n,rfl,hm,hn⟩ := hw
        refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
        rw [parse_aux]
        exact applyArg (applyArg (call ih rfl (variableEval hj rfl))
          (consEval rfl (oneCon rfl (variableEval hu rfl)
            (fun z hz => ⟨z,rfl,by rw [sexpList]; exact hz⟩)) (variableEval hm rfl)))
          (variableEval hn rfl)
    | SYMBOL str =>
      obtain ⟨z,rfl,hz⟩ := hi
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      rw [parse_aux]
      exact applyArg (applyArg (call ih rfl (variableEval hj rfl))
        (consEval rfl (oneCon rfl (variableEval hz rfl) (fun t h => ⟨t,rfl,h⟩))
          (variableEval hu rfl))) (variableEval hw rfl)

/- HOL4: (LIST_TYPE CHAR ⟶ LIST_TYPE CHAR ⟶
 SUM_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE CHAR)) (PAIR_TYPE STRING_TYPE (LIST_TYPE CHAR))) read_string_aux
  read_string_aux_v -/
theorem read_string_aux_v_thm :
    Arrow (LIST_TYPE CHAR) (Arrow (LIST_TYPE CHAR)
      (std_prelude.SUM_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE CHAR)) (PAIR_TYPE STRING_TYPE (LIST_TYPE CHAR))))
      read_string_aux read_string_aux_v := by
  intro xs
  induction xs using (_root_.measure (fun l : List char => l.length)).wf.induction with
  | h xs ih =>
    apply recur
    intro t ht
    apply Eval_Fun
    intro u acc hu
    cases xs with
    | nil =>
      rw [LIST_TYPE] at ht
      subst t
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      rw [read_string_aux]
      exact oneCon rfl (pairEval (Eval_Val_STRING _ _) (nilEval CHAR rfl)) (fun y hy => ⟨y,rfl,hy⟩)
    | cons c cs =>
      obtain ⟨z,w,rfl,hz,hw⟩ := ht
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      rw [read_string_aux.eq_def]
      dsimp only
      have tail := ih cs (Nat.lt_succ_self _)
      refine branch (Eval_char_eq _ _ _ c _ (variableEval hz rfl) (Eval_Val_CHAR _ _)) ?_ ?_
      · intro _
        exact oneCon rfl (pairEval (Eval_implode _ _ _ (applyArg (moduleEval (revArrow CHAR) rfl)
          (variableEval hu rfl))) (variableEval hw rfl)) (fun y hy => ⟨y,rfl,hy⟩)
      intro _
      refine branch (Eval_char_eq _ _ _ c _ (variableEval hz rfl) (Eval_Val_CHAR _ _)) ?_ ?_
      · intro _
        cases cs with
        | nil =>
          have eq := hw
          rw [LIST_TYPE] at eq
          subst w
          refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
          dsimp only
          exact applyArg (call tail rfl (variableEval (show LIST_TYPE CHAR [] _ from rfl) rfl))
            (variableEval hu rfl)
        | cons d ds =>
          obtain ⟨m,n,rfl,hm,hn⟩ := hw
          have rest := ih ds (Nat.lt_succ_of_lt (Nat.lt_succ_self _))
          refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
          dsimp only
          repeat' first
            | refine branch (Eval_char_eq _ _ _ d _ (variableEval hm rfl) (Eval_Val_CHAR _ _)) ?_ ?_ <;> intro _
            | exact applyArg (call rest rfl (variableEval hn rfl))
                (consEval rfl (Eval_Val_CHAR _ _) (variableEval hu rfl))
            | exact oneCon rfl (pairEval (Eval_Val_STRING _ _) (variableEval hn rfl))
                (fun y hy => ⟨y,rfl,hy⟩)
      · intro _
        exact applyArg (call tail rfl (variableEval hw rfl))
          (consEval rfl (variableEval hz rfl) (variableEval hu rfl))

/- HOL4: (LIST_TYPE CHAR ⟶ SUM_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE CHAR)) (PAIR_TYPE STRING_TYPE (LIST_TYPE CHAR)))
  read_string read_string_v -/
theorem read_string_v_thm :
    Arrow (LIST_TYPE CHAR)
      (std_prelude.SUM_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE CHAR)) (PAIR_TYPE STRING_TYPE (LIST_TYPE CHAR)))
      read_string read_string_v := by
  apply closure
  intro xs t ht
  unfold read_string
  exact applyArg (call (read_string_aux_v_thm xs) rfl (variableEval ht rfl)) (nilEval CHAR rfl)

/- HOL4: (LIST_TYPE CHAR ⟶ LIST_TYPE CHAR ⟶ PAIR_TYPE STRING_TYPE (LIST_TYPE CHAR)) read_symbol read_symbol_v -/
theorem read_symbol_v_thm :
    Arrow (LIST_TYPE CHAR) (Arrow (LIST_TYPE CHAR) (PAIR_TYPE STRING_TYPE (LIST_TYPE CHAR)))
      read_symbol read_symbol_v := by
  intro xs
  induction xs with
  | nil =>
    apply recur
    intro t ht
    rw [LIST_TYPE] at ht
    subst t
    apply Eval_Fun
    intro u ys hu
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [read_symbol]
    exact pairEval (Eval_implode _ _ _ (applyArg (moduleEval (revArrow CHAR) rfl)
      (variableEval hu rfl))) (nilEval CHAR rfl)
  | cons x xs ih =>
    apply recur
    intro t ht
    obtain ⟨z,w,rfl,hz,hw⟩ := ht
    apply Eval_Fun
    intro u ys hu
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [read_symbol]
    refine branch (evalEither (Eval_char_eq _ _ _ x _ (variableEval hz rfl) (Eval_Val_CHAR _ _))
      (spaceTest (variableEval hz rfl))) ?_ ?_
    · intro _
      exact pairEval (Eval_implode _ _ _ (applyArg (moduleEval (revArrow CHAR) rfl)
        (variableEval hu rfl))) (consEval rfl (variableEval hz rfl) (variableEval hw rfl))
    · intro _
      exact applyArg (call ih rfl (variableEval hw rfl))
        (consEval rfl (variableEval hz rfl) (variableEval hu rfl))

/- HOL4: lex_aux_ind -/
theorem lex_aux_ind_thm : lex_aux_ind := by
  intro P step d xs acc
  suffices ∀ n : Nat, ∀ (d : Nat) (xs : List char) (acc : List token),
      xs.length ≤ n → P d xs acc from this _ d xs acc (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro d xs acc h
    apply step
    intro c cs e
    subst xs
    simp at h
  | succ n ih =>
    intro d xs acc h
    apply step
    intro c cs e
    subst xs
    have lt : cs.length ≤ n := Nat.le_of_succ_le_succ h
    refine ⟨fun _ => ih _ _ _ lt, fun _ => ⟨fun _ => ih _ _ _ lt, fun _ => ?_⟩⟩
    refine ⟨fun _ k _ _ => ⟨ih _ _ _ lt, by omega⟩, fun _ => ?_⟩
    constructor
    · intro _ pair hp s rest eq _ _
      subst pair
      exact ih _ _ _ (Nat.le_trans (mlsexp.Aux.read_string_aux_le _ _ _ _ _ (Nat.le_refl _) hp) lt)
    · intro _ s rest eq _ _
      have le := mlsexp.Aux.read_symbol_le cs [c]
      rw [eq] at le
      exact ih _ _ _ (Nat.le_trans le lt)

/- HOL4: (NUM ⟶ LIST_TYPE CHAR ⟶ LIST_TYPE MLSEXP_TOKEN_TYPE ⟶
 SUM_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE CHAR)) (PAIR_TYPE (LIST_TYPE MLSEXP_TOKEN_TYPE) (LIST_TYPE CHAR))) lex_aux
  lex_aux_v -/
theorem lex_aux_v_thm :
    Arrow NUM (Arrow (LIST_TYPE CHAR) (Arrow (LIST_TYPE MLSEXP_TOKEN_TYPE)
      (std_prelude.SUM_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE CHAR))
        (PAIR_TYPE (LIST_TYPE MLSEXP_TOKEN_TYPE) (LIST_TYPE CHAR))))) lex_aux lex_aux_v := by
  apply arrow3
  intro d xs
  induction xs using (_root_.measure (fun l : List char => l.length)).wf.induction generalizing d with
  | h xs ih =>
    intro acc
    apply recur
    intro t hd
    apply funStep
    intro u hu
    apply funStep
    intro a ha
    cases xs with
    | nil =>
      rw [LIST_TYPE] at hu
      subst u
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      rw [lex_aux]
      refine branch (Eval_NUM_EQ _ _ _ d 0 (variableEval hd rfl) (Eval_Val_NUM _ 0)) ?_ ?_
      · intro _
        exact oneCon rfl (pairEval (variableEval ha rfl) (nilEval CHAR rfl)) (fun y hy => ⟨y,rfl,hy⟩)
      · intro _
        exact oneCon rfl (pairEval (Eval_Val_STRING _ _) (nilEval CHAR rfl)) (fun y hy => ⟨y,rfl,hy⟩)
    | cons c cs =>
      obtain ⟨z,w,rfl,hz,hw⟩ := hu
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      rw [lex_aux.eq_def]
      dsimp only
      have tail := ih cs (Nat.lt_succ_self _)
      refine branch (applyArg (moduleEval spaceArrow rfl) (variableEval hz rfl)) ?_ ?_
      · intro _
        exact appStep (appStep (call (tail d acc) rfl (variableEval hd rfl))
          (variableEval hw rfl)) (variableEval ha rfl)
      intro _
      refine branch (Eval_char_eq _ _ _ c _ (variableEval hz rfl) (Eval_Val_CHAR _ _)) ?_ ?_
      · intro _
        exact appStep (appStep (call (tail (d+1) (OPEN :: acc)) rfl
          (Eval_NUM_ADD _ _ _ d 1 (variableEval hd rfl) (Eval_Val_NUM _ 1))) (variableEval hw rfl))
          (consEval rfl (conZero rfl rfl) (variableEval ha rfl))
      intro _
      refine branch (Eval_char_eq _ _ _ c _ (variableEval hz rfl) (Eval_Val_CHAR _ _)) ?_ ?_
      · intro _
        refine branch (Eval_NUM_EQ _ _ _ d 0 (variableEval hd rfl) (Eval_Val_NUM _ 0)) ?_ ?_
        · intro _
          exact oneCon rfl (pairEval (Eval_Val_STRING _ _) (variableEval hw rfl)) (fun y hy => ⟨y,rfl,hy⟩)
        intro h
        refine branch (Eval_NUM_EQ _ _ _ d 1 (variableEval hd rfl) (Eval_Val_NUM _ 1)) ?_ ?_
        · intro _
          exact oneCon rfl (pairEval (consEval rfl (conZero (P := MLSEXP_TOKEN_TYPE CLOSE) rfl rfl) (variableEval ha rfl))
            (variableEval hw rfl)) (fun y hy => ⟨y,rfl,hy⟩)
        · intro _
          exact appStep (appStep (call (tail (d-1) (CLOSE :: acc)) rfl
            (Eval_NUM_SUB _ _ _ 1 d (variableEval hd rfl) (Eval_Val_NUM _ 1) (by unfold PRECONDITION; omega)))
            (variableEval hw rfl)) (consEval rfl (conZero rfl rfl) (variableEval ha rfl))
      intro _
      refine branch (Eval_char_eq _ _ _ c _ (variableEval hz rfl) (Eval_Val_CHAR _ _)) ?_ ?_
      · intro _
        refine matchResult (call (read_string_v_thm cs) rfl (variableEval hw rfl)) ?_
        intro i hi
        cases he : read_string cs with
        | inl p =>
          cases p
          rw [he] at hi
          obtain ⟨_,rfl,m,n,rfl,hm,hn⟩ := hi
          refine ⟨fun _ => rfl,_,_,fun _ => rfl,?_⟩
          refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
          exact oneCon rfl (pairEval (variableEval hm rfl) (variableEval hn rfl)) (fun y hy => ⟨y,rfl,hy⟩)
        | inr p =>
          obtain ⟨str,rest⟩ := p
          rw [he] at hi
          obtain ⟨_,rfl,m,n,rfl,hm,hn⟩ := hi
          refine ⟨fun _ => rfl,_,_,fun _ => rfl,?_⟩
          refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
          have le : rest.length ≤ cs.length := mlsexp.Aux.read_string_aux_le _ _ _ _ _ (Nat.le_refl _) he
          refine branch (Eval_NUM_EQ _ _ _ d 0 (variableEval hd rfl) (Eval_Val_NUM _ 0)) ?_ ?_
          · intro _
            exact oneCon rfl (pairEval (consEval rfl
              (oneCon rfl (variableEval hm rfl) (fun y hy => ⟨y,rfl,hy⟩))
              (nilEval MLSEXP_TOKEN_TYPE rfl)) (variableEval hn rfl)) (fun y hy => ⟨y,rfl,hy⟩)
          · intro _
            exact appStep (appStep (call (ih rest (Nat.lt_succ_of_le le) d (SYMBOL str :: acc))
              rfl (variableEval hd rfl)) (variableEval hn rfl))
              (consEval rfl (oneCon rfl (variableEval hm rfl) (fun y hy => ⟨y,rfl,hy⟩))
                (variableEval ha rfl))
      · intro _
        refine matchResult (applyArg (call (read_symbol_v_thm cs) rfl (variableEval hw rfl))
          (consEval rfl (variableEval hz rfl) (nilEval CHAR rfl))) ?_
        intro i hi
        obtain ⟨str,rest,he⟩ : ∃ s r, read_symbol cs [c] = (s,r) := ⟨_,_,rfl⟩
        rw [he] at hi ⊢
        obtain ⟨m,n,rfl,hm,hn⟩ := hi
        refine ⟨fun _ => rfl,_,_,fun _ => rfl,?_⟩
        have le := mlsexp.Aux.read_symbol_le cs [c]
        rw [he] at le
        refine branch (Eval_NUM_EQ _ _ _ d 0 (variableEval hd rfl) (Eval_Val_NUM _ 0)) ?_ ?_
        · intro _
          exact oneCon rfl (pairEval (consEval rfl
            (oneCon rfl (variableEval hm rfl) (fun y hy => ⟨y,rfl,hy⟩))
            (nilEval MLSEXP_TOKEN_TYPE rfl)) (variableEval hn rfl)) (fun y hy => ⟨y,rfl,hy⟩)
        · intro _
          exact appStep (appStep (call (ih rest (Nat.lt_succ_of_le le) d (SYMBOL str :: acc))
            rfl (variableEval hd rfl)) (variableEval hn rfl))
            (consEval rfl (oneCon rfl (variableEval hm rfl) (fun y hy => ⟨y,rfl,hy⟩))
              (variableEval ha rfl))

/- HOL4: (LIST_TYPE CHAR ⟶
 SUM_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE CHAR)) (PAIR_TYPE (LIST_TYPE MLSEXP_TOKEN_TYPE) (LIST_TYPE CHAR))) lex lex_v -/
theorem lex_v_thm :
    Arrow (LIST_TYPE CHAR)
      (std_prelude.SUM_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE CHAR))
        (PAIR_TYPE (LIST_TYPE MLSEXP_TOKEN_TYPE) (LIST_TYPE CHAR))) lex lex_v := by
  apply closure
  intro xs t ht
  unfold lex
  exact applyArg (applyArg (call (lex_aux_v_thm 0) rfl (Eval_Val_NUM _ 0))
    (variableEval ht rfl)) (nilEval MLSEXP_TOKEN_TYPE rfl)

/- HOL4: (LIST_TYPE CHAR ⟶ SUM_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE CHAR)) (PAIR_TYPE SEXP_TYPE (LIST_TYPE CHAR))) parse
  parse_v -/
theorem parse_v_thm :
    Arrow (LIST_TYPE CHAR)
      (std_prelude.SUM_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE CHAR)) (PAIR_TYPE SEXP_TYPE (LIST_TYPE CHAR)))
      parse parse_v := by
  apply closure
  intro xs t ht
  unfold parse
  refine matchResult (call (lex_v_thm xs) rfl (variableEval ht rfl)) ?_
  intro w hw
  cases he : lex xs with
  | inl p =>
    cases p
    rw [he] at hw
    obtain ⟨_,rfl,z,u,rfl,hz,hu⟩ := hw
    refine ⟨fun _ => rfl,_,_,fun _ => rfl,?_⟩
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact oneCon rfl (pairEval (variableEval hz rfl) (variableEval hu rfl)) (fun y hy => ⟨y,rfl,hy⟩)
  | inr p =>
    obtain ⟨ts,rest⟩ := p
    rw [he] at hw
    obtain ⟨_,rfl,z,u,rfl,hz,hu⟩ := hw
    refine ⟨fun _ => rfl,_,_,fun _ => rfl,?_⟩
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    refine matchResult (applyArg (applyArg (call (parse_aux_v_thm ts) rfl (variableEval hz rfl))
      (nilEval SEXP_TYPE rfl)) (nilEval (LIST_TYPE SEXP_TYPE) rfl)) ?_
    intro i hi
    dsimp only
    cases hp : parse_aux ts [] [] with
    | nil =>
      rw [hp,LIST_TYPE] at hi
      subst i
      refine ⟨fun _ => rfl,_,_,fun _ => rfl,?_⟩
      exact oneCon rfl (pairEval (Eval_Val_STRING _ _) (variableEval hu rfl)) (fun y hy => ⟨y,rfl,hy⟩)
    | cons a as =>
      rw [hp] at hi
      obtain ⟨m,n,rfl,hm,_⟩ := hi
      refine ⟨fun _ => rfl,_,_,fun _ => rfl,?_⟩
      exact oneCon rfl (pairEval (variableEval hm rfl) (variableEval hu rfl)) (fun y hy => ⟨y,rfl,hy⟩)

/- HOL4: (STRING_TYPE ⟶ OPTION_TYPE SEXP_TYPE) fromString fromstring_v -/
theorem fromstring_v_thm :
    Arrow STRING_TYPE (std_prelude.OPTION_TYPE SEXP_TYPE) fromString fromstring_v := by
  apply closure
  intro s t ht
  unfold fromString
  refine matchResult (call (parse_v_thm (explode s)) rfl
    (Eval_explode s _ _ () (variableEval ht rfl))) ?_
  intro w hw
  cases he : parse (explode s) with
  | inl p =>
    rw [he] at hw
    obtain ⟨z,rfl,_⟩ := hw
    refine ⟨fun _ => rfl,_,_,fun _ => rfl,?_⟩
    exact conZero rfl rfl
  | inr p =>
    cases p
    rw [he] at hw
    obtain ⟨_,rfl,z,u,rfl,hz,_⟩ := hw
    refine ⟨fun _ => rfl,_,_,fun _ => rfl,?_⟩
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact oneCon rfl (variableEval hz rfl) (fun y hy => ⟨y,rfl,hy⟩)

/- HOL4: (STRING_TYPE ⟶ MLSEXP_PRETTY_TYPE ⟶ LIST_TYPE STRING_TYPE ⟶ LIST_TYPE STRING_TYPE) flatten flatten_v -/
theorem flatten_v_thm :
    Arrow STRING_TYPE (Arrow MLSEXP_PRETTY_TYPE (Arrow (LIST_TYPE STRING_TYPE) (LIST_TYPE STRING_TYPE)))
      flatten flatten_v := by
  apply arrow3
  intro i p k
  induction p generalizing i k with
  | Parenthesis x ih =>
    apply recur
    intro u hi
    apply funStep
    intro t ht
    apply funStep
    intro w hk
    obtain ⟨z,rfl,hx⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [flatten]
    exact consEval rfl (Eval_Val_STRING _ _)
      (appStep (appStep (call (ih (concat [i,mlit "   "]) (mlit ")" :: k)) rfl
        (Eval_concat _ _ _ (consEval rfl (variableEval hi rfl)
          (consEval rfl (Eval_Val_STRING _ _) (nilEval STRING_TYPE rfl))))) (variableEval hx rfl))
        (consEval rfl (Eval_Val_STRING _ _) (variableEval hk rfl)))
  | String s =>
    apply recur
    intro u hi
    apply funStep
    intro t ht
    apply funStep
    intro w hk
    obtain ⟨z,rfl,hs⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [flatten]
    exact consEval rfl (variableEval hs rfl) (variableEval hk rfl)
  | Append x b y il ir =>
    apply recur
    intro u hi
    apply funStep
    intro t ht
    apply funStep
    intro w hk
    obtain ⟨z,o,r,rfl,hx,hb,hy⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [flatten]
    refine appStep (appStep (call (il i _) rfl (variableEval hi rfl)) (variableEval hx rfl))
      (consEval rfl ?_ (appStep (appStep (call (ir i k) rfl (variableEval hi rfl))
        (variableEval hy rfl)) (variableEval hk rfl)))
    exact branch (variableEval hb rfl) (fun _ => variableEval hi rfl)
      (fun _ => Eval_Val_STRING _ _)
  | Size n x ih =>
    apply recur
    intro u hi
    apply funStep
    intro t ht
    apply funStep
    intro w hk
    obtain ⟨z,o,rfl,hn,hx⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [flatten]
    exact appStep (appStep (call (ih i k) rfl (variableEval hi rfl)) (variableEval hx rfl))
      (variableEval hk rfl)

/- HOL4: (MLSEXP_PRETTY_TYPE ⟶ NUM) get_size get_size_v -/
theorem get_size_v_thm : Arrow MLSEXP_PRETTY_TYPE NUM get_size get_size_v := by
  intro p
  induction p with
  | Parenthesis x ih =>
    apply recur
    intro t ht
    obtain ⟨z,rfl,hx⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [get_size]
    exact Eval_NUM_ADD _ _ _ _ 2 (call ih rfl (variableEval hx rfl)) (Eval_Val_NUM _ 2)
  | String s =>
    apply recur
    intro t ht
    obtain ⟨z,rfl,hs⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [get_size]
    exact Eval_Val_NUM _ 0
  | Append x b y il ir =>
    apply recur
    intro t ht
    obtain ⟨z,o,r,rfl,hx,hb,hy⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [get_size]
    exact Eval_NUM_ADD _ _ _ _ 1 (Eval_NUM_ADD _ _ _ _ _
      (call il rfl (variableEval hx rfl)) (call ir rfl (variableEval hy rfl))) (Eval_Val_NUM _ 1)
  | Size n x ih =>
    apply recur
    intro t ht
    obtain ⟨z,o,rfl,hn,hx⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [get_size]
    exact variableEval hn rfl

/- HOL4: (MLSEXP_PRETTY_TYPE ⟶ NUM) get_next_size get_next_size_v -/
theorem get_next_size_v_thm : Arrow MLSEXP_PRETTY_TYPE NUM get_next_size get_next_size_v := by
  intro p
  induction p with
  | Parenthesis x ih =>
    apply recur
    intro t ht
    obtain ⟨z,rfl,hx⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [get_next_size]
    exact Eval_NUM_ADD _ _ _ _ 2 (call ih rfl (variableEval hx rfl)) (Eval_Val_NUM _ 2)
  | String s =>
    apply recur
    intro t ht
    obtain ⟨z,rfl,hs⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [get_next_size]
    exact Eval_Val_NUM _ 0
  | Append x b y il ir =>
    apply recur
    intro t ht
    obtain ⟨z,o,r,rfl,hx,hb,hy⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [get_next_size]
    exact call il rfl (variableEval hx rfl)
  | Size n x ih =>
    apply recur
    intro t ht
    obtain ⟨z,o,rfl,hn,hx⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [get_next_size]
    exact variableEval hn rfl

/- HOL4: (MLSEXP_PRETTY_TYPE ⟶ MLSEXP_PRETTY_TYPE) remove_all remove_all_v -/
theorem remove_all_v_thm : Arrow MLSEXP_PRETTY_TYPE MLSEXP_PRETTY_TYPE remove_all remove_all_v := by
  intro p
  induction p with
  | Parenthesis x ih =>
    apply recur
    intro t ht
    obtain ⟨z,rfl,hx⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [remove_all]
    exact ppParenthesis rfl (call ih rfl (variableEval hx rfl))
  | String s =>
    apply recur
    intro t ht
    obtain ⟨z,rfl,hs⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [remove_all]
    exact ppString rfl (variableEval hs rfl)
  | Append x b y il ir =>
    apply recur
    intro t ht
    obtain ⟨z,o,r,rfl,hx,hb,hy⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [remove_all]
    exact ppAppend rfl (call il rfl (variableEval hx rfl)) (Eval_Val_BOOL_F _)
      (call ir rfl (variableEval hy rfl))
  | Size n x ih =>
    apply recur
    intro t ht
    obtain ⟨z,o,rfl,hn,hx⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [remove_all]
    exact call ih rfl (variableEval hx rfl)

/- HOL4: (NUM ⟶ NUM ⟶ MLSEXP_PRETTY_TYPE ⟶ MLSEXP_PRETTY_TYPE) smart_remove smart_remove_v -/
theorem smart_remove_v_thm :
    Arrow NUM (Arrow NUM (Arrow MLSEXP_PRETTY_TYPE MLSEXP_PRETTY_TYPE)) smart_remove smart_remove_v := by
  apply arrow3
  intro i k p
  induction p generalizing i k with
  | Parenthesis x ih =>
    apply recur
    intro u hi
    apply funStep
    intro w hk
    apply funStep
    intro t ht
    obtain ⟨z,rfl,hx⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [smart_remove]
    exact ppParenthesis rfl (appStep (appStep (call (ih (i+1) (k+1)) rfl
      (Eval_NUM_ADD _ _ _ _ 1 (variableEval hi rfl) (Eval_Val_NUM _ 1)))
      (Eval_NUM_ADD _ _ _ _ 1 (variableEval hk rfl) (Eval_Val_NUM _ 1))) (variableEval hx rfl))
  | String s =>
    apply recur
    intro u hi
    apply funStep
    intro w hk
    apply funStep
    intro t ht
    obtain ⟨z,rfl,hs⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [smart_remove]
    exact ppString rfl (variableEval hs rfl)
  | Append x b y il ir =>
    apply recur
    intro u hi
    apply funStep
    intro w hk
    apply funStep
    intro t ht
    obtain ⟨z,o,r,rfl,hx,hb,hy⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [smart_remove]
    apply bindEval (call (get_size_v_thm x) rfl (variableEval hx rfl))
    intro m hm
    apply bindEval (call (get_next_size_v_thm y) rfl (variableEval hy rfl))
    intro n hn
    refine branch (Eval_NUM_LESS _ _ _ _ 50 (Eval_NUM_ADD _ _ _ _ _
      (Eval_NUM_ADD _ _ _ _ _ (variableEval hk rfl) (variableEval hm rfl)) (variableEval hn rfl))
      (Eval_Val_NUM _ 50)) ?_ ?_
    · intro _
      exact ppAppend rfl (appStep (appStep (call (il i k) rfl (variableEval hi rfl))
        (variableEval hk rfl)) (variableEval hx rfl)) (Eval_Val_BOOL_F _)
        (appStep (appStep (call (ir i (k + get_size x)) rfl (variableEval hi rfl))
          (Eval_NUM_ADD _ _ _ _ _ (variableEval hk rfl) (variableEval hm rfl))) (variableEval hy rfl))
    · intro _
      exact ppAppend rfl (appStep (appStep (call (il i k) rfl (variableEval hi rfl))
        (variableEval hk rfl)) (variableEval hx rfl)) (Eval_Val_BOOL_T _)
        (appStep (appStep (call (ir i i) rfl (variableEval hi rfl))
          (variableEval hi rfl)) (variableEval hy rfl))
  | Size n x ih =>
    apply recur
    intro u hi
    apply funStep
    intro w hk
    apply funStep
    intro t ht
    obtain ⟨z,o,rfl,hn,hx⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [smart_remove]
    refine branch (Eval_NUM_LESS _ _ _ _ 70
      (Eval_NUM_ADD _ _ _ _ _ (variableEval hk rfl) (variableEval hn rfl))
      (Eval_Val_NUM _ 70)) ?_ ?_
    · intro _; exact call (remove_all_v_thm x) rfl (variableEval hx rfl)
    · intro _
      exact appStep (appStep (call (ih i k) rfl (variableEval hi rfl)) (variableEval hk rfl))
        (variableEval hx rfl)

/- HOL4: (MLSEXP_PRETTY_TYPE ⟶ MLSEXP_PRETTY_TYPE) annotate annotate_v -/
theorem annotate_v_thm : Arrow MLSEXP_PRETTY_TYPE MLSEXP_PRETTY_TYPE annotate annotate_v := by
  intro p
  induction p with
  | Parenthesis x ih =>
    apply recur
    intro t ht
    obtain ⟨z,rfl,hx⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [annotate]
    apply bindEval (call ih rfl (variableEval hx rfl))
    intro u hu
    exact ppSize rfl (Eval_NUM_ADD _ _ _ _ 2 (call (get_size_v_thm _) rfl
      (variableEval hu rfl)) (Eval_Val_NUM _ 2)) (ppParenthesis rfl (variableEval hu rfl))
  | String s =>
    apply recur
    intro t ht
    obtain ⟨z,rfl,hs⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [annotate]
    exact ppSize rfl (Eval_strlen _ _ s (variableEval hs rfl)) (ppString rfl (variableEval hs rfl))
  | Append x b y il ir =>
    apply recur
    intro t ht
    obtain ⟨z,o,r,rfl,hx,hb,hy⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [annotate]
    apply bindEval (call il rfl (variableEval hx rfl))
    intro u hu
    apply bindEval (call ir rfl (variableEval hy rfl))
    intro w hw
    exact ppAppend rfl (variableEval hu rfl) (variableEval hb rfl) (variableEval hw rfl)
  | Size n x ih =>
    apply recur
    intro t ht
    obtain ⟨z,o,rfl,hn,hx⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [annotate]
    exact ppSize rfl (variableEval hn rfl) (call ih rfl (variableEval hx rfl))

/- HOL4: (LIST_TYPE MLSEXP_PRETTY_TYPE ⟶ MLSEXP_PRETTY_TYPE) newlines newlines_v -/
theorem newlines_v_thm : Arrow (LIST_TYPE MLSEXP_PRETTY_TYPE) MLSEXP_PRETTY_TYPE newlines newlines_v := by
  intro xs
  induction xs using newlines.induct with
  | case1 =>
    apply recur
    intro t ht
    rw [LIST_TYPE] at ht
    subst t
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact ppString rfl (Eval_Val_STRING _ _)
  | case2 x =>
    apply recur
    intro t ht
    obtain ⟨u,z,rfl,hx,hz⟩ := ht
    rw [LIST_TYPE] at hz
    subst z
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact variableEval hx rfl
  | case3 x y ys ih =>
    apply recur
    intro t ht
    obtain ⟨u,z,rfl,hx,hz⟩ := ht
    obtain ⟨v₁,v₂,rfl,hy,hys⟩ := hz
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [newlines]
    exact ppAppend rfl (variableEval hx rfl) (Eval_Val_BOOL_T _)
      (call ih rfl (consEval rfl (variableEval hy rfl) (variableEval hys rfl)))

/- HOL4: (STR_TREE_TYPE ⟶ MLSEXP_PRETTY_TYPE) v2pretty v2pretty_v -/
theorem v2pretty_v_thm : Arrow STR_TREE_TYPE MLSEXP_PRETTY_TYPE v2pretty v2pretty_v := by
  exact prettyOne newlines_v_thm

/- HOL4: (LIST_TYPE STR_TREE_TYPE ⟶ LIST_TYPE MLSEXP_PRETTY_TYPE) vs2pretty vs2pretty_v -/
theorem vs2pretty_v_thm :
    Arrow (LIST_TYPE STR_TREE_TYPE) (LIST_TYPE MLSEXP_PRETTY_TYPE) vs2pretty vs2pretty_v := by
  exact prettyMany newlines_v_thm

/- HOL4: hypotheses: PRECONDITION (str_every_side v2 v1 v3)
   conclusion: (Eq (CHAR ⟶ BOOL) v2 ⟶ Eq NUM v1 ⟶ Eq STRING_TYPE v3 ⟶ BOOL) str_every str_every_v -/
theorem str_every_v_thm (v2 : char → Prop) (v1 : Nat) (v3 : mlstring) :
    PRECONDITION (str_every_side v2 v1 v3) →
    Arrow (ml_translator.Eq (Arrow CHAR BOOL) v2) (Arrow (ml_translator.Eq NUM v1)
      (Arrow (ml_translator.Eq STRING_TYPE v3) BOOL)) str_every str_every_v := by
  induction v1 with
  | zero =>
    intro side p
    apply recur
    rintro c ⟨rfl,hc⟩
    apply Eval_Fun
    rintro u i ⟨rfl,hu⟩
    apply Eval_Fun
    rintro t s ⟨rfl,ht⟩
    rw [str_every]
    have test : (if (0 : Nat) = 0 then True else False) = True := by simp
    rw [← test]
    refine branch (Eval_NUM_EQ _ _ _ 0 0 (variableEval hu rfl) (Eval_Val_NUM _ 0)) ?_ ?_
    · intro _; exact Eval_Val_BOOL_T _
    · intro e; exact (e rfl).elim
  | succ n ih =>
    intro side p
    apply recur
    rintro c ⟨rfl,hc⟩
    apply Eval_Fun
    rintro u i ⟨rfl,hu⟩
    apply Eval_Fun
    rintro t s ⟨rfl,ht⟩
    rw [PRECONDITION, str_every_side] at side
    rw [str_every]
    have test : (if n+1 = 0 then True else v2 (strsub v3 n) ∧ str_every v2 n v3) =
        (v2 (strsub v3 n) ∧ str_every v2 n v3) := by simp
    rw [← test]
    refine branch (Eval_NUM_EQ _ _ _ (n+1) 0 (variableEval hu rfl) (Eval_Val_NUM _ 0)) ?_ ?_
    · intro _; exact Eval_Val_BOOL_T _
    · intro _
      refine Eval_And _ _ _ True (v2 (strsub v3 n)) _ _ ⟨?_,?_⟩ ⟨trivial,id⟩
      · intro _
        exact call (hc _) rfl (Eval_strsub _ _ _ v3 n (variableEval ht rfl)
          (Eval_NUM_SUB _ _ _ 1 (n+1) (variableEval hu rfl) (Eval_Val_NUM _ 1) side.1.2)
          (by omega))
      · intro hp
        exact applyArg (applyArg (call (ih (side.2 hp).1.2 v2) rfl (restrictArg (variableEval hc rfl)))
          (restrictArg (Eval_NUM_SUB _ _ _ 1 (n+1) (variableEval hu rfl) (Eval_Val_NUM _ 1) side.1.2)))
          (restrictArg (variableEval ht rfl))

/- HOL4: (CHAR ⟶ BOOL) is_safe_char is_safe_char_v -/
theorem is_safe_char_v_thm : Arrow CHAR BOOL is_safe_char is_safe_char_v := by
  apply closure
  intro c t ht
  simp only [is_safe_char, MEM, List.mem_cons, List.not_mem_nil, or_false, not_or]
  refine evalBoth (evalBoth ?_ (evalBoth ?_ (evalBoth ?_ ?_))) ?_
  all_goals apply Eval_Bool_Not
  · exact Eval_char_eq _ _ _ c _ (variableEval ht rfl) (Eval_Val_CHAR _ _)
  · exact Eval_char_eq _ _ _ c _ (variableEval ht rfl) (Eval_Val_CHAR _ _)
  · exact Eval_char_eq _ _ _ c _ (variableEval ht rfl) (Eval_Val_CHAR _ _)
  · exact Eval_char_eq _ _ _ c _ (variableEval ht rfl) (Eval_Val_CHAR _ _)
  · exact applyArg (moduleEval spaceArrow rfl) (variableEval ht rfl)

/- HOL4: ∀x n P. n ≤ strlen x ⇒ str_every_side P n x -/
theorem str_every_side_thm : ∀ (x : mlstring) (n : Nat) (P : char → Prop),
    n ≤ strlen x → str_every_side P n x := by
  intro x n P
  induction n with
  | zero => simp [str_every_side]
  | succ n ih =>
    intro h
    rw [str_every_side]
    exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, fun _ => ⟨⟨trivial, ih (by omega)⟩, by omega⟩⟩

/- HOL4: ∀x. make_str_safe_side x = T -/
theorem make_str_safe_side_thm : ∀ x : mlstring, make_str_safe_side x ↔ True := by
  exact fun x => iff_true_intro fun _ => str_every_side_thm x _ _ (Nat.le_refl _)

/- HOL4: (STRING_TYPE ⟶ STRING_TYPE) make_str_safe make_str_safe_v -/
theorem make_str_safe_v_thm : Arrow STRING_TYPE STRING_TYPE make_str_safe make_str_safe_v := by
  apply closure
  intro s t ht
  unfold make_str_safe
  refine branch (Eval_str_eq _ _ _ s _ (variableEval ht rfl) (Eval_Val_STRING _ _))
    (fun _ => Eval_Val_STRING _ _) ?_
  intro _
  have h := str_every_v_thm is_safe_char (strlen s) s
    (str_every_side_thm s _ _ (Nat.le_refl _))
  refine branch (applyArg (applyArg (call (h is_safe_char) rfl
    (restrictArg (variableEval is_safe_char_v_thm rfl)))
    (restrictArg (Eval_strlen _ _ s (variableEval ht rfl))))
    (restrictArg (variableEval ht rfl))) ?_ ?_
  · exact fun _ => variableEval ht rfl
  · exact fun _ => applyArg (moduleEval escapeString rfl) (variableEval ht rfl)

/- HOL4: (SEXP_TYPE ⟶ APP_LIST_TYPE STRING_TYPE) sexp_to_app_list sexp_to_app_list_v -/
theorem sexp_to_app_list_v_thm :
    Arrow SEXP_TYPE (std_prelude.APP_LIST_TYPE STRING_TYPE) sexp_to_app_list sexp_to_app_list_v := by
  exact partsOne make_str_safe_v_thm

/- HOL4: (LIST_TYPE SEXP_TYPE ⟶ APP_LIST_TYPE STRING_TYPE) sexps_to_app_list sexps_to_app_list_v -/
theorem sexps_to_app_list_v_thm :
    Arrow (LIST_TYPE SEXP_TYPE) (std_prelude.APP_LIST_TYPE STRING_TYPE) sexps_to_app_list sexps_to_app_list_v := by
  exact partsMany make_str_safe_v_thm

/- HOL4: (SEXP_TYPE ⟶ STR_TREE_TYPE) sexp2tree sexp2tree_v -/
theorem sexp2tree_v_thm : Arrow SEXP_TYPE STR_TREE_TYPE sexp2tree sexp2tree_v := by
  exact treeOne make_str_safe_v_thm

/- HOL4: (LIST_TYPE SEXP_TYPE ⟶ LIST_TYPE STR_TREE_TYPE) sexp2trees sexp2trees_v -/
theorem sexp2trees_v_thm :
    Arrow (LIST_TYPE SEXP_TYPE) (LIST_TYPE STR_TREE_TYPE) sexp2trees sexp2trees_v := by
  exact treeMany make_str_safe_v_thm

/- HOL4: (STRING_TYPE ⟶ STR_TREE_TYPE ⟶ LIST_TYPE STRING_TYPE) str_tree_to_strs str_tree_to_strs_v -/
theorem str_tree_to_strs_v_thm :
    Arrow STRING_TYPE (Arrow STR_TREE_TYPE (LIST_TYPE STRING_TYPE)) str_tree_to_strs str_tree_to_strs_v := by
  apply closure
  intro e u hu
  apply Eval_Fun
  intro t p hp
  unfold str_tree_to_strs
  exact applyArg (applyArg (call (flatten_v_thm _) rfl (Eval_Val_STRING _ _))
    (applyArg (applyArg (call (smart_remove_v_thm 0) rfl (Eval_Val_NUM _ 0)) (Eval_Val_NUM _ 0))
      (call (annotate_v_thm _) rfl (call (v2pretty_v_thm p) rfl (variableEval hp rfl)))))
    (consEval rfl (variableEval hu rfl) (nilEval STRING_TYPE rfl))

/- HOL4: (SEXP_TYPE ⟶ STRING_TYPE) sexp_to_string sexp_to_string_v -/
theorem sexp_to_string_v_thm : Arrow SEXP_TYPE STRING_TYPE sexp_to_string sexp_to_string_v := by
  apply closure
  intro x u hu
  unfold sexp_to_string
  exact Eval_concat _ _ _ (call (appendStrings _) rfl
    (call (sexp_to_app_list_v_thm x) rfl (variableEval hu rfl)))

/- HOL4: (SEXP_TYPE ⟶ STRING_TYPE) sexp_to_pretty_string sexp_to_pretty_string_v -/
theorem sexp_to_pretty_string_v_thm :
    Arrow SEXP_TYPE STRING_TYPE sexp_to_pretty_string sexp_to_pretty_string_v := by
  apply closure
  intro x u hu
  unfold sexp_to_pretty_string
  exact Eval_concat _ _ _ (applyArg (call (str_tree_to_strs_v_thm _) rfl (Eval_Val_STRING _ _))
    (call (sexp2tree_v_thm x) rfl (variableEval hu rfl)))

end SexpProg

namespace Aux.M7PartC
open HOL mlstring ast «namespace» semanticPrimitives ml_prog evaluate evaluateProps
open ml_translator hiding Eq And
open cfHeapsBase cfStore cfApp cfNormalise cf set_sep Aux.M5PartD
open fsFFI (IO_fs)
open mlsexp TextIOProg TextIOProof SexpProg fsFFIProps mlbasicsProg
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {φ : Type} {p : ffi_proj φ} {env : sem_env v} {n k : mlstring}
  {a b : exp} {H : hprop} {Q : res → hprop} {x f : v}
  {fs : IO_fs} {fd : Nat} {is : v} {s : List char}

theorem streamIf {φ : Type} {p : ffi_proj φ} {env : sem_env v} {n : mlstring} {b : Prop}
    {a c : ast.exp} {H : hprop} {Q : res → hprop} (hv : getName env.v n = some (Boolv b))
    (ht : b → cf.htriple_valid p a env H Q) (hf : ¬b → cf.htriple_valid p c env H Q) :
    cf.htriple_valid p (ast.If (ast.Var (Short n)) a c) env H Q := by
  have hy : cfNormalise.exp2v env (ast.Var (Short n)) = some (Boolv b) := (lookup _ _).trans hv
  by_cases h : b
  · refine Aux.M5PartD.validOfEval ?_ (ht h)
    intro s
    rw [evaluate,(fix_clock_evaluate _ _ _ []).1,cfNormalise.exp2v_evaluate _ _ _ _ hy]
    dsimp only [HD]
    rw [show do_if (Boolv b) a c = some a by simp [do_if,h]]
  · refine Aux.M5PartD.validOfEval ?_ (hf h)
    intro s
    rw [evaluate,(fix_clock_evaluate _ _ _ []).1,cfNormalise.exp2v_evaluate _ _ _ _ hy]
    dsimp only [HD]
    rw [show do_if (Boolv b) a c = some c by simp [do_if,h,Boolv]]


abbrev stream (fs : IO_fs) (fd : Nat) (is : v) (s : List char) :=
  STAR (STDIO fs) (INSTREAM_STR fd is s fs)

abbrev resultStream (fs : IO_fs) (fd : Nat) (is : v) (s : List char) (P : v → Prop) :=
  POSTv fun x => SEP_EXISTS fun k : Nat =>
    STAR (stream (forwardFD fs fd k) fd is s) (set_sep.cond (P x))

abbrev errorStream (fs : IO_fs) (fd : Nat) (is : v) (s : List char) (msg : mlstring) :=
  POSTe fun x => SEP_EXISTS fun k : Nat =>
    STAR (INSTREAM_STR fd is s (forwardFD fs fd k)) (set_sep.cond (Fail_exn msg x))

theorem streamLet {P : v → Prop} {name : Option mlstring}
    (ha : htriple_valid p a env H (resultStream fs fd is s P))
    (hb : ∀ u, P u → ∀ k, htriple_valid p b {env with v := nsOptBind name u env.v}
      (stream (forwardFD fs fd k) fd is s) Q) :
    htriple_valid p (Let name a b) env H Q := by
  apply hLet ha
  rintro u st i j hs ⟨k,m,_,hm,hi,rfl,hp⟩
  rw [(SPLIT_emp2 _ _).mp hm] at hi
  exact hb u hp k _ _ _ hs hi

theorem streamPure {P : v → Prop} (k : Nat) (h : Eval env a P) :
    htriple_valid p a env (stream (forwardFD fs fd k) fd is s) (resultStream fs fd is s P) := by
  intro st i j hs hi
  obtain ⟨r,l,g,m,h3,hp,he⟩ := hPure h _ _ _ hs hi
  cases r <;> try exact False.elim hp.2
  rename_i u
  obtain ⟨_,d,hd,⟨rfl,hx⟩,hw⟩ := hp
  exact ⟨res.Val u,l,g,m,h3,⟨k,d,EMPTY,(SPLIT_emp2 _ _).mpr ((SPLIT_emp1 _ _).mp hd),hw,rfl,hx⟩,he⟩

theorem streamLift {P : v → Prop} {s' : List char} (k : Nat)
    (h : htriple_valid p a env H (resultStream (forwardFD fs fd k) fd is s' P)) :
    htriple_valid p a env H (resultStream fs fd is s' P) := by
  intro st i j hs hi
  obtain ⟨r,l,g,m,h3,hp,he⟩ := h _ _ _ hs hi
  cases r <;> try exact False.elim hp.2
  rename_i u
  obtain ⟨d,hd⟩ := hp
  rw [forwardFD_o] at hd
  exact ⟨res.Val u,l,g,m,h3,⟨k+d,hd⟩,he⟩

theorem inputOne {name : mlstring}
    (hf : longName env.v (mlit "TextIO") (mlit "input1") = some TextIO_input1_v)
    (hx : getName env.v name = some is) :
    htriple_valid p (App Opapp [Var (Long (mlit "TextIO") (Short (mlit "input1"))),Var (Short name)])
      env (stream fs fd is s) (resultStream fs fd is (TL s) (std_prelude.OPTION_TYPE CHAR (oHD s))) :=
  hCall1 ((longLookup _ _ _).trans hf) ((lookup _ _).trans hx) (input1_spec_str p is fs fd s)

theorem impChars : Arrow (LIST_TYPE CHAR) STRING_TYPE implode StringProg.string_implode_v := by
  apply closure
  intro x u hu
  exact Eval_implode _ _ _ (variableEval hu rfl)

theorem chCompare : Arrow CHAR (Arrow CHAR BOOL) (fun x y => x = y) mlbasicsProg.eq_v := by
  apply closure
  intro x u hu
  apply Eval_Fun
  intro w y hw
  exact Eval_Equality _ _ _ CHAR x y ⟨variableEval hu rfl,variableEval hw rfl⟩
    (EqualityType_NUM_BOOL (α := Unit) (β := Unit)).2.2.2.2.1

theorem rec2 {x y : v} {e : exp} {m : mlstring}
    (h : htriple_valid p e (write m y (write n x
      (write k (Recclosure env [(k,n,Fun m e)] k) env))) H Q) :
    app p (Recclosure env [(k,n,Fun m e)] k) [x,y] H Q := by
  rw [app]
  refine (app_basic_iff_htriple_valid _ _ _ _ _ (write n x
    (write k (Recclosure env [(k,n,Fun m e)] k) env)) (Fun m e)
    (by simp [do_opapp, ALL_DISTINCT, MAP, find_recfun, build_rec_env, FOLDR, write])).mpr ?_
  intro st i j hs hi
  refine ⟨res.Val (Closure _ m e),i,_,_,splitEmpty hs,⟨H,i,EMPTY,(SPLIT_emp2 _ _).mpr rfl,hi,rfl,?_⟩,
    st.clock,st,evaluate.eq_8 _ _ _ _,rfl,rfl,rfl⟩
  rw [app]
  exact (app_basic_iff_htriple_valid _ _ _ _ _ _ _ (by simp [do_opapp,write])).mpr h

theorem symbolReturn {acc : List char} {u : v} (j : Nat)
    (hu : LIST_TYPE CHAR acc u)
    (hr : longName env.v (mlit "List") (mlit "rev") = some ListProg.reverse_v)
    (hx : getName env.v (mlit "acc") = some u)
    (hi : ∀ w, longName (write n w env).v (mlit "String") (mlit "implode") = some StringProg.string_implode_v) :
    htriple_valid p (Let (some n) (App Opapp [Var (Long (mlit "List") (Short (mlit "rev"))),
        Var (Short (mlit "acc"))]) (App Opapp [Var (Long (mlit "String") (Short (mlit "implode"))),
        Var (Short n)])) env (stream (forwardFD fs fd j) fd is s)
      (resultStream fs fd is s (STRING_TYPE (implode (REVERSE acc)))) := by
  apply streamPure j
  refine bindEval (applyArg (longEval (revArrow CHAR) hr) (variableEval hu hx)) ?_
  intro w hw
  refine applyArg (longEval impChars (hi _)) ?_
  rw [Eval_Var]
  exact ⟨_,by cases env; rename_i vs _; cases vs; simp [lookup_var,write,nsBind,nsLookup,ALOOKUP],hw⟩

theorem letFail {msg : mlstring} {name : Option mlstring}
    (h : htriple_valid p a env H (errorStream fs fd is s msg)) :
    htriple_valid p (Let name a b) env H (errorStream fs fd is s msg) := by
  intro st i j hs hi
  obtain ⟨r,l,g,m,h3,hp,he⟩ := h _ _ _ hs hi
  cases r <;> try exact False.elim hp.2
  rename_i u
  obtain ⟨c,t,ht,hty,hx,hq⟩ := he
  refine ⟨res.Exn u,l,g,m,h3,hp,c,t,?_,hty,hx,hq⟩
  unfold evaluate_ck at *
  rw [evaluate,(fix_clock_evaluate _ _ _ []).1,ht]

theorem throwStream {u : v} {msg : mlstring} (k : Nat)
    (hu : Fail_exn msg u) (hn : getName env.v n = some u) :
    htriple_valid p (Raise (Var (Short n))) env (stream (forwardFD fs fd k) fd is s)
      (errorStream fs fd is s msg) := by
  rintro st i j hs ⟨x,y,hxy,hx,hy⟩
  refine ⟨res.Exn u,y,x,st2heap p st,?_,
    ⟨k,y,EMPTY,(SPLIT_emp2 _ _).mpr rfl,hy,rfl,hu⟩,st.clock,st,?_,rfl,rfl,rfl⟩
  · obtain ⟨he,hd⟩ := hs
    obtain ⟨he',hd'⟩ := hxy
    simp only at he hd he' hd'
    subst i
    rw [← he]
    refine ⟨?_,?_,?_,?_⟩ <;> funext z <;>
      have h₁ := congrFun hd z <;> have h₂ := congrFun hd' z <;>
      simp [UNION,INTER,EMPTY] at h₁ h₂ ⊢ <;> grind only
  · simp [evaluate_ck,evaluate_def.2.2.2.1,evaluate_def.2.2.2.2.2.2.1,lookup,hn,HD]

theorem failString {msg : mlstring} (k : Nat)
    (hf : getName env.c (mlit "Fail") = some (1,ExnStamp 4)) :
    htriple_valid p (Let (some n) (Con (some (Short (mlit "Fail"))) [Lit (StrLit msg)])
      (Raise (Var (Short n)))) env (stream (forwardFD fs fd k) fd is s)
      (errorStream fs fd is s msg) := by
  have e : Eval env (Con (some (Short (mlit "Fail"))) [Lit (StrLit msg)]) (Fail_exn msg) := by
    refine Eval_Con env _ _ [(STRING_TYPE msg,Lit (StrLit msg))] (ExnStamp 4)
      ⟨(lookup _ _).trans hf,⟨Eval_Val_STRING _ _,trivial⟩,?_⟩
    rintro (_|⟨w,_|_⟩) hw <;> simp [LIST_REL] at hw
    exact ⟨w,rfl,hw⟩
  refine hBind (hPure e) ?_
  intro u hu
  apply throwStream k hu
  rw [← lookup]
  cases env; rename_i vs _; cases vs
  simp [nsOptBind,nsBind,nsLookup,ALOOKUP]

theorem charIf {name id : mlstring} {c d : char} {u : v}
    (hc : CHAR c u) (hv : getName env.v id = some u)
    (he : getName env.v (mlit "=") = some mlbasicsProg.eq_v)
    (ht : c = d → htriple_valid p a (write name (Boolv (c = d)) env) H Q)
    (hf : c ≠ d → htriple_valid p b (write name (Boolv (c = d)) env) H Q) :
    htriple_valid p (Let (some name) (App Opapp [App Opapp [Var (Short (mlit "=")),Var (Short id)],
      Lit (Char d)]) (ast.If (Var (Short name)) a b)) env H Q := by
  refine hBind (hPure (applyArg (call (chCompare c) he (variableEval hc hv)) (Eval_Val_CHAR _ _))) ?_
  rintro _ rfl
  refine streamIf (b := c = d) ?_ ht hf
  rw [← lookup]
  cases env; rename_i vs _; cases vs
  simp [nsOptBind,nsBind,nsLookup,ALOOKUP,BOOL_v]

theorem liftError {msg : mlstring} (k : Nat)
    (h : htriple_valid p a env H (errorStream (forwardFD fs fd k) fd is s msg)) :
    htriple_valid p a env H (errorStream fs fd is s msg) := by
  intro st i j hs hi
  obtain ⟨r,l,g,m,h3,hp,he⟩ := h _ _ _ hs hi
  cases r <;> try exact False.elim hp.2
  rename_i u
  obtain ⟨d,hd⟩ := hp
  rw [forwardFD_o] at hd
  exact ⟨res.Exn u,l,g,m,h3,⟨k+d,hd⟩,he⟩

theorem stringAgain {acc : List char} {av : v} {name : mlstring} (j : Nat)
    (h : app p Sexp_read_string_aux_imp_v [is,av] (stream (forwardFD fs fd j) fd is s)
      (read_string_aux_imp_post s acc (forwardFD fs fd j) is fd))
    (hf : getName env.v (mlit "read_string_aux_imp") = some Sexp_read_string_aux_imp_v)
    (hi : getName env.v (mlit "input") = some is)
    (ha : getName env.v name = some av) :
    htriple_valid p (App Opapp [App Opapp [Var (Short (mlit "read_string_aux_imp")),Var (Short (mlit "input"))],
      Var (Short name)]) env (stream (forwardFD fs fd j) fd is s) (read_string_aux_imp_post s acc fs is fd) := by
  have hx : exp2v_list env [Var (Short (mlit "input")),Var (Short name)] = some [is,av] := by
    simp [exp2v_list,exp2v,lookup,hi,ha]
  unfold read_string_aux_imp_post at *
  cases e : read_string_aux s acc <;> rw [e] at h
  · exact liftError j (hCall (a := Var (Short (mlit "read_string_aux_imp"))) ((lookup _ _).trans hf) hx h)
  · exact streamLift j (hCall (a := Var (Short (mlit "read_string_aux_imp"))) ((lookup _ _).trans hf) hx h)

open mlsexp.token

theorem rec3 {x y z : v} {e : exp} {m l : mlstring}
    (h : htriple_valid p e (write l z (write m y (write n x
      (write k (Recclosure env [(k,n,Fun m (Fun l e))] k) env)))) H Q) :
    app p (Recclosure env [(k,n,Fun m (Fun l e))] k) [x,y,z] H Q := by
  rw [app]
  refine (app_basic_iff_htriple_valid _ _ _ _ _ (write n x
    (write k (Recclosure env [(k,n,Fun m (Fun l e))] k) env)) (Fun m (Fun l e))
    (by simp [do_opapp, ALL_DISTINCT, MAP, find_recfun, build_rec_env, FOLDR, write])).mpr ?_
  intro st i j hs hi
  refine ⟨res.Val (Closure _ m (Fun l e)),i,_,_,splitEmpty hs,⟨H,i,EMPTY,(SPLIT_emp2 _ _).mpr rfl,hi,rfl,?_⟩,
    st.clock,st,evaluate.eq_8 _ _ _ _,rfl,rfl,rfl⟩
  rw [app]
  refine (app_basic_iff_htriple_valid _ _ _ _ _ (write m y (write n x
    (write k (Recclosure env [(k,n,Fun m (Fun l e))] k) env))) (Fun l e)
    (by simp [do_opapp,write])).mpr ?_
  intro t i j hs hi
  refine ⟨res.Val (Closure _ l e),i,_,_,splitEmpty hs,⟨H,i,EMPTY,(SPLIT_emp2 _ _).mpr rfl,hi,rfl,?_⟩,
    t.clock,t,evaluate.eq_8 _ _ _ _,rfl,rfl,rfl⟩
  rw [app]
  exact (app_basic_iff_htriple_valid _ _ _ _ _ _ _ (by simp [do_opapp,write])).mpr h

theorem depthEq : Arrow NUM (Arrow NUM BOOL) (fun x y => x = y) mlbasicsProg.eq_v := by
  apply closure
  intro x u hu
  apply Eval_Fun
  intro w y hw
  exact Eval_Equality _ _ _ NUM x y ⟨variableEval hu rfl,variableEval hw rfl⟩
    (EqualityType_NUM_BOOL (α := Unit) (β := Unit)).1

theorem depthPlus : Arrow NUM (Arrow NUM NUM) (fun x y => x+y) mlbasicsProg.plus_v := by
  apply closure
  intro x u hu
  apply Eval_Fun
  intro w y hw
  exact Eval_NUM_ADD _ _ _ x y (variableEval hu rfl) (variableEval hw rfl)

theorem depthMinus {d : Nat} (hd : d ≠ 0) :
    AppReturns (NUM d) mlbasicsProg.minus_v (Arr (NUM 1) (NUM (d-1))) := by
  refine closure (A := fun (_ : Unit) => NUM d) (B := fun _ => Arr (NUM 1) (NUM (d-1)))
    (f := id) ?_ ()
  intro _ u hu
  apply funStep
  intro w hw
  exact Eval_NUM_SUB _ _ _ 1 d (variableEval hu rfl) (variableEval hw rfl) (show 1 ≤ d by omega)

theorem symbolToken {str : mlstring} {u : v} (hu : STRING_TYPE str u)
    (hs : getName env.c (mlit "Symbol") = some (1,TypeStamp (mlit "Symbol") 18 2))
    (hv : getName env.v (mlit "s") = some u) :
    Eval env (Con (some (Short (mlit "Symbol"))) [Var (Short (mlit "s"))])
      (MLSEXP_TOKEN_TYPE (SYMBOL str)) := by
  refine Eval_Con env _ _ [(STRING_TYPE str,Var (Short (mlit "s")))] _
    ⟨(lookup _ _).trans hs,⟨variableEval hu hv,trivial⟩,?_⟩
  rintro (_|⟨w,_|_⟩) hw <;> simp [LIST_REL] at hw
  exact ⟨w,rfl,hw⟩

theorem lexAgain {acc : List token} {dv av : v} {d : Nat} {dn an : mlstring} (j : Nat)
    (h : app p Sexp_lex_aux_imp_v [dv,is,av] (stream (forwardFD fs fd j) fd is s)
      (lex_aux_imp_post d s acc (forwardFD fs fd j) is fd))
    (hf : getName env.v (mlit "lex_aux_imp") = some Sexp_lex_aux_imp_v)
    (hd : getName env.v dn = some dv)
    (hi : getName env.v (mlit "input") = some is)
    (ha : getName env.v an = some av) :
    htriple_valid p (App Opapp [App Opapp [App Opapp [Var (Short (mlit "lex_aux_imp")),Var (Short dn)],
      Var (Short (mlit "input"))],Var (Short an)]) env (stream (forwardFD fs fd j) fd is s)
      (lex_aux_imp_post d s acc fs is fd) := by
  have hx : exp2v_list env [Var (Short dn),Var (Short (mlit "input")),Var (Short an)] = some [dv,is,av] := by
    simp [exp2v_list,exp2v,lookup,hi,ha,hd]
  unfold lex_aux_imp_post at *
  cases e : lex_aux d s acc <;> rw [e] at h
  · exact liftError j (hCall (a := Var (Short (mlit "lex_aux_imp"))) ((lookup _ _).trans hf) hx h)
  · exact streamLift j (hCall (a := Var (Short (mlit "lex_aux_imp"))) ((lookup _ _).trans hf) hx h)

end Aux.M7PartC

namespace SexpProg
open _root_.Aux.M7PartC
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog cfApp cfNormalise
open ml_translator hiding Eq And
open mlsexp TextIOProg
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {φ : Type}

section SpecificationTheorems
open cfHeapsBase set_sep fsFFI fsFFIProps TextIOProof mlbasicsProg

/- HOL4: ∀s acc accv p is fs fd.
    LIST_TYPE CHAR acc accv ⇒
    app (p:'ffi ffi_proj) Sexp_read_string_aux_imp_v [is; accv]
      (STDIO fs * INSTREAM_STR fd is s fs)
      (read_string_aux_imp_post s acc fs is fd) -/
theorem read_string_aux_imp_spec : ∀ (s acc : List char) (accv : v) (p : ffi_proj φ) (is : v) (fs : IO_fs) (fd : Nat),
    LIST_TYPE CHAR acc accv →
    cfApp.app p Sexp_read_string_aux_imp_v [is, accv]
      (STAR (STDIO fs) (INSTREAM_STR fd is s fs))
      (read_string_aux_imp_post s acc fs is fd) := by
  intro s
  induction s using WellFounded.induction (_root_.measure List.length).wf with
  | h s ih =>
    intro acc u p is fs fd hu
    apply rec2
    refine streamLet (inputOne rfl rfl) ?_
    cases s with
    | nil =>
      intro w hw k
      change w = _ at hw
      subst w
      refine hMatch rfl (fun _ => rfl) (fun _ => rfl) ?_
      rw [read_string_aux_imp_post,read_string_aux.eq_def]
      dsimp only
      exact failString k rfl
    | cons c cs =>
      rintro _ ⟨z,rfl,hz⟩ k
      refine hMatch rfl (fun _ => rfl) (fun _ => rfl) ?_
      rw [read_string_aux_imp_post,read_string_aux.eq_def]
      dsimp only
      refine charIf hz rfl rfl ?_ ?_
      · intro hc
        rw [if_pos hc]
        exact symbolReturn k hu rfl rfl (fun _ => rfl)
      intro hc
      rw [if_neg hc]
      refine charIf hz rfl rfl ?_ ?_
      · intro esc
        change c = chr '\\' at esc
        rw [if_pos esc]
        refine streamLet (inputOne rfl rfl) ?_
        cases cs with
        | nil =>
          intro w hw j
          change w = _ at hw
          subst w
          refine hMatch rfl (fun _ => rfl) (fun _ => rfl) ?_
          rw [forwardFD_o]
          exact stringAgain (k+j) (ih [] (Nat.lt_succ_self 0) acc u p is _ fd hu) rfl rfl rfl
        | cons e es =>
          rintro _ ⟨w,rfl,hw⟩ j
          refine hMatch rfl (fun _ => rfl) (fun _ => rfl) ?_
          rw [forwardFD_o]
          dsimp only
          have sub := ih es (Nat.lt_succ_of_lt (Nat.lt_succ_self es.length))
          refine charIf hw rfl rfl ?_ ?_
          · intro yes
            change e = chr '\\' at yes
            rw [if_pos yes]
            refine hBind (hPure (consEval rfl (Eval_Val_CHAR _ _) (variableEval hu rfl))) ?_
            intro v hv
            exact stringAgain (k+j) (sub _ v p is _ fd hv) rfl rfl rfl
          intro no0
          change e ≠ chr '\\' at no0
          rw [if_neg no0]
          refine charIf hw rfl rfl ?_ ?_
          · intro yes
            rw [if_pos yes]
            refine hBind (hPure (consEval rfl (Eval_Val_CHAR _ _) (variableEval hu rfl))) ?_
            intro v hv
            exact stringAgain (k+j) (sub _ v p is _ fd hv) rfl rfl rfl
          intro no1
          rw [if_neg no1]
          refine charIf hw rfl rfl ?_ ?_
          · intro yes
            rw [if_pos yes]
            refine hBind (hPure (consEval rfl (Eval_Val_CHAR _ _) (variableEval hu rfl))) ?_
            intro v hv
            exact stringAgain (k+j) (sub _ v p is _ fd hv) rfl rfl rfl
          intro no2
          rw [if_neg no2]
          refine charIf hw rfl rfl ?_ ?_
          · intro yes
            rw [if_pos yes]
            refine hBind (hPure (consEval rfl (Eval_Val_CHAR _ _) (variableEval hu rfl))) ?_
            intro v hv
            exact stringAgain (k+j) (sub _ v p is _ fd hv) rfl rfl rfl
          intro no3
          rw [if_neg no3]
          refine charIf hw rfl rfl ?_ ?_
          · intro yes
            rw [if_pos yes]
            refine hBind (hPure (consEval rfl (Eval_Val_CHAR _ _) (variableEval hu rfl))) ?_
            intro v hv
            exact stringAgain (k+j) (sub _ v p is _ fd hv) rfl rfl rfl
          intro no4
          rw [if_neg no4]
          refine charIf hw rfl rfl ?_ ?_
          · intro yes
            rw [if_pos yes]
            refine hBind (hPure (consEval rfl (Eval_Val_CHAR _ _) (variableEval hu rfl))) ?_
            intro v hv
            exact stringAgain (k+j) (sub _ v p is _ fd hv) rfl rfl rfl
          intro no5
          rw [if_neg no5]
          exact failString (k+j) rfl
      · intro plain
        change c ≠ chr '\\' at plain
        rw [if_neg plain]
        refine hBind (hPure (consEval rfl (variableEval hz rfl) (variableEval hu rfl))) ?_
        intro v hv
        exact stringAgain k (ih cs (Nat.lt_succ_self cs.length) _ v p is _ fd hv) rfl rfl rfl

/- HOL4: app (p:'ffi ffi_proj) Sexp_read_string_imp_v [is]
    (STDIO fs * INSTREAM_STR fd is s fs)
    (case read_string s of
     | INL (msg, rest) =>
         POSTe exn. SEP_EXISTS k.
           [HOL4 proof text removed]
           &(Fail_exn msg exn)
     | INR (slit, rest) =>
         POSTv slitv. SEP_EXISTS k.
           [HOL4 proof text removed]
           [HOL4 proof text removed]
           &(STRING_TYPE slit slitv)) -/
theorem read_string_imp_spec (p : ffi_proj φ) (is : v) (fs : IO_fs) (fd : Nat) (s : List char) :
    cfApp.app p Sexp_read_string_imp_v [is]
      (STAR (STDIO fs) (INSTREAM_STR fd is s fs))
      (match read_string s with
      | .inl (msg, rest) =>
        POSTe fun exn => SEP_EXISTS fun k : Nat =>
          STAR (INSTREAM_STR fd is rest (forwardFD fs fd k)) (cond (Fail_exn msg exn))
      | .inr (slit, rest) =>
        POSTv fun slitv => SEP_EXISTS fun k : Nat =>
          STAR (STAR (STDIO (forwardFD fs fd k)) (INSTREAM_STR fd is rest (forwardFD fs fd k)))
            (cond (STRING_TYPE slit slitv))) := by
  apply hRec
  refine hBind (hPure (nilEval CHAR rfl)) ?_
  intro u hu
  refine hCall (a := ast.Var (Short (mlit "read_string_aux_imp")))
    (args := [ast.Var (Short (mlit "input")), ast.Var (Short (mlit " v0"))])
    ?_ ?_ (read_string_aux_imp_spec s [] u p is fs fd hu)
  · exact (lookup _ _).trans rfl
  · simp only [cfNormalise.exp2v_list, ast.Var, cfNormalise.exp2v, lookup]
    rfl

/- HOL4: ∀s acc accv p is fs fd.
    LIST_TYPE CHAR acc accv ⇒
    app (p:'ffi ffi_proj) Sexp_read_symbol_imp_v [is; accv]
      (STDIO fs * INSTREAM_STR fd is s fs)
      (case read_symbol s acc of
       | (slit, rest) =>
           POSTv slitv. SEP_EXISTS k.
             [HOL4 proof text removed]
             [HOL4 proof text removed]
             &(STRING_TYPE slit slitv)) -/
theorem read_symbol_imp_spec : ∀ (s acc : List char) (accv : v) (p : ffi_proj φ) (is : v) (fs : IO_fs) (fd : Nat),
    LIST_TYPE CHAR acc accv →
    cfApp.app p Sexp_read_symbol_imp_v [is, accv]
      (STAR (STDIO fs) (INSTREAM_STR fd is s fs))
      (match read_symbol s acc with
      | (slit, rest) =>
        POSTv fun slitv => SEP_EXISTS fun k : Nat =>
          STAR (STAR (STDIO (forwardFD fs fd k)) (INSTREAM_STR fd is rest (forwardFD fs fd k)))
            (cond (STRING_TYPE slit slitv))) := by
  intro s
  induction s with
  | nil =>
    intro acc u p is fs fd hu
    apply rec2
    refine streamLet (hCall1 ((longLookup _ _ _).trans rfl) ((lookup _ _).trans rfl)
      (peekChar_spec_str p is fs fd [])) ?_
    intro w hw k
    change w = _ at hw
    subst w
    refine hMatch rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [read_symbol]
    exact symbolReturn k hu rfl rfl (fun _ => rfl)
  | cons c cs ih =>
    intro acc u p is fs fd hu
    apply rec2
    refine streamLet (hCall1 ((longLookup _ _ _).trans rfl) ((lookup _ _).trans rfl)
      (peekChar_spec_str p is fs fd (c::cs))) ?_
    rintro _ ⟨z,rfl,hz⟩ k
    refine hMatch rfl (fun _ => rfl) (fun _ => rfl) ?_
    refine hBind (hPure (applyArg (call (chCompare c) rfl (variableEval hz rfl)) (Eval_Val_CHAR _ _))) ?_
    intro b hb
    refine hBind (hPure (evalEither (variableEval hb rfl)
      (applyArg (longEval spaceArrow rfl) (variableEval hz rfl)))) ?_
    rintro _ rfl
    rw [read_symbol]
    refine streamIf (b := c = chr ')' ∨ isSpace c) rfl ?_ ?_
    · intro stop
      rw [if_pos stop]
      exact symbolReturn k hu rfl rfl (fun _ => rfl)
    intro next
    rw [if_neg next]
    refine streamLet (inputOne rfl rfl) ?_
    intro _ _ j
    refine hBind (hPure (consEval rfl (variableEval hz rfl) (variableEval hu rfl))) ?_
    intro v hv
    have hrec := ih (c::acc) v p is (forwardFD (forwardFD fs fd k) fd j) fd hv
    cases e : read_symbol cs (c::acc) with
    | mk slit rest =>
      rw [e] at hrec
      refine streamLift k (streamLift j ?_)
      refine hCall (a := Var (Short (mlit "read_symbol_imp")))
        (args := [Var (Short (mlit "input")), Var (Short (mlit " v6"))])
        ((lookup _ _).trans rfl) ?_ hrec
      simp only [exp2v_list,exp2v,lookup]; rfl

/- HOL4: ∀ depth s acc depthv accv p is fs fd.
    NUM depth depthv ∧ LIST_TYPE MLSEXP_TOKEN_TYPE acc accv ⇒
    app (p:'ffi ffi_proj) Sexp_lex_aux_imp_v [depthv; is; accv]
      (STDIO fs * INSTREAM_STR fd is s fs)
      (lex_aux_imp_post depth s acc fs is fd) -/
theorem lex_aux_imp_spec : ∀ (depth : Nat) (s : List char) (acc : List token) (depthv accv : v) (p : ffi_proj φ)
    (is : v) (fs : IO_fs) (fd : Nat),
    NUM depth depthv ∧ LIST_TYPE MLSEXP_TOKEN_TYPE acc accv →
    cfApp.app p Sexp_lex_aux_imp_v [depthv, is, accv]
      (STAR (STDIO fs) (INSTREAM_STR fd is s fs))
      (lex_aux_imp_post depth s acc fs is fd) := by
  intro d s
  induction s using (_root_.measure (fun l : List char => l.length)).wf.induction generalizing d with
  | h s ih =>
    rintro acc dv av p is fs fd ⟨hd,ha⟩
    apply rec3
    refine streamLet (inputOne rfl rfl) ?_
    rw [lex_aux_imp_post,lex_aux.eq_def]
    cases s with
    | nil =>
      intro w hw k
      change w = _ at hw
      subst w
      refine hMatch rfl (fun _ => rfl) (fun _ => rfl) ?_
      dsimp only
      refine hBind (hPure (applyArg (call (depthEq d) rfl (variableEval hd rfl)) (Eval_Val_NUM _ 0))) ?_
      rintro _ rfl
      refine streamIf (b := d = 0) rfl ?_ ?_
      · intro zero
        rw [if_pos zero]
        exact streamPure k (variableEval ha rfl)
      · intro nz
        rw [if_neg nz]
        exact failString k rfl
    | cons c cs =>
      rintro _ ⟨z,rfl,hz⟩ k
      refine hMatch rfl (fun _ => rfl) (fun _ => rfl) ?_
      dsimp only
      have sub := ih cs (Nat.lt_succ_self cs.length)
      refine hBind (hPure (applyArg (longEval spaceArrow rfl) (variableEval hz rfl))) ?_
      rintro _ rfl
      refine streamIf (b := isSpace c) rfl ?_ ?_
      · intro sp
        rw [if_pos sp]
        exact lexAgain k (sub d acc dv av p is _ fd ⟨hd,ha⟩) rfl rfl rfl rfl
      intro nsp
      rw [if_neg nsp]
      refine charIf hz rfl rfl ?_ ?_
      · intro op
        rw [if_pos op]
        refine hBind (hPure (conZero (P := MLSEXP_TOKEN_TYPE OPEN) rfl rfl)) ?_
        intro w hw
        refine hBind (hPure (consEval rfl (variableEval hw rfl) (variableEval ha rfl))) ?_
        intro l hl
        refine hBind (hPure (applyArg (call (depthPlus d) rfl (variableEval hd rfl)) (Eval_Val_NUM _ 1))) ?_
        intro m hm
        exact lexAgain k (sub (d+1) _ m l p is _ fd ⟨hm,hl⟩) rfl rfl rfl rfl
      intro nop
      rw [if_neg nop]
      refine charIf hz rfl rfl ?_ ?_
      · intro cl
        rw [if_pos cl]
        refine hBind (hPure (applyArg (call (depthEq d) rfl (variableEval hd rfl)) (Eval_Val_NUM _ 0))) ?_
        rintro _ rfl
        refine streamIf (b := d = 0) rfl ?_ ?_
        · intro zero
          rw [if_pos zero]
          exact failString k rfl
        intro nz
        rw [if_neg nz]
        refine hBind (hPure (applyArg (call (depthEq d) rfl (variableEval hd rfl)) (Eval_Val_NUM _ 1))) ?_
        rintro _ rfl
        refine streamIf (b := d = 1) rfl ?_ ?_
        · intro one
          rw [if_pos one]
          exact streamPure k (bindEval (conZero (P := MLSEXP_TOKEN_TYPE CLOSE) rfl rfl)
            (fun _ hw => consEval rfl (variableEval hw rfl) (variableEval ha rfl)))
        intro many
        rw [if_neg many]
        refine hBind (hPure (conZero (P := MLSEXP_TOKEN_TYPE CLOSE) rfl rfl)) ?_
        intro w hw
        refine hBind (hPure (consEval rfl (variableEval hw rfl) (variableEval ha rfl))) ?_
        intro l hl
        refine hBind (hPure (appStep (call (depthMinus nz) rfl (variableEval hd rfl)) (Eval_Val_NUM _ 1))) ?_
        intro m hm
        exact lexAgain k (sub (d-1) _ m l p is _ fd ⟨hm,hl⟩) rfl rfl rfl rfl
      intro ncl
      rw [if_neg ncl]
      refine charIf hz rfl rfl ?_ ?_
      · intro quote
        rw [if_pos quote]
        have hr := read_string_imp_spec p is (forwardFD fs fd k) fd cs
        cases he : read_string cs with
        | inl e =>
          obtain ⟨msg,rest⟩ := e
          rw [he] at hr
          exact liftError k (letFail (hCall1 ((lookup _ _).trans rfl) ((lookup _ _).trans rfl) hr))
        | inr e =>
          obtain ⟨str,rest⟩ := e
          rw [he] at hr
          have le : rest.length ≤ cs.length := mlsexp.Aux.read_string_aux_le _ _ _ _ _ (Nat.le_refl _) he
          refine streamLet (hCall1 ((lookup _ _).trans rfl) ((lookup _ _).trans rfl) hr) ?_
          intro v hs j
          rw [forwardFD_o]
          dsimp only
          refine hBind (hPure (applyArg (call (depthEq d) rfl (variableEval hd rfl)) (Eval_Val_NUM _ 0))) ?_
          rintro _ rfl
          refine streamIf (b := d = 0) rfl ?_ ?_
          · intro zero
            rw [if_pos zero]
            refine hBind (hPure (nilEval MLSEXP_TOKEN_TYPE rfl)) ?_
            intro l hl
            exact streamPure (k+j) (bindEval (symbolToken hs rfl rfl) (fun _ hw =>
              consEval rfl (variableEval hw rfl) (variableEval hl rfl)))
          intro nz
          rw [if_neg nz]
          refine hBind (hPure (symbolToken hs rfl rfl)) ?_
          intro w hw
          refine hBind (hPure (consEval rfl (variableEval hw rfl) (variableEval ha rfl))) ?_
          intro l hl
          exact lexAgain (k+j) (ih rest (Nat.lt_succ_of_le le) d _ dv l p is _ fd ⟨hd,hl⟩) rfl rfl rfl rfl
      intro nq
      rw [if_neg nq]
      refine hBind (hPure (nilEval CHAR rfl)) ?_
      intro l hl
      refine hBind (hPure (consEval rfl (variableEval hz rfl) (variableEval hl rfl))) ?_
      intro b hb
      have hr := read_symbol_imp_spec cs [c] b p is (forwardFD fs fd k) fd hb
      have le := mlsexp.Aux.read_symbol_le cs [c]
      obtain ⟨str,rest,he⟩ : ∃ s r, read_symbol cs [c] = (s,r) := ⟨_,_,rfl⟩
      rw [he] at le hr ⊢
      dsimp only at le
      refine streamLet (hCall (a := Var (Short (mlit "read_symbol_imp")))
        (args := [Var (Short (mlit "input")),Var (Short (mlit " v23"))])
        ((lookup _ _).trans rfl) ?_ hr) ?_
      · simp only [exp2v_list,exp2v,lookup]; rfl
      intro v hs j
      rw [forwardFD_o]
      dsimp only
      refine hBind (hPure (applyArg (call (depthEq d) rfl (variableEval hd rfl)) (Eval_Val_NUM _ 0))) ?_
      rintro _ rfl
      refine streamIf (b := d = 0) rfl ?_ ?_
      · intro zero
        rw [if_pos zero]
        refine hBind (hPure (nilEval MLSEXP_TOKEN_TYPE rfl)) ?_
        intro l hl
        exact streamPure (k+j) (bindEval (symbolToken hs rfl rfl) (fun _ hw =>
          consEval rfl (variableEval hw rfl) (variableEval hl rfl)))
      intro nz
      rw [if_neg nz]
      refine hBind (hPure (symbolToken hs rfl rfl)) ?_
      intro w hw
      refine hBind (hPure (consEval rfl (variableEval hw rfl) (variableEval ha rfl))) ?_
      intro l hl
      exact lexAgain (k+j) (ih rest (Nat.lt_succ_of_le le) d _ dv l p is _ fd ⟨hd,hl⟩) rfl rfl rfl rfl

/- HOL4: app (p:'ffi ffi_proj) Sexp_lex_imp_v [is]
    (STDIO fs * INSTREAM_STR fd is s fs)
    (case lex s of
     | INL (msg, rest) =>
       POSTe exn. SEP_EXISTS k.
         [HOL4 proof text removed]
         &(Fail_exn msg exn)
     | INR (toks, rest) =>
       POSTv tokvs. SEP_EXISTS k.
         [HOL4 proof text removed]
         [HOL4 proof text removed]
         &(LIST_TYPE MLSEXP_TOKEN_TYPE toks tokvs)) -/
theorem lex_imp_spec (p : ffi_proj φ) (is : v) (fs : IO_fs) (fd : Nat) (s : List char) :
    cfApp.app p Sexp_lex_imp_v [is]
      (STAR (STDIO fs) (INSTREAM_STR fd is s fs))
      (match lex s with
      | .inl (msg, rest) =>
        POSTe fun exn => SEP_EXISTS fun k : Nat =>
          STAR (INSTREAM_STR fd is rest (forwardFD fs fd k)) (cond (Fail_exn msg exn))
      | .inr (toks, rest) =>
        POSTv fun tokvs => SEP_EXISTS fun k : Nat =>
          STAR (STAR (STDIO (forwardFD fs fd k)) (INSTREAM_STR fd is rest (forwardFD fs fd k)))
            (cond (LIST_TYPE MLSEXP_TOKEN_TYPE toks tokvs))) := by
  apply hRec
  refine hBind (hPure (nilEval MLSEXP_TOKEN_TYPE rfl)) ?_
  intro u hu
  refine hCall (a := ast.Var (Short (mlit "lex_aux_imp")))
    (args := [ast.Lit (ast.IntLit 0), ast.Var (Short (mlit "input")), ast.Var (Short (mlit " v0"))])
    ?_ ?_ (lex_aux_imp_spec 0 s [] (NUM_v 0) u p is fs fd ⟨rfl,hu⟩)
  · exact (lookup _ _).trans rfl
  · simp only [cfNormalise.exp2v_list, ast.Var, cfNormalise.exp2v, lookup]
    rfl

/- HOL4: app (p:'ffi ffi_proj) Sexp_inputSexp_v [is]
    (STDIO fs * INSTREAM_STR fd is s fs)
    (case parse s of
     | INL (msg, rest) =>
       POSTe exn. SEP_EXISTS k.
         [HOL4 proof text removed]
         &(Fail_exn msg exn)
     | INR (se, rest) =>
       POSTv sev. SEP_EXISTS k.
         [HOL4 proof text removed]
         [HOL4 proof text removed]
         &(SEXP_TYPE se sev)) -/
theorem inputSexp_spec (p : ffi_proj φ) (is : v) (fs : IO_fs) (fd : Nat) (s : List char) :
    cfApp.app p Sexp_inputSexp_v [is]
      (STAR (STDIO fs) (INSTREAM_STR fd is s fs))
      (match parse s with
      | .inl (msg, rest) =>
        POSTe fun exn => SEP_EXISTS fun k : Nat =>
          STAR (INSTREAM_STR fd is rest (forwardFD fs fd k)) (cond (Fail_exn msg exn))
      | .inr (se, rest) =>
        POSTv fun sev => SEP_EXISTS fun k : Nat =>
          STAR (STAR (STDIO (forwardFD fs fd k)) (INSTREAM_STR fd is rest (forwardFD fs fd k)))
            (cond (SEXP_TYPE se sev))) := by
  apply hRec
  refine hBind (hPure (nilEval (LIST_TYPE SEXP_TYPE) rfl)) ?_
  intro v2 h2
  refine hBind (hPure (nilEval SEXP_TYPE rfl)) ?_
  intro v1 h1
  have hl := lex_imp_spec p is fs fd s
  rw [parse]
  cases h : lex s with
  | inl e =>
    obtain ⟨msg,rest⟩ := e
    rw [h] at hl
    exact letFail (hCall1 ((lookup _ _).trans rfl) ((lookup _ _).trans rfl) hl)
  | inr e =>
    obtain ⟨ts,rest⟩ := e
    rw [h] at hl
    refine streamLet (hCall1 ((lookup _ _).trans rfl) ((lookup _ _).trans rfl) hl) ?_
    intro u hu k
    refine hBind (hPure (applyArg (applyArg (call (parse_aux_v_thm ts) rfl
      (variableEval hu rfl)) (variableEval h1 rfl)) (variableEval h2 rfl))) ?_
    intro es he
    dsimp only
    cases hp : parse_aux ts [] [] with
    | nil =>
      rw [hp,LIST_TYPE] at he
      subst es
      refine hMatch rfl (fun _ => rfl) (fun _ => rfl) ?_
      exact failString k rfl
    | cons x xs =>
      rw [hp] at he
      obtain ⟨z,w,rfl,hz,_⟩ := he
      refine hMatch rfl (fun _ => rfl) (fun _ => rfl) ?_
      exact streamPure k (variableEval hz rfl)

end SpecificationTheorems

end SexpProg

