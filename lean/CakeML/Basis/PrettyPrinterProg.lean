import CakeML.Basis.Pure.Mlprettyprinter
import CakeML.Basis.IntProg

noncomputable section
open Classical
namespace PrettyPrinterProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open IntProg std_prelude mlprettyprinter
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: rename_pp_list = pp_list -/
def rename_pp_list (f : α → pp_data) := pp_list f
/- HOL4: rename_pp_bool = pp_bool -/
def rename_pp_bool := pp_bool
/- HOL4: rename_pp_char = pp_char -/
def rename_pp_char := pp_char
/- HOL4: rename_pp_string = pp_string -/
def rename_pp_string := pp_string
/- HOL4: rename_pp_app_list = pp_app_list -/
def rename_pp_app_list (f : α → pp_data) := pp_app_list f
/- HOL4: ∀a0 a1.
    escape_str_app_list_side a0 a1 ⇔
    ∀x3_v3_.
      (str_findi (λx1_v1_. IS_SOME (char_escape_seq x1_v1_)) a0 a1 = NONE ⇒
       a0 + (strlen a1 − a0) ≤ strlen a1 ∧ a0 ≤ strlen a1) ∧
      (str_findi (λx2_v1_. IS_SOME (char_escape_seq x2_v1_)) a0 a1 = SOME x3_v3_ ⇒
       (((T ∧ a0 + (x3_v3_ − a0) ≤ strlen a1) ∧ x3_v3_ < strlen a1) ∧ a0 ≤ x3_v3_) ∧
       escape_str_app_list_side (x3_v3_ + 1) a1) -/
def escape_str_app_list_side (i : Nat) (s : mlstring) : Prop :=
  match str_findi (fun c => IS_SOME (char_escape_seq c)) i s with
  | none => i + (strlen s - i) ≤ strlen s ∧ i ≤ strlen s
  | some j =>
    if i ≤ j ∧ j < strlen s then
      i + (j - i) ≤ strlen s ∧ escape_str_app_list_side (j + 1) s
    else False
termination_by strlen s - i
decreasing_by omega
/- HOL4: DEFAULT_v_v Default_Type = Conv (SOME (TypeStamp «Default_type» 7 0)) [] -/
def DEFAULT_v_v (_ : default_type) := Conv (some (TypeStamp (mlit "Default_type") 7 0)) []
/- HOL4: ∀v. DEFAULT_TYPE_TYPE Default_Type v ⇔ v = Conv (SOME (TypeStamp «Default_type» 7 0)) [] -/
def DEFAULT_TYPE_TYPE (d : default_type) (x : v) := x = DEFAULT_v_v d
/- HOL4: ∀b a. PP_DATA_v (PP_Data b a) = Conv (SOME (TypeStamp «Pp_data» 6 0)) [BOOL_v b; APP_LIST_v STRING_v a] -/
def PP_DATA_v : pp_data → v
  | .PP_Data b a => Conv (some (TypeStamp (mlit "Pp_data") 6 0)) [BOOL_v b,APP_LIST_v STRING_v a]
/- HOL4: ∀x_2_x1_1_ x_1_x1_2_ v.
    PP_DATA_TYPE (PP_Data x_2_x1_1_ x_1_x1_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Pp_data» 6 0)) [v1_1; v1_2] ∧ BOOL x_2_x1_1_ v1_1 ∧
      APP_LIST_TYPE STRING_TYPE x_1_x1_2_ v1_2 -/
def PP_DATA_TYPE : pp_data → v → Prop
  | .PP_Data b a, w => ∃ x y, w = Conv (some (TypeStamp (mlit "Pp_data") 6 0)) [x,y] ∧ BOOL b x ∧ APP_LIST_TYPE STRING_TYPE a y
/- HOL4: PP_DATA_TYPE pp_fun pp_fun_v -/
def pp_fun_v := PP_DATA_v pp_fun
/- HOL4: ∀po. pp_fun_refs po = [] -/
def pp_fun_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure pp_funOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: pp_fun_po -/
def pp_fun_po := (Classical.choice (inferInstance : Nonempty pp_funOracle)).fn
/- HOL4: PrettyPrinterProg_env = write_cons «Pp_data» (2,TypeStamp «Pp_data» 6 0) empty_env -/
def PrettyPrinterProg_env : sem_env v :=
  write_cons (mlit "Pp_data") (2,TypeStamp (mlit "Pp_data") 6 0) empty_env
/- HOL4: PrettyPrinterProg_env_0 = write_cons «Default_type» (0,TypeStamp «Default_type» 7 0) PrettyPrinterProg_env -/
def PrettyPrinterProg_env_0 : sem_env v :=
  write_cons (mlit "Default_type") (0,TypeStamp (mlit "Default_type") 7 0) PrettyPrinterProg_env
/- HOL4: app_intersperse_v =
  Recclosure (merge_env empty_env (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))
    [(«app_intersperse»,«v5»,
      Fun «v6»
        (Mat (Var (Short «v6»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Nil»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
             Mat (Var (Short «v3»))
               [(Pcon (SOME (Short «[]»)) [],Var (Short «v4»));
                (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                 Con (SOME (Short «Append»))
                   [Con (SOME (Short «Append»))
                      [Var (Short «v4»);
                       Con (SOME (Short «List»))
                         [Con (SOME (Short «::»)) [Var (Short «v5»); Con (SOME (Short «[]»)) []]]];
                    App Opapp
                      [App Opapp [Var (Short «app_intersperse»); Var (Short «v5»)];
                       Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]]])])]))] «app_intersperse» -/
def app_intersperse_v : v :=
  Recclosure (merge_env empty_env (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env))) [((mlit "app_intersperse"),(mlit "v5"), ast.Fun (mlit "v6") (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "Nil"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Var (Short (mlit "v4"))), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Append"))) [ast.Con (some (Short (mlit "Append"))) [ast.Var (Short (mlit "v4")), ast.Con (some (Short (mlit "List"))) [ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v5")), ast.Con (some (Short (mlit "[]"))) []]]], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "app_intersperse")), ast.Var (Short (mlit "v5"))], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]]])])]))] (mlit "app_intersperse")
/- HOL4: PrettyPrinterProg_env_1 = write «app_intersperse» app_intersperse_v empty_env -/
def PrettyPrinterProg_env_1 : sem_env v :=
  write (mlit "app_intersperse") app_intersperse_v empty_env
/- HOL4: app_list_wrap_v =
  Closure (merge_env PrettyPrinterProg_env_1 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))
    «v1»
    (Fun «v3»
       (Fun «v2»
          (Con (SOME (Short «Append»))
             [Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []]];
              Con (SOME (Short «Append»))
                [Var (Short «v3»);
                 Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]]]]))) -/
def app_list_wrap_v : v :=
  Closure (merge_env PrettyPrinterProg_env_1 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env))) (mlit "v1") (ast.Fun (mlit "v3") (ast.Fun (mlit "v2") (ast.Con (some (Short (mlit "Append"))) [ast.Con (some (Short (mlit "List"))) [ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v1")), ast.Con (some (Short (mlit "[]"))) []]], ast.Con (some (Short (mlit "Append"))) [ast.Var (Short (mlit "v3")), ast.Con (some (Short (mlit "List"))) [ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Con (some (Short (mlit "[]"))) []]]]])))
/- HOL4: PrettyPrinterProg_env_2 = write «app_list_wrap» app_list_wrap_v PrettyPrinterProg_env_1 -/
def PrettyPrinterProg_env_2 : sem_env v :=
  write (mlit "app_list_wrap") app_list_wrap_v PrettyPrinterProg_env_1
/- HOL4: pp_paren_contents_v =
  Closure (merge_env PrettyPrinterProg_env_2 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))
    «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Pp_data»)) [Pvar «v2»; Pvar «v1»],
         If (Var (Short «v2»))
           (App Opapp
              [App Opapp [App Opapp [Var (Short «app_list_wrap»); Lit (StrLit «(»)]; Var (Short «v1»)];
               Lit (StrLit «)»)]) (Var (Short «v1»)))]) -/
def pp_paren_contents_v : v :=
  Closure (merge_env PrettyPrinterProg_env_2 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env))) (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Pp_data"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.Var (Short (mlit "v2"))) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "app_list_wrap")), ast.Lit (ast.StrLit (mlit "("))], ast.Var (Short (mlit "v1"))], ast.Lit (ast.StrLit (mlit ")"))]) (ast.Var (Short (mlit "v1"))))])
/- HOL4: PrettyPrinterProg_env_3 = write «pp_paren_contents» pp_paren_contents_v PrettyPrinterProg_env_2 -/
def PrettyPrinterProg_env_3 : sem_env v :=
  write (mlit "pp_paren_contents") pp_paren_contents_v PrettyPrinterProg_env_2
/- HOL4: escape_str_app_list_v =
  Recclosure (merge_env PrettyPrinterProg_env_3 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))
    [(«escape_str_app_list»,«v4»,
      Fun «v5»
        (Mat
           (App Opapp
              [App Opapp
                 [App Opapp
                    [Var (Long «String» (Short «findi»));
                     Fun «v1»
                       (App Opapp
                          [Var (Long «Option» (Short «isSome»));
                           App Opapp [Var (Long «String» (Short «char_escape_seq»)); Var (Short «v1»)]])];
                  Var (Short «v4»)]; Var (Short «v5»)])
           [(Pcon (SOME (Short «None»)) [],
             Con (SOME (Short «List»))
               [Con (SOME (Short «::»))
                  [App CopyStrStr
                     [Var (Short «v5»); Var (Short «v4»);
                      App (Arith Sub IntT) [App Strlen [Var (Short «v5»)]; Var (Short «v4»)]];
                   Con (SOME (Short «[]»)) []]]);
            (Pcon (SOME (Short «Some»)) [Pvar «v3»],
             Con (SOME (Short «Append»))
               [Con (SOME (Short «List»))
                  [Con (SOME (Short «::»))
                     [App CopyStrStr
                        [Var (Short «v5»); Var (Short «v4»); App (Arith Sub IntT) [Var (Short «v3»); Var (Short «v4»)]];
                      Con (SOME (Short «::»))
                        [Mat
                           (App Opapp
                              [Var (Long «String» (Short «char_escape_seq»));
                               App Strsub [Var (Short «v5»); Var (Short «v3»)]])
                           [(Pcon (SOME (Short «None»)) [],Lit (StrLit «»));
                            (Pcon (SOME (Short «Some»)) [Pvar «v2»],Var (Short «v2»))]; Con (SOME (Short «[]»)) []]]];
                App Opapp
                  [App Opapp
                     [Var (Short «escape_str_app_list»); App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]];
                   Var (Short «v5»)]])]))] «escape_str_app_list» -/
def escape_str_app_list_v : v :=
  Recclosure (merge_env PrettyPrinterProg_env_3 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env))) [((mlit "escape_str_app_list"),(mlit "v4"), ast.Fun (mlit "v5") (ast.Mat (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "String") (Short (mlit "findi"))), ast.Fun (mlit "v1") (ast.App Opapp [ast.Var (Long (mlit "Option") (Short (mlit "isSome"))), ast.App Opapp [ast.Var (Long (mlit "String") (Short (mlit "char_escape_seq"))), ast.Var (Short (mlit "v1"))]])], ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v5"))]) [(ast.Pcon (some (Short (mlit "None"))) [], ast.Con (some (Short (mlit "List"))) [ast.Con (some (Short (mlit "::"))) [ast.App CopyStrStr [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.App (ast.Arith ast.Sub IntT) [ast.App Strlen [ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v4"))]], ast.Con (some (Short (mlit "[]"))) []]]), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v3")], ast.Con (some (Short (mlit "Append"))) [ast.Con (some (Short (mlit "List"))) [ast.Con (some (Short (mlit "::"))) [ast.App CopyStrStr [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v4"))]], ast.Con (some (Short (mlit "::"))) [ast.Mat (ast.App Opapp [ast.Var (Long (mlit "String") (Short (mlit "char_escape_seq"))), ast.App Strsub [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v3"))]]) [(ast.Pcon (some (Short (mlit "None"))) [],ast.Lit (ast.StrLit (mlit ""))), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v2")],ast.Var (Short (mlit "v2")))], ast.Con (some (Short (mlit "[]"))) []]]], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "escape_str_app_list")), ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]], ast.Var (Short (mlit "v5"))]])]))] (mlit "escape_str_app_list")
/- HOL4: PrettyPrinterProg_env_4 = write «escape_str_app_list» escape_str_app_list_v PrettyPrinterProg_env_3 -/
def PrettyPrinterProg_env_4 : sem_env v :=
  write (mlit "escape_str_app_list") escape_str_app_list_v PrettyPrinterProg_env_3
/- HOL4: pp_contents_v =
  Closure
    (merge_env empty_env
       (merge_env PrettyPrinterProg_env_4 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))) «v3»
    (Mat (Var (Short «v3»)) [(Pcon (SOME (Short «Pp_data»)) [Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def pp_contents_v : v :=
  Closure (merge_env empty_env (merge_env PrettyPrinterProg_env_4 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))) (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Pp_data"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v1")))])
/- HOL4: PrettyPrinterProg_env_5 = write «toAppList» pp_contents_v empty_env -/
def PrettyPrinterProg_env_5 : sem_env v :=
  write (mlit "toAppList") pp_contents_v empty_env
/- HOL4: pp_no_parens_v =
  Closure
    (merge_env PrettyPrinterProg_env_5
       (merge_env PrettyPrinterProg_env_4 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))) «v1»
    (Con (SOME (Short «Pp_data»))
       [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
        App Opapp [Var (Short «toAppList»); Var (Short «v1»)]]) -/
def pp_no_parens_v : v :=
  Closure (merge_env PrettyPrinterProg_env_5 (merge_env PrettyPrinterProg_env_4 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))) (mlit "v1") (ast.Con (some (Short (mlit "Pp_data"))) [ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)], ast.App Opapp [ast.Var (Short (mlit "toAppList")), ast.Var (Short (mlit "v1"))]])
/- HOL4: PrettyPrinterProg_env_6 = write «no_parens» pp_no_parens_v PrettyPrinterProg_env_5 -/
def PrettyPrinterProg_env_6 : sem_env v :=
  write (mlit "no_parens") pp_no_parens_v PrettyPrinterProg_env_5
/- HOL4: pp_token_v =
  Closure
    (merge_env PrettyPrinterProg_env_6
       (merge_env PrettyPrinterProg_env_4 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))) «v1»
    (Con (SOME (Short «Pp_data»))
       [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
        Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []]]]) -/
def pp_token_v : v :=
  Closure (merge_env PrettyPrinterProg_env_6 (merge_env PrettyPrinterProg_env_4 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))) (mlit "v1") (ast.Con (some (Short (mlit "Pp_data"))) [ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)], ast.Con (some (Short (mlit "List"))) [ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v1")), ast.Con (some (Short (mlit "[]"))) []]]])
/- HOL4: PrettyPrinterProg_env_7 = write «token» pp_token_v PrettyPrinterProg_env_6 -/
def PrettyPrinterProg_env_7 : sem_env v :=
  write (mlit "token") pp_token_v PrettyPrinterProg_env_6
/- HOL4: pp_paren_tuple_v =
  Closure
    (merge_env PrettyPrinterProg_env_7
       (merge_env PrettyPrinterProg_env_4 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))) «v1»
    (Con (SOME (Short «Pp_data»))
       [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
        App Opapp
          [App Opapp
             [App Opapp [Var (Short «app_list_wrap»); Lit (StrLit «(»)];
              App Opapp
                [App Opapp [Var (Short «app_intersperse»); Lit (StrLit «, »)];
                 App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «toAppList»)]; Var (Short «v1»)]]];
           Lit (StrLit «)»)]]) -/
def pp_paren_tuple_v : v :=
  Closure (merge_env PrettyPrinterProg_env_7 (merge_env PrettyPrinterProg_env_4 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))) (mlit "v1") (ast.Con (some (Short (mlit "Pp_data"))) [ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "app_list_wrap")), ast.Lit (ast.StrLit (mlit "("))], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "app_intersperse")), ast.Lit (ast.StrLit (mlit ", "))], ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "List") (Short (mlit "map"))), ast.Var (Short (mlit "toAppList"))], ast.Var (Short (mlit "v1"))]]], ast.Lit (ast.StrLit (mlit ")"))]])
/- HOL4: PrettyPrinterProg_env_8 = write «tuple» pp_paren_tuple_v PrettyPrinterProg_env_7 -/
def PrettyPrinterProg_env_8 : sem_env v :=
  write (mlit "tuple") pp_paren_tuple_v PrettyPrinterProg_env_7
/- HOL4: pp_spaced_block_v =
  Closure
    (merge_env PrettyPrinterProg_env_8
       (merge_env PrettyPrinterProg_env_4 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))) «v1»
    (Con (SOME (Short «Pp_data»))
       [App (Test (Compare Gt) IntT) [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v1»)]; Lit (IntLit 1)];
        App Opapp
          [App Opapp [Var (Short «app_intersperse»); Lit (StrLit « »)];
           App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «pp_paren_contents»)]; Var (Short «v1»)]]]) -/
def pp_spaced_block_v : v :=
  Closure (merge_env PrettyPrinterProg_env_8 (merge_env PrettyPrinterProg_env_4 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))) (mlit "v1") (ast.Con (some (Short (mlit "Pp_data"))) [ast.App (ast.Test (ast.Compare ast.Gt) IntT) [ast.App Opapp [ast.Var (Long (mlit "List") (Short (mlit "length"))), ast.Var (Short (mlit "v1"))], ast.Lit (ast.IntLit 1)], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "app_intersperse")), ast.Lit (ast.StrLit (mlit " "))], ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "List") (Short (mlit "map"))), ast.Var (Short (mlit "pp_paren_contents"))], ast.Var (Short (mlit "v1"))]]])
/- HOL4: PrettyPrinterProg_env_9 = write «spaced_block» pp_spaced_block_v PrettyPrinterProg_env_8 -/
def PrettyPrinterProg_env_9 : sem_env v :=
  write (mlit "spaced_block") pp_spaced_block_v PrettyPrinterProg_env_8
/- HOL4: pp_app_block_v =
  Closure
    (merge_env PrettyPrinterProg_env_9
       (merge_env PrettyPrinterProg_env_4 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))) «v1»
    (Fun «v2»
       (App Opapp
          [Var (Short «spaced_block»);
           Con (SOME (Short «::»)) [App Opapp [Var (Short «token»); Var (Short «v1»)]; Var (Short «v2»)]])) -/
def pp_app_block_v : v :=
  Closure (merge_env PrettyPrinterProg_env_9 (merge_env PrettyPrinterProg_env_4 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))) (mlit "v1") (ast.Fun (mlit "v2") (ast.App Opapp [ast.Var (Short (mlit "spaced_block")), ast.Con (some (Short (mlit "::"))) [ast.App Opapp [ast.Var (Short (mlit "token")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))]]))
/- HOL4: PrettyPrinterProg_env_10 = write «app_block» pp_app_block_v PrettyPrinterProg_env_9 -/
def PrettyPrinterProg_env_10 : sem_env v :=
  write (mlit "app_block") pp_app_block_v PrettyPrinterProg_env_9
/- HOL4: pp_val_eq_v =
  Closure
    (merge_env PrettyPrinterProg_env_10
       (merge_env PrettyPrinterProg_env_4 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))) «v1»
    (Fun «v2»
       (Fun «v4»
          (Fun «v3»
             (Con (SOME (Short «Pp_data»))
                [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                 Con (SOME (Short «Append»))
                   [Con (SOME (Short «List»))
                      [Con (SOME (Short «::»))
                         [Lit (StrLit «val »);
                          Con (SOME (Short «::»))
                            [Var (Short «v1»); Con (SOME (Short «::»)) [Lit (StrLit « = »); Con (SOME (Short «[]»)) []]]]];
                    Con (SOME (Short «Append»))
                      [App Opapp [Var (Short «toAppList»); App Opapp [Var (Short «v2»); Var (Short «v4»)]];
                       Con (SOME (Short «List»))
                         [Con (SOME (Short «::»))
                            [Lit (StrLit «: »);
                             Con (SOME (Short «::»))
                               [Var (Short «v3»);
                                Con (SOME (Short «::»)) [Lit (StrLit «\n»); Con (SOME (Short «[]»)) []]]]]]]])))) -/
def pp_val_eq_v : v :=
  Closure (merge_env PrettyPrinterProg_env_10 (merge_env PrettyPrinterProg_env_4 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))) (mlit "v1") (ast.Fun (mlit "v2") (ast.Fun (mlit "v4") (ast.Fun (mlit "v3") (ast.Con (some (Short (mlit "Pp_data"))) [ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)], ast.Con (some (Short (mlit "Append"))) [ast.Con (some (Short (mlit "List"))) [ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.StrLit (mlit "val ")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v1")), ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.StrLit (mlit " = ")), ast.Con (some (Short (mlit "[]"))) []]]]], ast.Con (some (Short (mlit "Append"))) [ast.App Opapp [ast.Var (Short (mlit "toAppList")), ast.App Opapp [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v4"))]], ast.Con (some (Short (mlit "List"))) [ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.StrLit (mlit ": ")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v3")), ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.StrLit (mlit "\n")), ast.Con (some (Short (mlit "[]"))) []]]]]]]]))))
/- HOL4: PrettyPrinterProg_env_11 = write «val_eq» pp_val_eq_v PrettyPrinterProg_env_10 -/
def PrettyPrinterProg_env_11 : sem_env v :=
  write (mlit "val_eq") pp_val_eq_v PrettyPrinterProg_env_10
/- HOL4: pp_val_eq_v_0 =
  Closure
    (merge_env PrettyPrinterProg_env_11
       (merge_env PrettyPrinterProg_env_4 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))) «v1»
    (Fun «v2»
       (Fun «v4»
          (Fun «v3»
             (Con (SOME (Short «Pp_data»))
                [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                 Con (SOME (Short «Append»))
                   [Con (SOME (Short «List»))
                      [Con (SOME (Short «::»))
                         [Lit (StrLit «val »);
                          Con (SOME (Short «::»))
                            [Var (Short «v1»); Con (SOME (Short «::»)) [Lit (StrLit « = »); Con (SOME (Short «[]»)) []]]]];
                    Con (SOME (Short «Append»))
                      [App Opapp [Var (Short «toAppList»); App Opapp [Var (Short «v2»); Var (Short «v4»)]];
                       Con (SOME (Short «List»))
                         [Con (SOME (Short «::»))
                            [Lit (StrLit «: »);
                             Con (SOME (Short «::»))
                               [Var (Short «v3»);
                                Con (SOME (Short «::»)) [Lit (StrLit «\n»); Con (SOME (Short «[]»)) []]]]]]]])))) -/
def pp_val_eq_v_0 : v :=
  Closure (merge_env PrettyPrinterProg_env_11 (merge_env PrettyPrinterProg_env_4 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))) (mlit "v1") (ast.Fun (mlit "v2") (ast.Fun (mlit "v4") (ast.Fun (mlit "v3") (ast.Con (some (Short (mlit "Pp_data"))) [ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)], ast.Con (some (Short (mlit "Append"))) [ast.Con (some (Short (mlit "List"))) [ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.StrLit (mlit "val ")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v1")), ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.StrLit (mlit " = ")), ast.Con (some (Short (mlit "[]"))) []]]]], ast.Con (some (Short (mlit "Append"))) [ast.App Opapp [ast.Var (Short (mlit "toAppList")), ast.App Opapp [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v4"))]], ast.Con (some (Short (mlit "List"))) [ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.StrLit (mlit ": ")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v3")), ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.StrLit (mlit "\n")), ast.Con (some (Short (mlit "[]"))) []]]]]]]]))))
/- HOL4: PrettyPrinterProg_env_12 = write «val_eq» pp_val_eq_v_0 PrettyPrinterProg_env_11 -/
def PrettyPrinterProg_env_12 : sem_env v :=
  write (mlit "val_eq") pp_val_eq_v_0 PrettyPrinterProg_env_11
/- HOL4: pp_val_hidden_type_v =
  Closure
    (merge_env PrettyPrinterProg_env_12
       (merge_env PrettyPrinterProg_env_4 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))) «v1»
    (Fun «v2»
       (Con (SOME (Short «Pp_data»))
          [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
           Con (SOME (Short «List»))
             [Con (SOME (Short «::»))
                [Lit (StrLit «val »);
                 Con (SOME (Short «::»))
                   [Var (Short «v1»);
                    Con (SOME (Short «::»))
                      [Lit (StrLit « <not printable> : »);
                       Con (SOME (Short «::»))
                         [Var (Short «v2»); Con (SOME (Short «::»)) [Lit (StrLit «\n»); Con (SOME (Short «[]»)) []]]]]]]])) -/
def pp_val_hidden_type_v : v :=
  Closure (merge_env PrettyPrinterProg_env_12 (merge_env PrettyPrinterProg_env_4 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))) (mlit "v1") (ast.Fun (mlit "v2") (ast.Con (some (Short (mlit "Pp_data"))) [ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)], ast.Con (some (Short (mlit "List"))) [ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.StrLit (mlit "val ")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v1")), ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.StrLit (mlit " <not printable> : ")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.StrLit (mlit "\n")), ast.Con (some (Short (mlit "[]"))) []]]]]]]]))
/- HOL4: PrettyPrinterProg_env_13 = write «val_hidden_type» pp_val_hidden_type_v PrettyPrinterProg_env_12 -/
def PrettyPrinterProg_env_13 : sem_env v :=
  write (mlit "val_hidden_type") pp_val_hidden_type_v PrettyPrinterProg_env_12
/- HOL4: pp_failure_message_v =
  Closure
    (merge_env PrettyPrinterProg_env_13
       (merge_env PrettyPrinterProg_env_4 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))) «v1»
    (Con (SOME (Short «Pp_data»))
       [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
        Con (SOME (Short «List»))
          [Con (SOME (Short «::»))
             [Lit (StrLit «<failure: »);
              Con (SOME (Short «::»))
                [Var (Short «v1»); Con (SOME (Short «::»)) [Lit (StrLit «>\n»); Con (SOME (Short «[]»)) []]]]]]) -/
def pp_failure_message_v : v :=
  Closure (merge_env PrettyPrinterProg_env_13 (merge_env PrettyPrinterProg_env_4 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))) (mlit "v1") (ast.Con (some (Short (mlit "Pp_data"))) [ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)], ast.Con (some (Short (mlit "List"))) [ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.StrLit (mlit "<failure: ")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v1")), ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.StrLit (mlit ">\n")), ast.Con (some (Short (mlit "[]"))) []]]]]])
/- HOL4: PrettyPrinterProg_env_14 = write «failure_message» pp_failure_message_v PrettyPrinterProg_env_13 -/
def PrettyPrinterProg_env_14 : sem_env v :=
  write (mlit "failure_message") pp_failure_message_v PrettyPrinterProg_env_13
/- HOL4: pp_unprintable_v =
  Closure
    (merge_env PrettyPrinterProg_env_14
       (merge_env PrettyPrinterProg_env_4 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))) «v1»
    (Con (SOME (Short «Pp_data»))
       [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
        Con (SOME (Short «List»))
          [Con (SOME (Short «::»))
             [Lit (StrLit «<val of unprintable type »);
              Con (SOME (Short «::»))
                [Var (Short «v1»); Con (SOME (Short «::»)) [Lit (StrLit «>»); Con (SOME (Short «[]»)) []]]]]]) -/
def pp_unprintable_v : v :=
  Closure (merge_env PrettyPrinterProg_env_14 (merge_env PrettyPrinterProg_env_4 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))) (mlit "v1") (ast.Con (some (Short (mlit "Pp_data"))) [ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)], ast.Con (some (Short (mlit "List"))) [ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.StrLit (mlit "<val of unprintable type ")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v1")), ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.StrLit (mlit ">")), ast.Con (some (Short (mlit "[]"))) []]]]]])
/- HOL4: PrettyPrinterProg_env_15 = write «unprintable» pp_unprintable_v PrettyPrinterProg_env_14 -/
def PrettyPrinterProg_env_15 : sem_env v :=
  write (mlit "unprintable") pp_unprintable_v PrettyPrinterProg_env_14
/- HOL4: pp_list_v =
  Closure
    (merge_env PrettyPrinterProg_env_15
       (merge_env PrettyPrinterProg_env_4 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))) «v2»
    (Fun «v3»
       (Con (SOME (Short «Pp_data»))
          [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
           App Opapp
             [App Opapp
                [App Opapp [Var (Short «app_list_wrap»); Lit (StrLit «[»)];
                 App Opapp
                   [App Opapp [Var (Short «app_intersperse»); Lit (StrLit «; »)];
                    App Opapp
                      [App Opapp
                         [Var (Long «List» (Short «map»));
                          Fun «v1» (App Opapp [Var (Short «toAppList»); App Opapp [Var (Short «v2»); Var (Short «v1»)]])];
                       Var (Short «v3»)]]]; Lit (StrLit «]»)]])) -/
def pp_list_v : v :=
  Closure (merge_env PrettyPrinterProg_env_15 (merge_env PrettyPrinterProg_env_4 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))) (mlit "v2") (ast.Fun (mlit "v3") (ast.Con (some (Short (mlit "Pp_data"))) [ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "app_list_wrap")), ast.Lit (ast.StrLit (mlit "["))], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "app_intersperse")), ast.Lit (ast.StrLit (mlit "; "))], ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "List") (Short (mlit "map"))), ast.Fun (mlit "v1") (ast.App Opapp [ast.Var (Short (mlit "toAppList")), ast.App Opapp [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]])], ast.Var (Short (mlit "v3"))]]], ast.Lit (ast.StrLit (mlit "]"))]]))
/- HOL4: PrettyPrinterProg_env_16 = write «pp_list» pp_list_v PrettyPrinterProg_env_15 -/
def PrettyPrinterProg_env_16 : sem_env v :=
  write (mlit "pp_list") pp_list_v PrettyPrinterProg_env_15
/- HOL4: pp_bool_v =
  Closure
    (merge_env PrettyPrinterProg_env_16
       (merge_env PrettyPrinterProg_env_4 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))) «v1»
    (Con (SOME (Short «Pp_data»))
       [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
        Con (SOME (Short «List»))
          [Con (SOME (Short «::»))
             [If (Var (Short «v1»)) (Lit (StrLit «True»)) (Lit (StrLit «False»)); Con (SOME (Short «[]»)) []]]]) -/
def pp_bool_v : v :=
  Closure (merge_env PrettyPrinterProg_env_16 (merge_env PrettyPrinterProg_env_4 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))) (mlit "v1") (ast.Con (some (Short (mlit "Pp_data"))) [ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)], ast.Con (some (Short (mlit "List"))) [ast.Con (some (Short (mlit "::"))) [ast.If (ast.Var (Short (mlit "v1"))) (ast.Lit (ast.StrLit (mlit "True"))) (ast.Lit (ast.StrLit (mlit "False"))), ast.Con (some (Short (mlit "[]"))) []]]])
/- HOL4: PrettyPrinterProg_env_17 = write «pp_bool» pp_bool_v PrettyPrinterProg_env_16 -/
def PrettyPrinterProg_env_17 : sem_env v :=
  write (mlit "pp_bool") pp_bool_v PrettyPrinterProg_env_16
/- HOL4: pp_char_v =
  Closure
    (merge_env PrettyPrinterProg_env_17
       (merge_env PrettyPrinterProg_env_4 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))) «v2»
    (Con (SOME (Short «Pp_data»))
       [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
        Con (SOME (Short «List»))
          [Con (SOME (Short «::»))
             [Lit (StrLit «#\"»);
              Con (SOME (Short «::»))
                [Mat (App Opapp [Var (Long «String» (Short «char_escape_seq»)); Var (Short «v2»)])
                   [(Pcon (SOME (Short «None»)) [],
                     App Implode [Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]]);
                    (Pcon (SOME (Short «Some»)) [Pvar «v1»],Var (Short «v1»))];
                 Con (SOME (Short «::»)) [Lit (StrLit «\"»); Con (SOME (Short «[]»)) []]]]]]) -/
def pp_char_v : v :=
  Closure (merge_env PrettyPrinterProg_env_17 (merge_env PrettyPrinterProg_env_4 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))) (mlit "v2") (ast.Con (some (Short (mlit "Pp_data"))) [ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)], ast.Con (some (Short (mlit "List"))) [ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.StrLit (mlit "#\"")), ast.Con (some (Short (mlit "::"))) [ast.Mat (ast.App Opapp [ast.Var (Long (mlit "String") (Short (mlit "char_escape_seq"))), ast.Var (Short (mlit "v2"))]) [(ast.Pcon (some (Short (mlit "None"))) [], ast.App Implode [ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Con (some (Short (mlit "[]"))) []]]), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v1")))], ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.StrLit (mlit "\"")), ast.Con (some (Short (mlit "[]"))) []]]]]])
/- HOL4: PrettyPrinterProg_env_18 = write «pp_char» pp_char_v PrettyPrinterProg_env_17 -/
def PrettyPrinterProg_env_18 : sem_env v :=
  write (mlit "pp_char") pp_char_v PrettyPrinterProg_env_17
/- HOL4: pp_string_v =
  Closure
    (merge_env PrettyPrinterProg_env_18
       (merge_env PrettyPrinterProg_env_4 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))) «v1»
    (Con (SOME (Short «Pp_data»))
       [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
        App Opapp
          [App Opapp
             [App Opapp [Var (Short «app_list_wrap»); Lit (StrLit «\"»)];
              App Opapp [App Opapp [Var (Short «escape_str_app_list»); Lit (IntLit 0)]; Var (Short «v1»)]];
           Lit (StrLit «\"»)]]) -/
def pp_string_v : v :=
  Closure (merge_env PrettyPrinterProg_env_18 (merge_env PrettyPrinterProg_env_4 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))) (mlit "v1") (ast.Con (some (Short (mlit "Pp_data"))) [ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "app_list_wrap")), ast.Lit (ast.StrLit (mlit "\""))], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "escape_str_app_list")), ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit "v1"))]], ast.Lit (ast.StrLit (mlit "\""))]])
/- HOL4: PrettyPrinterProg_env_19 = write «pp_string» pp_string_v PrettyPrinterProg_env_18 -/
def PrettyPrinterProg_env_19 : sem_env v :=
  write (mlit "pp_string") pp_string_v PrettyPrinterProg_env_18
/- HOL4: pp_app_list_v =
  Recclosure
    (merge_env PrettyPrinterProg_env_19
       (merge_env PrettyPrinterProg_env_4 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env))))
    [(«pp_app_list»,«v4»,
      Fun «v5»
        (Mat (Var (Short «v5»))
           [(Pcon (SOME (Short «List»)) [Pvar «v1»],
             App Opapp
               [App Opapp [Var (Short «app_block»); Lit (StrLit «List»)];
                Con (SOME (Short «::»))
                  [App Opapp [App Opapp [Var (Short «pp_list»); Var (Short «v4»)]; Var (Short «v1»)];
                   Con (SOME (Short «[]»)) []]]);
            (Pcon (SOME (Short «Append»)) [Pvar «v3»; Pvar «v2»],
             App Opapp
               [App Opapp [Var (Short «app_block»); Lit (StrLit «Append»)];
                Con (SOME (Short «::»))
                  [App Opapp [App Opapp [Var (Short «pp_app_list»); Var (Short «v4»)]; Var (Short «v3»)];
                   Con (SOME (Short «::»))
                     [App Opapp [App Opapp [Var (Short «pp_app_list»); Var (Short «v4»)]; Var (Short «v2»)];
                      Con (SOME (Short «[]»)) []]]]);
            (Pcon (SOME (Short «Nil»)) [],App Opapp [Var (Short «token»); Lit (StrLit «Nil»)])]))] «pp_app_list» -/
def pp_app_list_v : v :=
  Recclosure (merge_env PrettyPrinterProg_env_19 (merge_env PrettyPrinterProg_env_4 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))) [((mlit "pp_app_list"),(mlit "v4"), ast.Fun (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "List"))) [ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "app_block")), ast.Lit (ast.StrLit (mlit "List"))], ast.Con (some (Short (mlit "::"))) [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "pp_list")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v1"))], ast.Con (some (Short (mlit "[]"))) []]]), (ast.Pcon (some (Short (mlit "Append"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "app_block")), ast.Lit (ast.StrLit (mlit "Append"))], ast.Con (some (Short (mlit "::"))) [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "pp_app_list")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.Con (some (Short (mlit "::"))) [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "pp_app_list")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v2"))], ast.Con (some (Short (mlit "[]"))) []]]]), (ast.Pcon (some (Short (mlit "Nil"))) [],ast.App Opapp [ast.Var (Short (mlit "token")), ast.Lit (ast.StrLit (mlit "Nil"))])]))] (mlit "pp_app_list")
/- HOL4: PrettyPrinterProg_env_20 = write «pp_app_list» pp_app_list_v PrettyPrinterProg_env_19 -/
def PrettyPrinterProg_env_20 : sem_env v :=
  write (mlit "pp_app_list") pp_app_list_v PrettyPrinterProg_env_19
/- HOL4: pp_pp_data_v =
  Closure
    (merge_env PrettyPrinterProg_env_20
       (merge_env PrettyPrinterProg_env_4 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Pp_data»)) [Pvar «v2»; Pvar «v1»],
         App Opapp
           [App Opapp [Var (Short «app_block»); Lit (StrLit «PP_Data»)];
            Con (SOME (Short «::»))
              [App Opapp [Var (Short «pp_bool»); Var (Short «v2»)];
               Con (SOME (Short «::»))
                 [App Opapp [App Opapp [Var (Short «pp_app_list»); Var (Short «pp_string»)]; Var (Short «v1»)];
                  Con (SOME (Short «[]»)) []]]])]) -/
def pp_pp_data_v : v :=
  Closure (merge_env PrettyPrinterProg_env_20 (merge_env PrettyPrinterProg_env_4 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))) (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Pp_data"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "app_block")), ast.Lit (ast.StrLit (mlit "PP_Data"))], ast.Con (some (Short (mlit "::"))) [ast.App Opapp [ast.Var (Short (mlit "pp_bool")), ast.Var (Short (mlit "v2"))], ast.Con (some (Short (mlit "::"))) [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "pp_app_list")), ast.Var (Short (mlit "pp_string"))], ast.Var (Short (mlit "v1"))], ast.Con (some (Short (mlit "[]"))) []]]])])
/- HOL4: PrettyPrinterProg_env_21 = write «pp_pp_data» pp_pp_data_v PrettyPrinterProg_env_20 -/
def PrettyPrinterProg_env_21 : sem_env v :=
  write (mlit "pp_pp_data") pp_pp_data_v PrettyPrinterProg_env_20
/- HOL4: pp_default_type_v =
  Closure
    (merge_env PrettyPrinterProg_env_21
       (merge_env PrettyPrinterProg_env_4 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))) «v1»
    (App Opapp [Var (Short «token»); Lit (StrLit «<val of default type: this should be impossible>»)]) -/
def pp_default_type_v : v :=
  Closure (merge_env PrettyPrinterProg_env_21 (merge_env PrettyPrinterProg_env_4 (merge_env PrettyPrinterProg_env_0 (merge_env IntProg_env_34 init_env)))) (mlit "v1") (ast.App Opapp [ast.Var (Short (mlit "token")), ast.Lit (ast.StrLit (mlit "<val of default type: this should be impossible>"))])
/- HOL4: PrettyPrinterProg_env_22 = write «pp_default_type» pp_default_type_v PrettyPrinterProg_env_21 -/
def PrettyPrinterProg_env_22 : sem_env v :=
  write (mlit "pp_default_type") pp_default_type_v PrettyPrinterProg_env_21
/- HOL4: PrettyPrinterProg_env_23 = merge_env PrettyPrinterProg_env_22 PrettyPrinterProg_env_0 -/
def PrettyPrinterProg_env_23 : sem_env v :=
  merge_env PrettyPrinterProg_env_22 PrettyPrinterProg_env_0
/- HOL4: PrettyPrinterProg_env_24 = write_mod «PrettyPrinter» PrettyPrinterProg_env_23 IntProg_env_34 -/
def PrettyPrinterProg_env_24 : sem_env v :=
  write_mod (mlit "PrettyPrinter") PrettyPrinterProg_env_23 IntProg_env_34
/- HOL4: pp_exn_v =
  Closure (merge_env PrettyPrinterProg_env_24 init_env) «v1»
    (App Opapp [Var (Long «PrettyPrinter» (Short «token»)); Lit (StrLit «<exn>»)]) -/
def pp_exn_v : v :=
  Closure (merge_env PrettyPrinterProg_env_24 init_env) (mlit "v1") (ast.App Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "token"))), ast.Lit (ast.StrLit (mlit "<exn>"))])
/- HOL4: PrettyPrinterProg_env_25 = write «pp_exn» pp_exn_v PrettyPrinterProg_env_24 -/
def PrettyPrinterProg_env_25 : sem_env v :=
  write (mlit "pp_exn") pp_exn_v PrettyPrinterProg_env_24
/- HOL4: pp_unit_v =
  Closure (merge_env PrettyPrinterProg_env_25 init_env) «v1»
    (App Opapp [Var (Long «PrettyPrinter» (Short «token»)); Lit (StrLit «()»)]) -/
def pp_unit_v : v :=
  Closure (merge_env PrettyPrinterProg_env_25 init_env) (mlit "v1") (ast.App Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "token"))), ast.Lit (ast.StrLit (mlit "()"))])
/- HOL4: PrettyPrinterProg_env_26 = write «pp_unit» pp_unit_v PrettyPrinterProg_env_25 -/
def PrettyPrinterProg_env_26 : sem_env v :=
  write (mlit "pp_unit") pp_unit_v PrettyPrinterProg_env_25
/- HOL4: pp_vector_v =
  Closure (merge_env PrettyPrinterProg_env_26 init_env) «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Vector.fromList»)];
           Con (SOME (Short «::»))
             [App Opapp
                [App Opapp [Var (Long «PrettyPrinter» (Short «pp_list»)); Var (Short «v1»)];
                 App Opapp [Var (Long «Vector» (Short «toList»)); Var (Short «v2»)]]; Con (SOME (Short «[]»)) []]])) -/
def pp_vector_v : v :=
  Closure (merge_env PrettyPrinterProg_env_26 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Vector.fromList"))], ast.Con (some (Short (mlit "::"))) [ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "pp_list"))), ast.Var (Short (mlit "v1"))], ast.App Opapp [ast.Var (Long (mlit "Vector") (Short (mlit "toList"))), ast.Var (Short (mlit "v2"))]], ast.Con (some (Short (mlit "[]"))) []]]))
/- HOL4: PrettyPrinterProg_env_27 = write «pp_vector» pp_vector_v PrettyPrinterProg_env_26 -/
def PrettyPrinterProg_env_27 : sem_env v :=
  write (mlit "pp_vector") pp_vector_v PrettyPrinterProg_env_26
/- HOL4: rename_pp_list_v =
  Closure (merge_env PrettyPrinterProg_env_27 init_env) «v1_x_»
    (App Opapp [Var (Long «PrettyPrinter» (Short «pp_list»)); Var (Short «v1_x_»)]) -/
def rename_pp_list_v : v :=
  Closure (merge_env PrettyPrinterProg_env_27 init_env) (mlit "v1_x_") (ast.App Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "pp_list"))), ast.Var (Short (mlit "v1_x_"))])
/- HOL4: PrettyPrinterProg_env_28 = write «pp_list» rename_pp_list_v PrettyPrinterProg_env_27 -/
def PrettyPrinterProg_env_28 : sem_env v :=
  write (mlit "pp_list") rename_pp_list_v PrettyPrinterProg_env_27
/- HOL4: rename_pp_bool_v =
  Closure (merge_env PrettyPrinterProg_env_28 init_env) «v1_x_»
    (App Opapp [Var (Long «PrettyPrinter» (Short «pp_bool»)); Var (Short «v1_x_»)]) -/
def rename_pp_bool_v : v :=
  Closure (merge_env PrettyPrinterProg_env_28 init_env) (mlit "v1_x_") (ast.App Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "pp_bool"))), ast.Var (Short (mlit "v1_x_"))])
/- HOL4: PrettyPrinterProg_env_29 = write «pp_bool» rename_pp_bool_v PrettyPrinterProg_env_28 -/
def PrettyPrinterProg_env_29 : sem_env v :=
  write (mlit "pp_bool") rename_pp_bool_v PrettyPrinterProg_env_28
/- HOL4: rename_pp_char_v =
  Closure (merge_env PrettyPrinterProg_env_29 init_env) «v1_x_»
    (App Opapp [Var (Long «PrettyPrinter» (Short «pp_char»)); Var (Short «v1_x_»)]) -/
def rename_pp_char_v : v :=
  Closure (merge_env PrettyPrinterProg_env_29 init_env) (mlit "v1_x_") (ast.App Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "pp_char"))), ast.Var (Short (mlit "v1_x_"))])
/- HOL4: PrettyPrinterProg_env_30 = write «pp_char» rename_pp_char_v PrettyPrinterProg_env_29 -/
def PrettyPrinterProg_env_30 : sem_env v :=
  write (mlit "pp_char") rename_pp_char_v PrettyPrinterProg_env_29
/- HOL4: rename_pp_string_v =
  Closure (merge_env PrettyPrinterProg_env_30 init_env) «v1_x_»
    (App Opapp [Var (Long «PrettyPrinter» (Short «pp_string»)); Var (Short «v1_x_»)]) -/
def rename_pp_string_v : v :=
  Closure (merge_env PrettyPrinterProg_env_30 init_env) (mlit "v1_x_") (ast.App Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "pp_string"))), ast.Var (Short (mlit "v1_x_"))])
/- HOL4: PrettyPrinterProg_env_31 = write «pp_string» rename_pp_string_v PrettyPrinterProg_env_30 -/
def PrettyPrinterProg_env_31 : sem_env v :=
  write (mlit "pp_string") rename_pp_string_v PrettyPrinterProg_env_30
/- HOL4: rename_pp_app_list_v =
  Closure (merge_env PrettyPrinterProg_env_31 init_env) «v1_x_»
    (App Opapp [Var (Long «PrettyPrinter» (Short «pp_app_list»)); Var (Short «v1_x_»)]) -/
def rename_pp_app_list_v : v :=
  Closure (merge_env PrettyPrinterProg_env_31 init_env) (mlit "v1_x_") (ast.App Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "pp_app_list"))), ast.Var (Short (mlit "v1_x_"))])
/- HOL4: PrettyPrinterProg_env_32 = write «pp_app_list» rename_pp_app_list_v PrettyPrinterProg_env_31 -/
def PrettyPrinterProg_env_32 : sem_env v :=
  write (mlit "pp_app_list") rename_pp_app_list_v PrettyPrinterProg_env_31
/- HOL4: pp_ref_v =
  Closure (merge_env PrettyPrinterProg_env_32 init_env) «v1»
    (Fun «v2» (App Opapp [Var (Long «PrettyPrinter» (Short «token»)); Lit (StrLit «<ref>»)])) -/
def pp_ref_v : v :=
  Closure (merge_env PrettyPrinterProg_env_32 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.App Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "token"))), ast.Lit (ast.StrLit (mlit "<ref>"))]))
/- HOL4: PrettyPrinterProg_env_33 = write «pp_ref» pp_ref_v PrettyPrinterProg_env_32 -/
def PrettyPrinterProg_env_33 : sem_env v :=
  write (mlit "pp_ref") pp_ref_v PrettyPrinterProg_env_32
/- HOL4: pp_array_v =
  Closure (merge_env PrettyPrinterProg_env_33 init_env) «v2»
    (Fun «v1» (App Opapp [Var (Long «PrettyPrinter» (Short «token»)); Lit (StrLit «<array>»)])) -/
def pp_array_v : v :=
  Closure (merge_env PrettyPrinterProg_env_33 init_env) (mlit "v2") (ast.Fun (mlit "v1") (ast.App Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "token"))), ast.Lit (ast.StrLit (mlit "<array>"))]))
/- HOL4: PrettyPrinterProg_env_34 = write «pp_array» pp_array_v PrettyPrinterProg_env_33 -/
def PrettyPrinterProg_env_34 : sem_env v :=
  write (mlit "pp_array") pp_array_v PrettyPrinterProg_env_33
/- HOL4: pp_word8array_v =
  Closure (merge_env PrettyPrinterProg_env_34 init_env) «v1»
    (App Opapp [Var (Long «PrettyPrinter» (Short «token»)); Lit (StrLit «<w8array>»)]) -/
def pp_word8array_v : v :=
  Closure (merge_env PrettyPrinterProg_env_34 init_env) (mlit "v1") (ast.App Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "token"))), ast.Lit (ast.StrLit (mlit "<w8array>"))])
/- HOL4: PrettyPrinterProg_env_35 = write «pp_word8array» pp_word8array_v PrettyPrinterProg_env_34 -/
def PrettyPrinterProg_env_35 : sem_env v :=
  write (mlit "pp_word8array") pp_word8array_v PrettyPrinterProg_env_34
/- HOL4: PrettyPrinterProg_env_36 = write «pp_fun» pp_fun_v PrettyPrinterProg_env_35 -/
def PrettyPrinterProg_env_36 : sem_env v :=
  write (mlit "pp_fun") pp_fun_v PrettyPrinterProg_env_35
/- HOL4: pp_int_v =
  Closure (merge_env PrettyPrinterProg_env_36 init_env) «v1»
    (App Opapp
       [Var (Long «PrettyPrinter» (Short «token»)); App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v1»)]]) -/
def pp_int_v : v :=
  Closure (merge_env PrettyPrinterProg_env_36 init_env) (mlit "v1") (ast.App Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "token"))), ast.App Opapp [ast.Var (Long (mlit "Int") (Short (mlit "toString"))), ast.Var (Short (mlit "v1"))]])
/- HOL4: PrettyPrinterProg_env_37 = write «pp_int» pp_int_v PrettyPrinterProg_env_36 -/
def PrettyPrinterProg_env_37 : sem_env v :=
  write (mlit "pp_int") pp_int_v PrettyPrinterProg_env_36
/- HOL4: pp_word8_v =
  Closure (merge_env PrettyPrinterProg_env_37 init_env) «v1»
    (App Opapp
       [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Word8.fromInt»)];
        Con (SOME (Short «::»))
          [App Opapp
             [Var (Short «pp_int»);
              Let (SOME «x») (App (FromTo (WordT W8) IntT) [Var (Short «v1»)])
                (If (App (Test (Compare Lt) IntT) [Var (Short «x»); Lit (IntLit 128)]) (Var (Short «x»))
                   (App (Arith Sub IntT) [Var (Short «x»); Lit (IntLit 256)]))]; Con (SOME (Short «[]»)) []]]) -/
def pp_word8_v : v :=
  Closure (merge_env PrettyPrinterProg_env_37 init_env) (mlit "v1") (ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Word8.fromInt"))], ast.Con (some (Short (mlit "::"))) [ast.App Opapp [ast.Var (Short (mlit "pp_int")), ast.Let (some (mlit "x")) (ast.App (ast.FromTo (WordT W8) IntT) [ast.Var (Short (mlit "v1"))]) (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "x")), ast.Lit (ast.IntLit 128)]) (ast.Var (Short (mlit "x"))) (ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "x")), ast.Lit (ast.IntLit 256)]))], ast.Con (some (Short (mlit "[]"))) []]])
/- HOL4: PrettyPrinterProg_env_38 = write «pp_word8» pp_word8_v PrettyPrinterProg_env_37 -/
def PrettyPrinterProg_env_38 : sem_env v :=
  write (mlit "pp_word8") pp_word8_v PrettyPrinterProg_env_37
/- HOL4: pp_word64_v =
  Closure (merge_env PrettyPrinterProg_env_38 init_env) «v1»
    (App Opapp
       [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Word64.fromInt»)];
        Con (SOME (Short «::»))
          [App Opapp
             [Var (Short «pp_int»);
              Let (SOME «x») (App (FromTo (WordT W64) IntT) [Var (Short «v1»)])
                (If (App (Test (Compare Lt) IntT) [Var (Short «x»); Lit (IntLit 9223372036854775808)]) (Var (Short «x»))
                   (App (Arith Sub IntT) [Var (Short «x»); Lit (IntLit 18446744073709551616)]))];
           Con (SOME (Short «[]»)) []]]) -/
def pp_word64_v : v :=
  Closure (merge_env PrettyPrinterProg_env_38 init_env) (mlit "v1") (ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Word64.fromInt"))], ast.Con (some (Short (mlit "::"))) [ast.App Opapp [ast.Var (Short (mlit "pp_int")), ast.Let (some (mlit "x")) (ast.App (ast.FromTo (WordT W64) IntT) [ast.Var (Short (mlit "v1"))]) (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "x")), ast.Lit (ast.IntLit 9223372036854775808)]) (ast.Var (Short (mlit "x"))) (ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "x")), ast.Lit (ast.IntLit 18446744073709551616)]))], ast.Con (some (Short (mlit "[]"))) []]])
/- HOL4: PrettyPrinterProg_env_39 = write «pp_word64» pp_word64_v PrettyPrinterProg_env_38 -/
def PrettyPrinterProg_env_39 : sem_env v :=
  write (mlit "pp_word64") pp_word64_v PrettyPrinterProg_env_38
/- HOL4: pp_option_v =
  Recclosure (merge_env PrettyPrinterProg_env_39 init_env)
    [(«pp_option»,«pp_'a»,
      Fun «x»
        (Mat (Var (Short «x»))
           [(Pcon (SOME (Short «None»)) [],
             App Opapp
               [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «None»)];
                Con (SOME (Short «[]»)) []]);
            (Pcon (SOME (Short «Some»)) [Pvar «x0»],
             App Opapp
               [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Some»)];
                Con (SOME (Short «::»)) [App Opapp [Var (Short «pp_'a»); Var (Short «x0»)]; Con (SOME (Short «[]»)) []]])]))]
    «pp_option» -/
def pp_option_v : v :=
  Recclosure (merge_env PrettyPrinterProg_env_39 init_env) [((mlit "pp_option"),(mlit "pp_'a"), ast.Fun (mlit "x") (ast.Mat (ast.Var (Short (mlit "x"))) [(ast.Pcon (some (Short (mlit "None"))) [], ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "None"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "x0")], ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Some"))], ast.Con (some (Short (mlit "::"))) [ast.App Opapp [ast.Var (Short (mlit "pp_'a")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "[]"))) []]])]))] (mlit "pp_option")
/- HOL4: PrettyPrinterProg_env_40 = write «pp_option» pp_option_v PrettyPrinterProg_env_39 -/
def PrettyPrinterProg_env_40 : sem_env v :=
  write (mlit "pp_option") pp_option_v PrettyPrinterProg_env_39
/- HOL4: pp_ordering_v =
  Recclosure (merge_env PrettyPrinterProg_env_40 init_env)
    [(«pp_ordering»,«x»,
      Mat (Var (Short «x»))
        [(Pcon (SOME (Short «Less»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Less»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Equal»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Equal»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Greater»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Greater»)];
             Con (SOME (Short «[]»)) []])])] «pp_ordering» -/
def pp_ordering_v : v :=
  Recclosure (merge_env PrettyPrinterProg_env_40 init_env) [((mlit "pp_ordering"),(mlit "x"), ast.Mat (ast.Var (Short (mlit "x"))) [(ast.Pcon (some (Short (mlit "Less"))) [], ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Less"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Equal"))) [], ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Equal"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Greater"))) [], ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Greater"))], ast.Con (some (Short (mlit "[]"))) []])])] (mlit "pp_ordering")
/- HOL4: PrettyPrinterProg_env_41 = write «pp_ordering» pp_ordering_v PrettyPrinterProg_env_40 -/
def PrettyPrinterProg_env_41 : sem_env v :=
  write (mlit "pp_ordering") pp_ordering_v PrettyPrinterProg_env_40
/- HOL4: pp_sum_v =
  Recclosure (merge_env PrettyPrinterProg_env_41 init_env)
    [(«pp_sum»,«pp_'a»,
      Fun «pp_'b»
        (Fun «x»
           (Mat (Var (Short «x»))
              [(Pcon (SOME (Short «Inl»)) [Pvar «x0»],
                App Opapp
                  [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Inl»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «pp_'a»); Var (Short «x0»)]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Inr»)) [Pvar «x0»],
                App Opapp
                  [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Inr»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «pp_'b»); Var (Short «x0»)]; Con (SOME (Short «[]»)) []]])])))] «pp_sum» -/
def pp_sum_v : v :=
  Recclosure (merge_env PrettyPrinterProg_env_41 init_env) [((mlit "pp_sum"),(mlit "pp_'a"), ast.Fun (mlit "pp_'b") (ast.Fun (mlit "x") (ast.Mat (ast.Var (Short (mlit "x"))) [(ast.Pcon (some (Short (mlit "Inl"))) [ast.Pvar (mlit "x0")], ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Inl"))], ast.Con (some (Short (mlit "::"))) [ast.App Opapp [ast.Var (Short (mlit "pp_'a")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "[]"))) []]]), (ast.Pcon (some (Short (mlit "Inr"))) [ast.Pvar (mlit "x0")], ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Inr"))], ast.Con (some (Short (mlit "::"))) [ast.App Opapp [ast.Var (Short (mlit "pp_'b")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "[]"))) []]])])))] (mlit "pp_sum")
/- HOL4: PrettyPrinterProg_env_42 = write «pp_sum» pp_sum_v PrettyPrinterProg_env_41 -/
def PrettyPrinterProg_env_42 : sem_env v :=
  write (mlit "pp_sum") pp_sum_v PrettyPrinterProg_env_41
/- HOL4: pp_app_list_v_0 =
  Recclosure (merge_env PrettyPrinterProg_env_42 init_env)
    [(«pp_app_list»,«pp_'a»,
      Fun «x»
        (Mat (Var (Short «x»))
           [(Pcon (SOME (Short «List»)) [Pvar «x0»],
             App Opapp
               [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «List»)];
                Con (SOME (Short «::»))
                  [App Opapp [App Opapp [Var (Short «pp_list»); Var (Short «pp_'a»)]; Var (Short «x0»)];
                   Con (SOME (Short «[]»)) []]]);
            (Pcon (SOME (Short «Append»)) [Pvar «x0»; Pvar «x1»],
             App Opapp
               [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Append»)];
                Con (SOME (Short «::»))
                  [App Opapp [App Opapp [Var (Short «pp_app_list»); Var (Short «pp_'a»)]; Var (Short «x0»)];
                   Con (SOME (Short «::»))
                     [App Opapp [App Opapp [Var (Short «pp_app_list»); Var (Short «pp_'a»)]; Var (Short «x1»)];
                      Con (SOME (Short «[]»)) []]]]);
            (Pcon (SOME (Short «Nil»)) [],
             App Opapp
               [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Nil»)];
                Con (SOME (Short «[]»)) []])]))] «pp_app_list» -/
def pp_app_list_v_0 : v :=
  Recclosure (merge_env PrettyPrinterProg_env_42 init_env) [((mlit "pp_app_list"),(mlit "pp_'a"), ast.Fun (mlit "x") (ast.Mat (ast.Var (Short (mlit "x"))) [(ast.Pcon (some (Short (mlit "List"))) [ast.Pvar (mlit "x0")], ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "List"))], ast.Con (some (Short (mlit "::"))) [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "pp_list")), ast.Var (Short (mlit "pp_'a"))], ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "[]"))) []]]), (ast.Pcon (some (Short (mlit "Append"))) [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Append"))], ast.Con (some (Short (mlit "::"))) [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "pp_app_list")), ast.Var (Short (mlit "pp_'a"))], ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "pp_app_list")), ast.Var (Short (mlit "pp_'a"))], ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]]]), (ast.Pcon (some (Short (mlit "Nil"))) [], ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Nil"))], ast.Con (some (Short (mlit "[]"))) []])]))] (mlit "pp_app_list")
/- HOL4: PrettyPrinterProg_env_43 = write «pp_app_list» pp_app_list_v_0 PrettyPrinterProg_env_42 -/
def PrettyPrinterProg_env_43 : sem_env v :=
  write (mlit "pp_app_list") pp_app_list_v_0 PrettyPrinterProg_env_42
/- HOL4: ∀ffi po.
    PrettyPrinterProg_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 7; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := maxsmall_dec_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def PrettyPrinterProg_st (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {init_state x.1 with refs := [], next_type_stamp := 7, next_exn_stamp := 5, ptr_eq_oracle := maxsmall_dec_po x.2}
/- HOL4: ∀ffi po.
    PrettyPrinterProg_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 8; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := maxsmall_dec_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def PrettyPrinterProg_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {init_state x.1 with refs := [], next_type_stamp := 8, next_exn_stamp := 5, ptr_eq_oracle := maxsmall_dec_po x.2}
/- HOL4: ∀ffi po.
    PrettyPrinterProg_st_1 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 8; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := pp_fun_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def PrettyPrinterProg_st_1 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {init_state x.1 with refs := [], next_type_stamp := 8, next_exn_stamp := 5, ptr_eq_oracle := pp_fun_po x.2}

private structure TemporaryCode where
  temp_rename_pp_string_code : ast.exp
  temp_rename_pp_list_code : ast.exp
  temp_rename_pp_char_code : ast.exp
  temp_rename_pp_bool_code : ast.exp
  temp_rename_pp_app_list_code : ast.exp
  temp_pp_word8array_code : ast.exp
  temp_pp_word8_code : ast.exp
  temp_pp_word64_code : ast.exp
  temp_pp_vector_code : ast.exp
  temp_pp_val_hidden_type_code : ast.exp
  temp_pp_val_eq_code : ast.exp
  temp_pp_unprintable_code : ast.exp
  temp_pp_unit_code : ast.exp
  temp_pp_token_code : ast.exp
  temp_pp_string_code : ast.exp
  temp_pp_spaced_block_code : ast.exp
  temp_pp_ref_code : ast.exp
  temp_pp_pp_data_code : ast.exp
  temp_pp_paren_tuple_code : ast.exp
  temp_pp_paren_contents_code : ast.exp
  temp_pp_no_parens_code : ast.exp
  temp_pp_list_code : ast.exp
  temp_pp_int_code : ast.exp
  temp_pp_fun_code : ast.exp
  temp_pp_failure_message_code : ast.exp
  temp_pp_exn_code : ast.exp
  temp_pp_default_type_code : ast.exp
  temp_pp_contents_code : ast.exp
  temp_pp_char_code : ast.exp
  temp_pp_bool_code : ast.exp
  temp_pp_array_code : ast.exp
  temp_pp_app_block_code : ast.exp
  temp_app_list_wrap_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: PrettyPrinterProg$@temp____rename_pp_string_code____ : exp -/
def temp_rename_pp_string_code : ast.exp := temporaryCode.temp_rename_pp_string_code
/- HOL4: PrettyPrinterProg$@temp____rename_pp_list_code____ : exp -/
def temp_rename_pp_list_code : ast.exp := temporaryCode.temp_rename_pp_list_code
/- HOL4: PrettyPrinterProg$@temp____rename_pp_char_code____ : exp -/
def temp_rename_pp_char_code : ast.exp := temporaryCode.temp_rename_pp_char_code
/- HOL4: PrettyPrinterProg$@temp____rename_pp_bool_code____ : exp -/
def temp_rename_pp_bool_code : ast.exp := temporaryCode.temp_rename_pp_bool_code
/- HOL4: PrettyPrinterProg$@temp____rename_pp_app_list_code____ : exp -/
def temp_rename_pp_app_list_code : ast.exp := temporaryCode.temp_rename_pp_app_list_code
/- HOL4: PrettyPrinterProg$@temp____pp_word8array_code____ : exp -/
def temp_pp_word8array_code : ast.exp := temporaryCode.temp_pp_word8array_code
/- HOL4: PrettyPrinterProg$@temp____pp_word8_code____ : exp -/
def temp_pp_word8_code : ast.exp := temporaryCode.temp_pp_word8_code
/- HOL4: PrettyPrinterProg$@temp____pp_word64_code____ : exp -/
def temp_pp_word64_code : ast.exp := temporaryCode.temp_pp_word64_code
/- HOL4: PrettyPrinterProg$@temp____pp_vector_code____ : exp -/
def temp_pp_vector_code : ast.exp := temporaryCode.temp_pp_vector_code
/- HOL4: PrettyPrinterProg$@temp____pp_val_hidden_type_code____ : exp -/
def temp_pp_val_hidden_type_code : ast.exp := temporaryCode.temp_pp_val_hidden_type_code
/- HOL4: PrettyPrinterProg$@temp____pp_val_eq_code____ : exp -/
def temp_pp_val_eq_code : ast.exp := temporaryCode.temp_pp_val_eq_code
/- HOL4: PrettyPrinterProg$@temp____pp_unprintable_code____ : exp -/
def temp_pp_unprintable_code : ast.exp := temporaryCode.temp_pp_unprintable_code
/- HOL4: PrettyPrinterProg$@temp____pp_unit_code____ : exp -/
def temp_pp_unit_code : ast.exp := temporaryCode.temp_pp_unit_code
/- HOL4: PrettyPrinterProg$@temp____pp_token_code____ : exp -/
def temp_pp_token_code : ast.exp := temporaryCode.temp_pp_token_code
/- HOL4: PrettyPrinterProg$@temp____pp_string_code____ : exp -/
def temp_pp_string_code : ast.exp := temporaryCode.temp_pp_string_code
/- HOL4: PrettyPrinterProg$@temp____pp_spaced_block_code____ : exp -/
def temp_pp_spaced_block_code : ast.exp := temporaryCode.temp_pp_spaced_block_code
/- HOL4: PrettyPrinterProg$@temp____pp_ref_code____ : exp -/
def temp_pp_ref_code : ast.exp := temporaryCode.temp_pp_ref_code
/- HOL4: PrettyPrinterProg$@temp____pp_pp_data_code____ : exp -/
def temp_pp_pp_data_code : ast.exp := temporaryCode.temp_pp_pp_data_code
/- HOL4: PrettyPrinterProg$@temp____pp_paren_tuple_code____ : exp -/
def temp_pp_paren_tuple_code : ast.exp := temporaryCode.temp_pp_paren_tuple_code
/- HOL4: PrettyPrinterProg$@temp____pp_paren_contents_code____ : exp -/
def temp_pp_paren_contents_code : ast.exp := temporaryCode.temp_pp_paren_contents_code
/- HOL4: PrettyPrinterProg$@temp____pp_no_parens_code____ : exp -/
def temp_pp_no_parens_code : ast.exp := temporaryCode.temp_pp_no_parens_code
/- HOL4: PrettyPrinterProg$@temp____pp_list_code____ : exp -/
def temp_pp_list_code : ast.exp := temporaryCode.temp_pp_list_code
/- HOL4: PrettyPrinterProg$@temp____pp_int_code____ : exp -/
def temp_pp_int_code : ast.exp := temporaryCode.temp_pp_int_code
/- HOL4: PrettyPrinterProg$@temp____pp_fun_code____ : exp -/
def temp_pp_fun_code : ast.exp := temporaryCode.temp_pp_fun_code
/- HOL4: PrettyPrinterProg$@temp____pp_failure_message_code____ : exp -/
def temp_pp_failure_message_code : ast.exp := temporaryCode.temp_pp_failure_message_code
/- HOL4: PrettyPrinterProg$@temp____pp_exn_code____ : exp -/
def temp_pp_exn_code : ast.exp := temporaryCode.temp_pp_exn_code
/- HOL4: PrettyPrinterProg$@temp____pp_default_type_code____ : exp -/
def temp_pp_default_type_code : ast.exp := temporaryCode.temp_pp_default_type_code
/- HOL4: PrettyPrinterProg$@temp____pp_contents_code____ : exp -/
def temp_pp_contents_code : ast.exp := temporaryCode.temp_pp_contents_code
/- HOL4: PrettyPrinterProg$@temp____pp_char_code____ : exp -/
def temp_pp_char_code : ast.exp := temporaryCode.temp_pp_char_code
/- HOL4: PrettyPrinterProg$@temp____pp_bool_code____ : exp -/
def temp_pp_bool_code : ast.exp := temporaryCode.temp_pp_bool_code
/- HOL4: PrettyPrinterProg$@temp____pp_array_code____ : exp -/
def temp_pp_array_code : ast.exp := temporaryCode.temp_pp_array_code
/- HOL4: PrettyPrinterProg$@temp____pp_app_block_code____ : exp -/
def temp_pp_app_block_code : ast.exp := temporaryCode.temp_pp_app_block_code
/- HOL4: PrettyPrinterProg$@temp____app_list_wrap_code____ : exp -/
def temp_app_list_wrap_code : ast.exp := temporaryCode.temp_app_list_wrap_code


/- HOL4: !i s. escape_str_app_list_side i s <=> i <= strlen s -/
theorem escape_str_app_list_side_thm : ∀ i s, escape_str_app_list_side i s ↔ i ≤ strlen s := by
  intro i s
  induction i using escape_str_app_list_side.induct s <;>
    rw [escape_str_app_list_side] <;> simp_all <;> first | omega | grind [str_findi_range]

end PrettyPrinterProg
