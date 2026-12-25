import CakeML.Candle.Overloading.MlKernel.MlHolKernelProg
import CakeML.Candle.Overloading.Monadic.HolKernelPmatch
import CakeML.Aux.M15PartB.Parser

noncomputable section
open Classical
namespace ml_cyclicityCheckerProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ml_monad_translatorBase set_sep
open basisProg (basisProg_env_9)
open TextIOProg (raw_stdin_po)
open overloading_ml_hol_kernel_funsProg overloading_ml_hol_kernelProg

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

/- HOL4: Definition parse_strlit_innards_def:
  parse_strlit_innards cs acc =
  (pmatch cs of
           (#"\"" ::cs) => SOME (REVERSE acc,cs)
         | (x::cs) =>
             parse_strlit_innards cs (x::acc)
         | [] => NONE) -/
def parse_strlit_innards : HOL.string → HOL.string → Option (HOL.string × HOL.string)
  | [], _ => none
  | x::cs, acc => if x = CHR 34 then some (acc.reverse,cs) else parse_strlit_innards cs (x::acc)

/- HOL4: ⊢ parse_strlit_innards_ind ⇔
  ∀P. (∀v17 v16.
         ((∀x1_vars_. STRING #"\"" x1_vars_ ≠ v17) ⇒
          (∀x3_p_1_ x2_p_2_. STRING x3_p_1_ x2_p_2_ = v17 ⇒ P x2_p_2_ (STRING x3_p_1_ v16)) ∧
          ((∀x5_p_1_ x4_p_2_. STRING x5_p_1_ x4_p_2_ ≠ v17) ⇒ "" = v17)) ⇒
         P v17 v16) ⇒
      ∀v17 v16. P v17 v16 -/
def parse_strlit_innards_ind : Prop :=
  ∀ P : HOL.string → HOL.string → Prop,
    (∀ cs acc, ((∀ xs, CHR 34 :: xs ≠ cs) →
      (∀ x xs, x::xs = cs → P xs (x::acc)) ∧ ((∀ x xs, x::xs ≠ cs) → [] = cs)) →
      P cs acc) → ∀ cs acc, P cs acc

/- HOL4: ⊢ ∀a0 a1.
    parse_strlit_innards_side a0 a1 ⇔
    (∀x1_vars_. STRING #"\"" x1_vars_ ≠ a0) ⇒
    (∀x3_p_1_ x2_p_2_. STRING x3_p_1_ x2_p_2_ = a0 ⇒ T ∧ parse_strlit_innards_side x2_p_2_ (STRING x3_p_1_ a1)) ∧
    ((∀x5_p_1_ x4_p_2_. STRING x5_p_1_ x4_p_2_ ≠ a0) ⇒ "" ≠ a0 ⇒ F) -/
def parse_strlit_innards_side : HOL.string → HOL.string → Prop
  | [], _ => True
  | x::cs, acc => x ≠ CHR 34 → parse_strlit_innards_side cs (x::acc)

/- HOL4: Definition parse_strlit_def:
  parse_strlit cs =
  (pmatch cs of
    (#"\"" :: cs) => parse_strlit_innards cs []
   | _ => NONE) -/
def parse_strlit : HOL.string → Option (HOL.string × HOL.string)
  | x::cs => if x = CHR 34 then parse_strlit_innards cs [] else none
  | [] => none

/- HOL4: ml_cyclicityCheckerProg$@temp____parse_strlit_code____ -/
opaque temp_parse_strlit_code : ast.exp

/- HOL4: ⊢ parse_strlit_innards_v =
  Recclosure (merge_env ml_hol_kernelProg_env_19 init_env)
    [(«parse_strlit_innards»,«v17»,
      Fun «v16»
        (Mat (Var (Short «v17»))
           [(Pcon (SOME (Short «::»)) [Plit (Char #"\""); Pvar «v3»],
             Con (SOME (Short «Some»))
               [Con NONE [App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v16»)]; Var (Short «v3»)]]);
            (Pcon (SOME (Short «::»)) [Pvar «v11»; Pvar «v10»],
             App Opapp
               [App Opapp [Var (Short «parse_strlit_innards»); Var (Short «v10»)];
                Con (SOME (Short «::»)) [Var (Short «v11»); Var (Short «v16»)]]);
            (Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) [])]))] «parse_strlit_innards» -/
def parse_strlit_innards_v : v :=
  Recclosure (merge_env ml_hol_kernelProg_env_19 init_env)
      [((mlit "parse_strlit_innards"),(mlit "v17"),
        Fun (mlit "v16")
          (Mat (ast.Ident («namespace».Short (mlit "v17")))
             [(Pcon (some («namespace».Short (mlit "::"))) [Plit (ast.Char (CHR 34)), Pvar (mlit "v3")],
               Con (some («namespace».Short (mlit "Some")))
                 [Con none [App Opapp [ast.Ident («namespace».Long (mlit "List") («namespace».Short (mlit "rev"))), ast.Ident («namespace».Short (mlit "v16"))], ast.Ident («namespace».Short (mlit "v3"))]]),
              (Pcon (some («namespace».Short (mlit "::"))) [Pvar (mlit "v11"), Pvar (mlit "v10")],
               App Opapp
                 [App Opapp [ast.Ident («namespace».Short (mlit "parse_strlit_innards")), ast.Ident («namespace».Short (mlit "v10"))],
                  Con (some («namespace».Short (mlit "::"))) [ast.Ident («namespace».Short (mlit "v11")), ast.Ident («namespace».Short (mlit "v16"))]]),
              (Pcon (some («namespace».Short (mlit "[]"))) [],Con (some («namespace».Short (mlit "None"))) [])]))] (mlit "parse_strlit_innards")

/- HOL4: ⊢ ml_cyclicityCheckerProg_env = write «parse_strlit_innards» parse_strlit_innards_v ml_hol_kernelProg_env_19 -/
def ml_cyclicityCheckerProg_env : sem_env v :=
  write (mlit "parse_strlit_innards") parse_strlit_innards_v ml_hol_kernelProg_env_19

/- HOL4: ⊢ parse_strlit_v =
  Closure (merge_env ml_cyclicityCheckerProg_env init_env) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Short «::»)) [Plit (Char #"\""); Pvar «v3»],
         App Opapp [App Opapp [Var (Short «parse_strlit_innards»); Var (Short «v3»)]; Con (SOME (Short «[]»)) []]);
        (Pvar «v6»,Con (SOME (Short «None»)) [])]) -/
def parse_strlit_v : v :=
  Closure (merge_env ml_cyclicityCheckerProg_env init_env) (mlit "v7")
      (Mat (ast.Ident («namespace».Short (mlit "v7")))
         [(Pcon (some («namespace».Short (mlit "::"))) [Plit (ast.Char (CHR 34)), Pvar (mlit "v3")],
           App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "parse_strlit_innards")), ast.Ident («namespace».Short (mlit "v3"))], Con (some («namespace».Short (mlit "[]"))) []]),
          (Pvar (mlit "v6"),Con (some («namespace».Short (mlit "None"))) [])])

/- HOL4: ⊢ ml_cyclicityCheckerProg_env_0 = write «parse_strlit» parse_strlit_v ml_cyclicityCheckerProg_env -/
def ml_cyclicityCheckerProg_env_0 : sem_env v :=
  write (mlit "parse_strlit") parse_strlit_v ml_cyclicityCheckerProg_env

/- HOL4: ⊢ parse_string_v =
  Recclosure (merge_env ml_cyclicityCheckerProg_env_0 init_env)
    [(«parse_string»,«cs»,
      Let (SOME « v0») (App Opapp [Var (Short «parse_strlit»); Var (Short «cs»)])
        (Mat (Var (Short « v0»))
           [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «Some»)) [Pcon NONE [Pvar «str»; Pvar «cs»]],
             Let (SOME « v1») (App Opapp [Var (Long «String» (Short «implode»)); Var (Short «str»)])
               (Let (SOME « v2») (Con NONE [Var (Short « v1»); Var (Short «cs»)])
                  (Con (SOME (Short «Some»)) [Var (Short « v2»)])))]))] «parse_string» -/
def parse_string_v : v :=
  Recclosure (merge_env ml_cyclicityCheckerProg_env_0 init_env)
      [((mlit "parse_string"),(mlit "cs"),
        Let (some (mlit " v0")) (App Opapp [ast.Ident («namespace».Short (mlit "parse_strlit")), ast.Ident («namespace».Short (mlit "cs"))])
          (Mat (ast.Ident («namespace».Short (mlit " v0")))
             [(Pcon (some («namespace».Short (mlit "None"))) [],Con (some («namespace».Short (mlit "None"))) []),
              (Pcon (some («namespace».Short (mlit "Some"))) [Pcon none [Pvar (mlit "str"), Pvar (mlit "cs")]],
               Let (some (mlit " v1")) (App Opapp [ast.Ident («namespace».Long (mlit "String") («namespace».Short (mlit "implode"))), ast.Ident («namespace».Short (mlit "str"))])
                 (Let (some (mlit " v2")) (Con none [ast.Ident («namespace».Short (mlit " v1")), ast.Ident («namespace».Short (mlit "cs"))])
                    (Con (some («namespace».Short (mlit "Some"))) [ast.Ident («namespace».Short (mlit " v2"))])))]))] (mlit "parse_string")

/- HOL4: ⊢ ml_cyclicityCheckerProg_env_1 = write «parse_string» parse_string_v ml_cyclicityCheckerProg_env_0 -/
def ml_cyclicityCheckerProg_env_1 : sem_env v :=
  write (mlit "parse_string") parse_string_v ml_cyclicityCheckerProg_env_0

/- HOL4: ⊢ parse_skip_space_v =
  Recclosure (merge_env ml_cyclicityCheckerProg_env_1 init_env)
    [(«parse_skip_space»,«l»,
      Mat (Var (Short «l»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «x»; Pvar «cs»],
          Let (SOME « v0») (App Opapp [Var (Long «Char» (Short «isSpace»)); Var (Short «x»)])
            (If (Var (Short « v0»)) (App Opapp [Var (Short «parse_skip_space»); Var (Short «cs»)])
               (Con (SOME (Short «::»)) [Var (Short «x»); Var (Short «cs»)])))])] «parse_skip_space» -/
def parse_skip_space_v : v :=
  Recclosure (merge_env ml_cyclicityCheckerProg_env_1 init_env)
      [((mlit "parse_skip_space"),(mlit "l"),
        Mat (ast.Ident («namespace».Short (mlit "l")))
          [(Pcon (some («namespace».Short (mlit "[]"))) [],Con (some («namespace».Short (mlit "[]"))) []),
           (Pcon (some («namespace».Short (mlit "::"))) [Pvar (mlit "x"), Pvar (mlit "cs")],
            Let (some (mlit " v0")) (App Opapp [ast.Ident («namespace».Long (mlit "Char") («namespace».Short (mlit "isSpace"))), ast.Ident («namespace».Short (mlit "x"))])
              (If (ast.Ident («namespace».Short (mlit " v0"))) (App Opapp [ast.Ident («namespace».Short (mlit "parse_skip_space")), ast.Ident («namespace».Short (mlit "cs"))])
                 (Con (some («namespace».Short (mlit "::"))) [ast.Ident («namespace».Short (mlit "x")), ast.Ident («namespace».Short (mlit "cs"))])))])] (mlit "parse_skip_space")

/- HOL4: ⊢ ml_cyclicityCheckerProg_env_2 = write «parse_skip_space» parse_skip_space_v ml_cyclicityCheckerProg_env_1 -/
def ml_cyclicityCheckerProg_env_2 : sem_env v :=
  write (mlit "parse_skip_space") parse_skip_space_v ml_cyclicityCheckerProg_env_1

/- HOL4: ⊢ parse_token_v =
  Recclosure (merge_env ml_cyclicityCheckerProg_env_2 init_env)
    [(«parse_token»,«token»,
      Fun «cs»
        (Mat (Var (Short «cs»))
           [(Pcon (SOME (Short «::»)) [Pvar «c»; Pvar «cs»],
             Let (SOME « v0») (App Opapp [App Opapp [Var (Short «=»); Var (Short «c»)]; Var (Short «token»)])
               (If (Var (Short « v0»)) (Con (SOME (Short «Some»)) [Var (Short «cs»)])
                  (Let (SOME « v1») (App Opapp [Var (Long «Char» (Short «isSpace»)); Var (Short «c»)])
                     (If (Var (Short « v1»))
                        (App Opapp [App Opapp [Var (Short «parse_token»); Var (Short «token»)]; Var (Short «cs»)])
                        (Con (SOME (Short «None»)) []))))); (Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) [])]))]
    «parse_token» -/
def parse_token_v : v :=
  Recclosure (merge_env ml_cyclicityCheckerProg_env_2 init_env)
      [((mlit "parse_token"),(mlit "token"),
        Fun (mlit "cs")
          (Mat (ast.Ident («namespace».Short (mlit "cs")))
             [(Pcon (some («namespace».Short (mlit "::"))) [Pvar (mlit "c"), Pvar (mlit "cs")],
               Let (some (mlit " v0")) (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "=")), ast.Ident («namespace».Short (mlit "c"))], ast.Ident («namespace».Short (mlit "token"))])
                 (If (ast.Ident («namespace».Short (mlit " v0"))) (Con (some («namespace».Short (mlit "Some"))) [ast.Ident («namespace».Short (mlit "cs"))])
                    (Let (some (mlit " v1")) (App Opapp [ast.Ident («namespace».Long (mlit "Char") («namespace».Short (mlit "isSpace"))), ast.Ident («namespace».Short (mlit "c"))])
                       (If (ast.Ident («namespace».Short (mlit " v1")))
                          (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "parse_token")), ast.Ident («namespace».Short (mlit "token"))], ast.Ident («namespace».Short (mlit "cs"))])
                          (Con (some («namespace».Short (mlit "None"))) []))))), (Pcon (some («namespace».Short (mlit "[]"))) [],Con (some («namespace».Short (mlit "None"))) [])]))]
      (mlit "parse_token")

/- HOL4: ⊢ ml_cyclicityCheckerProg_env_3 = write «parse_token» parse_token_v ml_cyclicityCheckerProg_env_2 -/
def ml_cyclicityCheckerProg_env_3 : sem_env v :=
  write (mlit "parse_token") parse_token_v ml_cyclicityCheckerProg_env_2

/- HOL4: ⊢ parse_list_innards_v =
  Recclosure (merge_env ml_cyclicityCheckerProg_env_3 init_env)
    [(«parse_list_innards»,«is_ordered»,
      Fun «parse_elem»
        (Fun «cs»
           (Fun «one_more_elem»
              (Fun «acc»
                 (Mat (Var (Short «cs»))
                    [(Pcon (SOME (Short «::»)) [Pvar «c»; Pvar «cs»],
                      Let (SOME « v0») (App Opapp [Var (Long «Char» (Short «isSpace»)); Var (Short «c»)])
                        (If (Var (Short « v0»))
                           (App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «parse_list_innards»); Var (Short «is_ordered»)];
                                        Var (Short «parse_elem»)]; Var (Short «cs»)]; Var (Short «one_more_elem»)];
                               Var (Short «acc»)])
                           (Let (SOME « v1») (App Opapp [App Opapp [Var (Short «=»); Var (Short «c»)]; Lit (Char #"]")])
                              (If (Var (Short « v1»))
                                 (If (Var (Short «one_more_elem»)) (Con (SOME (Short «None»)) [])
                                    (If (Var (Short «is_ordered»))
                                       (Let (SOME « v2»)
                                          (App Opapp [Var (Long «List» (Short «rev»)); Var (Short «acc»)])
                                          (Let (SOME « v3») (Con NONE [Var (Short « v2»); Var (Short «cs»)])
                                             (Con (SOME (Short «Some»)) [Var (Short « v3»)])))
                                       (Let (SOME « v4») (Con NONE [Var (Short «acc»); Var (Short «cs»)])
                                          (Con (SOME (Short «Some»)) [Var (Short « v4»)]))))
                                 (Let (SOME « v5») (Con (SOME (Short «::»)) [Var (Short «c»); Var (Short «cs»)])
                                    (Let (SOME « v6») (App Opapp [Var (Short «parse_elem»); Var (Short « v5»)])
                                       (Mat (Var (Short « v6»))
                                          [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                           (Pcon (SOME (Short «Some»)) [Pcon NONE [Pvar «elem»; Pvar «cs»]],
                                            Let (SOME « v7»)
                                              (App Opapp
                                                 [App Opapp [Var (Short «parse_token»); Lit (Char #";")];
                                                  Var (Short «cs»)])
                                              (Mat (Var (Short « v7»))
                                                 [(Pcon (SOME (Short «None»)) [],
                                                   Let (SOME « v8»)
                                                     (App Opapp
                                                        [App Opapp [Var (Short «parse_token»); Lit (Char #"]")];
                                                         Var (Short «cs»)])
                                                     (Mat (Var (Short « v8»))
                                                        [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                         (Pcon (SOME (Short «Some»)) [Pvar «cs»],
                                                          If (Var (Short «is_ordered»))
                                                            (Let (SOME « v9»)
                                                               (Con (SOME (Short «::»))
                                                                  [Var (Short «elem»); Var (Short «acc»)])
                                                               (Let (SOME « v10»)
                                                                  (App Opapp
                                                                     [Var (Long «List» (Short «rev»));
                                                                      Var (Short « v9»)])
                                                                  (Let (SOME « v11»)
                                                                     (Con NONE [Var (Short « v10»); Var (Short «cs»)])
                                                                     (Con (SOME (Short «Some»)) [Var (Short « v11»)]))))
                                                            (Let (SOME « v12»)
                                                               (Con (SOME (Short «::»))
                                                                  [Var (Short «elem»); Var (Short «acc»)])
                                                               (Let (SOME « v13»)
                                                                  (Con NONE [Var (Short « v12»); Var (Short «cs»)])
                                                                  (Con (SOME (Short «Some»)) [Var (Short « v13»)]))))]));
                                                  (Pcon (SOME (Short «Some»)) [Pvar «cs»],
                                                   Let (SOME « v15»)
                                                     (Con (SOME (Short «::»)) [Var (Short «elem»); Var (Short «acc»)])
                                                     (Let (SOME « v14») (Con (SOME (Short «True»)) [])
                                                        (App Opapp
                                                           [App Opapp
                                                              [App Opapp
                                                                 [App Opapp
                                                                    [App Opapp
                                                                       [Var (Short «parse_list_innards»);
                                                                        Var (Short «is_ordered»)];
                                                                     Var (Short «parse_elem»)]; Var (Short «cs»)];
                                                               Var (Short « v14»)]; Var (Short « v15»)])))]))])))))));
                     (Pcon (SOME (Short «[]»)) [],
                      If (Var (Short «one_more_elem»)) (Con (SOME (Short «None»)) [])
                        (If (Var (Short «is_ordered»))
                           (Let (SOME « v17») (Con (SOME (Short «[]»)) [])
                              (Let (SOME « v16») (App Opapp [Var (Long «List» (Short «rev»)); Var (Short «acc»)])
                                 (Let (SOME « v18») (Con NONE [Var (Short « v16»); Var (Short « v17»)])
                                    (Con (SOME (Short «Some»)) [Var (Short « v18»)]))))
                           (Let (SOME « v19») (Con (SOME (Short «[]»)) [])
                              (Let (SOME « v20») (Con NONE [Var (Short «acc»); Var (Short « v19»)])
                                 (Con (SOME (Short «Some»)) [Var (Short « v20»)])))))])))))] «parse_list_innards» -/
def parse_list_innards_v : v :=
  Recclosure (merge_env ml_cyclicityCheckerProg_env_3 init_env)
      [((mlit "parse_list_innards"),(mlit "is_ordered"),
        Fun (mlit "parse_elem")
          (Fun (mlit "cs")
             (Fun (mlit "one_more_elem")
                (Fun (mlit "acc")
                   (Mat (ast.Ident («namespace».Short (mlit "cs")))
                      [(Pcon (some («namespace».Short (mlit "::"))) [Pvar (mlit "c"), Pvar (mlit "cs")],
                        Let (some (mlit " v0")) (App Opapp [ast.Ident («namespace».Long (mlit "Char") («namespace».Short (mlit "isSpace"))), ast.Ident («namespace».Short (mlit "c"))])
                          (If (ast.Ident («namespace».Short (mlit " v0")))
                             (App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp [ast.Ident («namespace».Short (mlit "parse_list_innards")), ast.Ident («namespace».Short (mlit "is_ordered"))],
                                          ast.Ident («namespace».Short (mlit "parse_elem"))], ast.Ident («namespace».Short (mlit "cs"))], ast.Ident («namespace».Short (mlit "one_more_elem"))],
                                 ast.Ident («namespace».Short (mlit "acc"))])
                             (Let (some (mlit " v1")) (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "=")), ast.Ident («namespace».Short (mlit "c"))], Lit (ast.Char (CHR 93))])
                                (If (ast.Ident («namespace».Short (mlit " v1")))
                                   (If (ast.Ident («namespace».Short (mlit "one_more_elem"))) (Con (some («namespace».Short (mlit "None"))) [])
                                      (If (ast.Ident («namespace».Short (mlit "is_ordered")))
                                         (Let (some (mlit " v2"))
                                            (App Opapp [ast.Ident («namespace».Long (mlit "List") («namespace».Short (mlit "rev"))), ast.Ident («namespace».Short (mlit "acc"))])
                                            (Let (some (mlit " v3")) (Con none [ast.Ident («namespace».Short (mlit " v2")), ast.Ident («namespace».Short (mlit "cs"))])
                                               (Con (some («namespace».Short (mlit "Some"))) [ast.Ident («namespace».Short (mlit " v3"))])))
                                         (Let (some (mlit " v4")) (Con none [ast.Ident («namespace».Short (mlit "acc")), ast.Ident («namespace».Short (mlit "cs"))])
                                            (Con (some («namespace».Short (mlit "Some"))) [ast.Ident («namespace».Short (mlit " v4"))]))))
                                   (Let (some (mlit " v5")) (Con (some («namespace».Short (mlit "::"))) [ast.Ident («namespace».Short (mlit "c")), ast.Ident («namespace».Short (mlit "cs"))])
                                      (Let (some (mlit " v6")) (App Opapp [ast.Ident («namespace».Short (mlit "parse_elem")), ast.Ident («namespace».Short (mlit " v5"))])
                                         (Mat (ast.Ident («namespace».Short (mlit " v6")))
                                            [(Pcon (some («namespace».Short (mlit "None"))) [],Con (some («namespace».Short (mlit "None"))) []),
                                             (Pcon (some («namespace».Short (mlit "Some"))) [Pcon none [Pvar (mlit "elem"), Pvar (mlit "cs")]],
                                              Let (some (mlit " v7"))
                                                (App Opapp
                                                   [App Opapp [ast.Ident («namespace».Short (mlit "parse_token")), Lit (ast.Char (CHR 59))],
                                                    ast.Ident («namespace».Short (mlit "cs"))])
                                                (Mat (ast.Ident («namespace».Short (mlit " v7")))
                                                   [(Pcon (some («namespace».Short (mlit "None"))) [],
                                                     Let (some (mlit " v8"))
                                                       (App Opapp
                                                          [App Opapp [ast.Ident («namespace».Short (mlit "parse_token")), Lit (ast.Char (CHR 93))],
                                                           ast.Ident («namespace».Short (mlit "cs"))])
                                                       (Mat (ast.Ident («namespace».Short (mlit " v8")))
                                                          [(Pcon (some («namespace».Short (mlit "None"))) [],Con (some («namespace».Short (mlit "None"))) []),
                                                           (Pcon (some («namespace».Short (mlit "Some"))) [Pvar (mlit "cs")],
                                                            If (ast.Ident («namespace».Short (mlit "is_ordered")))
                                                              (Let (some (mlit " v9"))
                                                                 (Con (some («namespace».Short (mlit "::")))
                                                                    [ast.Ident («namespace».Short (mlit "elem")), ast.Ident («namespace».Short (mlit "acc"))])
                                                                 (Let (some (mlit " v10"))
                                                                    (App Opapp
                                                                       [ast.Ident («namespace».Long (mlit "List") («namespace».Short (mlit "rev"))),
                                                                        ast.Ident («namespace».Short (mlit " v9"))])
                                                                    (Let (some (mlit " v11"))
                                                                       (Con none [ast.Ident («namespace».Short (mlit " v10")), ast.Ident («namespace».Short (mlit "cs"))])
                                                                       (Con (some («namespace».Short (mlit "Some"))) [ast.Ident («namespace».Short (mlit " v11"))]))))
                                                              (Let (some (mlit " v12"))
                                                                 (Con (some («namespace».Short (mlit "::")))
                                                                    [ast.Ident («namespace».Short (mlit "elem")), ast.Ident («namespace».Short (mlit "acc"))])
                                                                 (Let (some (mlit " v13"))
                                                                    (Con none [ast.Ident («namespace».Short (mlit " v12")), ast.Ident («namespace».Short (mlit "cs"))])
                                                                    (Con (some («namespace».Short (mlit "Some"))) [ast.Ident («namespace».Short (mlit " v13"))]))))])),
                                                    (Pcon (some («namespace».Short (mlit "Some"))) [Pvar (mlit "cs")],
                                                     Let (some (mlit " v15"))
                                                       (Con (some («namespace».Short (mlit "::"))) [ast.Ident («namespace».Short (mlit "elem")), ast.Ident («namespace».Short (mlit "acc"))])
                                                       (Let (some (mlit " v14")) (Con (some («namespace».Short (mlit "True"))) [])
                                                          (App Opapp
                                                             [App Opapp
                                                                [App Opapp
                                                                   [App Opapp
                                                                      [App Opapp
                                                                         [ast.Ident («namespace».Short (mlit "parse_list_innards")),
                                                                          ast.Ident («namespace».Short (mlit "is_ordered"))],
                                                                       ast.Ident («namespace».Short (mlit "parse_elem"))], ast.Ident («namespace».Short (mlit "cs"))],
                                                                 ast.Ident («namespace».Short (mlit " v14"))], ast.Ident («namespace».Short (mlit " v15"))])))]))]))))))),
                       (Pcon (some («namespace».Short (mlit "[]"))) [],
                        If (ast.Ident («namespace».Short (mlit "one_more_elem"))) (Con (some («namespace».Short (mlit "None"))) [])
                          (If (ast.Ident («namespace».Short (mlit "is_ordered")))
                             (Let (some (mlit " v17")) (Con (some («namespace».Short (mlit "[]"))) [])
                                (Let (some (mlit " v16")) (App Opapp [ast.Ident («namespace».Long (mlit "List") («namespace».Short (mlit "rev"))), ast.Ident («namespace».Short (mlit "acc"))])
                                   (Let (some (mlit " v18")) (Con none [ast.Ident («namespace».Short (mlit " v16")), ast.Ident («namespace».Short (mlit " v17"))])
                                      (Con (some («namespace».Short (mlit "Some"))) [ast.Ident («namespace».Short (mlit " v18"))]))))
                             (Let (some (mlit " v19")) (Con (some («namespace».Short (mlit "[]"))) [])
                                (Let (some (mlit " v20")) (Con none [ast.Ident («namespace».Short (mlit "acc")), ast.Ident («namespace».Short (mlit " v19"))])
                                   (Con (some («namespace».Short (mlit "Some"))) [ast.Ident («namespace».Short (mlit " v20"))])))))])))))] (mlit "parse_list_innards")

/- HOL4: ⊢ ml_cyclicityCheckerProg_env_4 = write «parse_list_innards» parse_list_innards_v ml_cyclicityCheckerProg_env_3 -/
def ml_cyclicityCheckerProg_env_4 : sem_env v :=
  write (mlit "parse_list_innards") parse_list_innards_v ml_cyclicityCheckerProg_env_3

/- HOL4: ⊢ parse_list_v =
  Recclosure (merge_env ml_cyclicityCheckerProg_env_4 init_env)
    [(«parse_list»,«is_ordered»,
      Fun «parse_elem»
        (Fun «cs»
           (Mat (Var (Short «cs»))
              [(Pcon (SOME (Short «::»)) [Pvar «c»; Pvar «cs»],
                Let (SOME « v0») (App Opapp [Var (Long «Char» (Short «isSpace»)); Var (Short «c»)])
                  (If (Var (Short « v0»))
                     (App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «parse_list»); Var (Short «is_ordered»)]; Var (Short «parse_elem»)];
                         Var (Short «cs»)])
                     (Let (SOME « v1») (App Opapp [App Opapp [Var (Short «=»); Var (Short «c»)]; Lit (Char #"[")])
                        (If (Var (Short « v1»))
                           (Let (SOME « v3») (Con (SOME (Short «[]»)) [])
                              (Let (SOME « v2») (Con (SOME (Short «False»)) [])
                                 (App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp
                                             [App Opapp [Var (Short «parse_list_innards»); Var (Short «is_ordered»)];
                                              Var (Short «parse_elem»)]; Var (Short «cs»)]; Var (Short « v2»)];
                                     Var (Short « v3»)]))) (Con (SOME (Short «None»)) [])))));
               (Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) [])])))] «parse_list» -/
def parse_list_v : v :=
  Recclosure (merge_env ml_cyclicityCheckerProg_env_4 init_env)
      [((mlit "parse_list"),(mlit "is_ordered"),
        Fun (mlit "parse_elem")
          (Fun (mlit "cs")
             (Mat (ast.Ident («namespace».Short (mlit "cs")))
                [(Pcon (some («namespace».Short (mlit "::"))) [Pvar (mlit "c"), Pvar (mlit "cs")],
                  Let (some (mlit " v0")) (App Opapp [ast.Ident («namespace».Long (mlit "Char") («namespace».Short (mlit "isSpace"))), ast.Ident («namespace».Short (mlit "c"))])
                    (If (ast.Ident («namespace».Short (mlit " v0")))
                       (App Opapp
                          [App Opapp
                             [App Opapp [ast.Ident («namespace».Short (mlit "parse_list")), ast.Ident («namespace».Short (mlit "is_ordered"))], ast.Ident («namespace».Short (mlit "parse_elem"))],
                           ast.Ident («namespace».Short (mlit "cs"))])
                       (Let (some (mlit " v1")) (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "=")), ast.Ident («namespace».Short (mlit "c"))], Lit (ast.Char (CHR 91))])
                          (If (ast.Ident («namespace».Short (mlit " v1")))
                             (Let (some (mlit " v3")) (Con (some («namespace».Short (mlit "[]"))) [])
                                (Let (some (mlit " v2")) (Con (some («namespace».Short (mlit "False"))) [])
                                   (App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp [ast.Ident («namespace».Short (mlit "parse_list_innards")), ast.Ident («namespace».Short (mlit "is_ordered"))],
                                                ast.Ident («namespace».Short (mlit "parse_elem"))], ast.Ident («namespace».Short (mlit "cs"))], ast.Ident («namespace».Short (mlit " v2"))],
                                       ast.Ident («namespace».Short (mlit " v3"))]))) (Con (some («namespace».Short (mlit "None"))) []))))),
                 (Pcon (some («namespace».Short (mlit "[]"))) [],Con (some («namespace».Short (mlit "None"))) [])])))] (mlit "parse_list")

/- HOL4: ⊢ ml_cyclicityCheckerProg_env_5 = write «parse_list» parse_list_v ml_cyclicityCheckerProg_env_4 -/
def ml_cyclicityCheckerProg_env_5 : sem_env v :=
  write (mlit "parse_list") parse_list_v ml_cyclicityCheckerProg_env_4

/- HOL4: ⊢ parse_type_v =
  Recclosure (merge_env ml_cyclicityCheckerProg_env_5 init_env)
    [(«parse_type»,«cs»,
      Mat (Var (Short «cs»))
        [(Pcon (SOME (Short «::»))
            [Plit (Char #"T");
             Pcon (SOME (Short «::»))
               [Plit (Char #"y");
                Pcon (SOME (Short «::»))
                  [Plit (Char #"v");
                   Pcon (SOME (Short «::»))
                     [Plit (Char #"a");
                      Pcon (SOME (Short «::»))
                        [Plit (Char #"r"); Pcon (SOME (Short «::»)) [Plit (Char #" "); Pvar «cs»]]]]]],
          Let (SOME « v0») (App Opapp [Var (Short «parse_skip_space»); Var (Short «cs»)])
            (Let (SOME « v1») (App Opapp [Var (Short «parse_string»); Var (Short « v0»)])
               (Mat (Var (Short « v1»))
                  [(Pcon (SOME (Short «Some»)) [Pcon NONE [Pvar «name»; Pvar «cs»]],
                    Let (SOME « v2») (Con (SOME (Long «Kernel» (Short «Tyvar»))) [Var (Short «name»)])
                      (Let (SOME « v3») (Con NONE [Var (Short « v2»); Var (Short «cs»)])
                         (Con (SOME (Short «Some»)) [Var (Short « v3»)])));
                   (Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) [])])));
         (Pcon (SOME (Short «::»))
            [Plit (Char #"T");
             Pcon (SOME (Short «::»))
               [Plit (Char #"y");
                Pcon (SOME (Short «::»))
                  [Plit (Char #"a");
                   Pcon (SOME (Short «::»))
                     [Plit (Char #"p");
                      Pcon (SOME (Short «::»))
                        [Plit (Char #"p"); Pcon (SOME (Short «::»)) [Plit (Char #" "); Pvar «cs»]]]]]],
          Let (SOME « v4») (App Opapp [Var (Short «parse_skip_space»); Var (Short «cs»)])
            (Let (SOME « v5») (App Opapp [Var (Short «parse_string»); Var (Short « v4»)])
               (Mat (Var (Short « v5»))
                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                   (Pcon (SOME (Short «Some»)) [Pcon NONE [Pvar «name»; Pvar «cs»]],
                    Let (SOME « v6») (Con (SOME (Short «True»)) [])
                      (Let (SOME « v7»)
                         (App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «parse_list»); Var (Short « v6»)]; Var (Short «parse_type»)];
                             Var (Short «cs»)])
                         (Mat (Var (Short « v7»))
                            [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                             (Pcon (SOME (Short «Some»)) [Pcon NONE [Pvar «tylist»; Pvar «cs»]],
                              Let (SOME « v8»)
                                (Con (SOME (Long «Kernel» (Short «Tyapp»))) [Var (Short «name»); Var (Short «tylist»)])
                                (Let (SOME « v9») (Con NONE [Var (Short « v8»); Var (Short «cs»)])
                                   (Con (SOME (Short «Some»)) [Var (Short « v9»)])))])))])));
         (Pany,Con (SOME (Short «None»)) [])])] «parse_type» -/
def parse_type_v : v :=
  Recclosure (merge_env ml_cyclicityCheckerProg_env_5 init_env)
      [((mlit "parse_type"),(mlit "cs"),
        Mat (ast.Ident («namespace».Short (mlit "cs")))
          [(Pcon (some («namespace».Short (mlit "::")))
              [Plit (ast.Char (CHR 84)),
               Pcon (some («namespace».Short (mlit "::")))
                 [Plit (ast.Char (CHR 121)),
                  Pcon (some («namespace».Short (mlit "::")))
                    [Plit (ast.Char (CHR 118)),
                     Pcon (some («namespace».Short (mlit "::")))
                       [Plit (ast.Char (CHR 97)),
                        Pcon (some («namespace».Short (mlit "::")))
                          [Plit (ast.Char (CHR 114)), Pcon (some («namespace».Short (mlit "::"))) [Plit (ast.Char (CHR 32)), Pvar (mlit "cs")]]]]]],
            Let (some (mlit " v0")) (App Opapp [ast.Ident («namespace».Short (mlit "parse_skip_space")), ast.Ident («namespace».Short (mlit "cs"))])
              (Let (some (mlit " v1")) (App Opapp [ast.Ident («namespace».Short (mlit "parse_string")), ast.Ident («namespace».Short (mlit " v0"))])
                 (Mat (ast.Ident («namespace».Short (mlit " v1")))
                    [(Pcon (some («namespace».Short (mlit "Some"))) [Pcon none [Pvar (mlit "name"), Pvar (mlit "cs")]],
                      Let (some (mlit " v2")) (Con (some («namespace».Long (mlit "Kernel") («namespace».Short (mlit "Tyvar")))) [ast.Ident («namespace».Short (mlit "name"))])
                        (Let (some (mlit " v3")) (Con none [ast.Ident («namespace».Short (mlit " v2")), ast.Ident («namespace».Short (mlit "cs"))])
                           (Con (some («namespace».Short (mlit "Some"))) [ast.Ident («namespace».Short (mlit " v3"))]))),
                     (Pcon (some («namespace».Short (mlit "None"))) [],Con (some («namespace».Short (mlit "None"))) [])]))),
           (Pcon (some («namespace».Short (mlit "::")))
              [Plit (ast.Char (CHR 84)),
               Pcon (some («namespace».Short (mlit "::")))
                 [Plit (ast.Char (CHR 121)),
                  Pcon (some («namespace».Short (mlit "::")))
                    [Plit (ast.Char (CHR 97)),
                     Pcon (some («namespace».Short (mlit "::")))
                       [Plit (ast.Char (CHR 112)),
                        Pcon (some («namespace».Short (mlit "::")))
                          [Plit (ast.Char (CHR 112)), Pcon (some («namespace».Short (mlit "::"))) [Plit (ast.Char (CHR 32)), Pvar (mlit "cs")]]]]]],
            Let (some (mlit " v4")) (App Opapp [ast.Ident («namespace».Short (mlit "parse_skip_space")), ast.Ident («namespace».Short (mlit "cs"))])
              (Let (some (mlit " v5")) (App Opapp [ast.Ident («namespace».Short (mlit "parse_string")), ast.Ident («namespace».Short (mlit " v4"))])
                 (Mat (ast.Ident («namespace».Short (mlit " v5")))
                    [(Pcon (some («namespace».Short (mlit "None"))) [],Con (some («namespace».Short (mlit "None"))) []),
                     (Pcon (some («namespace».Short (mlit "Some"))) [Pcon none [Pvar (mlit "name"), Pvar (mlit "cs")]],
                      Let (some (mlit " v6")) (Con (some («namespace».Short (mlit "True"))) [])
                        (Let (some (mlit " v7"))
                           (App Opapp
                              [App Opapp
                                 [App Opapp [ast.Ident («namespace».Short (mlit "parse_list")), ast.Ident («namespace».Short (mlit " v6"))], ast.Ident («namespace».Short (mlit "parse_type"))],
                               ast.Ident («namespace».Short (mlit "cs"))])
                           (Mat (ast.Ident («namespace».Short (mlit " v7")))
                              [(Pcon (some («namespace».Short (mlit "None"))) [],Con (some («namespace».Short (mlit "None"))) []),
                               (Pcon (some («namespace».Short (mlit "Some"))) [Pcon none [Pvar (mlit "tylist"), Pvar (mlit "cs")]],
                                Let (some (mlit " v8"))
                                  (Con (some («namespace».Long (mlit "Kernel") («namespace».Short (mlit "Tyapp")))) [ast.Ident («namespace».Short (mlit "name")), ast.Ident («namespace».Short (mlit "tylist"))])
                                  (Let (some (mlit " v9")) (Con none [ast.Ident («namespace».Short (mlit " v8")), ast.Ident («namespace».Short (mlit "cs"))])
                                     (Con (some («namespace».Short (mlit "Some"))) [ast.Ident («namespace».Short (mlit " v9"))])))])))]))),
           (Pany,Con (some («namespace».Short (mlit "None"))) [])])] (mlit "parse_type")

/- HOL4: ⊢ ml_cyclicityCheckerProg_env_6 = write «parse_type» parse_type_v ml_cyclicityCheckerProg_env_5 -/
def ml_cyclicityCheckerProg_env_6 : sem_env v :=
  write (mlit "parse_type") parse_type_v ml_cyclicityCheckerProg_env_5

/- HOL4: ⊢ parse_pair_v =
  Recclosure (merge_env ml_cyclicityCheckerProg_env_6 init_env)
    [(«parse_pair»,«parse_fst»,
      Fun «parse_snd»
        (Fun «cs»
           (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «parse_token»); Lit (Char #"(")]; Var (Short «cs»)])
              (Mat (Var (Short « v0»))
                 [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                  (Pcon (SOME (Short «Some»)) [Pvar «cs»],
                   Let (SOME « v1») (App Opapp [Var (Short «parse_skip_space»); Var (Short «cs»)])
                     (Let (SOME « v2») (App Opapp [Var (Short «parse_fst»); Var (Short « v1»)])
                        (Mat (Var (Short « v2»))
                           [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                            (Pcon (SOME (Short «Some»)) [Pcon NONE [Pvar «first»; Pvar «cs»]],
                             Let (SOME « v3»)
                               (App Opapp [App Opapp [Var (Short «parse_token»); Lit (Char #",")]; Var (Short «cs»)])
                               (Mat (Var (Short « v3»))
                                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                   (Pcon (SOME (Short «Some»)) [Pvar «cs»],
                                    Let (SOME « v4») (App Opapp [Var (Short «parse_skip_space»); Var (Short «cs»)])
                                      (Let (SOME « v5») (App Opapp [Var (Short «parse_snd»); Var (Short « v4»)])
                                         (Mat (Var (Short « v5»))
                                            [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                             (Pcon (SOME (Short «Some»)) [Pcon NONE [Pvar «second»; Pvar «cs»]],
                                              Let (SOME « v6»)
                                                (App Opapp
                                                   [App Opapp [Var (Short «parse_token»); Lit (Char #")")];
                                                    Var (Short «cs»)])
                                                (Mat (Var (Short « v6»))
                                                   [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                    (Pcon (SOME (Short «Some»)) [Pvar «cs»],
                                                     Let (SOME « v7»)
                                                       (Con NONE [Var (Short «first»); Var (Short «second»)])
                                                       (Let (SOME « v8»)
                                                          (Con NONE [Var (Short « v7»); Var (Short «cs»)])
                                                          (Con (SOME (Short «Some»)) [Var (Short « v8»)])))]))])))]))])))]))))]
    «parse_pair» -/
def parse_pair_v : v :=
  Recclosure (merge_env ml_cyclicityCheckerProg_env_6 init_env)
      [((mlit "parse_pair"),(mlit "parse_fst"),
        Fun (mlit "parse_snd")
          (Fun (mlit "cs")
             (Let (some (mlit " v0")) (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "parse_token")), Lit (ast.Char (CHR 40))], ast.Ident («namespace».Short (mlit "cs"))])
                (Mat (ast.Ident («namespace».Short (mlit " v0")))
                   [(Pcon (some («namespace».Short (mlit "None"))) [],Con (some («namespace».Short (mlit "None"))) []),
                    (Pcon (some («namespace».Short (mlit "Some"))) [Pvar (mlit "cs")],
                     Let (some (mlit " v1")) (App Opapp [ast.Ident («namespace».Short (mlit "parse_skip_space")), ast.Ident («namespace».Short (mlit "cs"))])
                       (Let (some (mlit " v2")) (App Opapp [ast.Ident («namespace».Short (mlit "parse_fst")), ast.Ident («namespace».Short (mlit " v1"))])
                          (Mat (ast.Ident («namespace».Short (mlit " v2")))
                             [(Pcon (some («namespace».Short (mlit "None"))) [],Con (some («namespace».Short (mlit "None"))) []),
                              (Pcon (some («namespace».Short (mlit "Some"))) [Pcon none [Pvar (mlit "first"), Pvar (mlit "cs")]],
                               Let (some (mlit " v3"))
                                 (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "parse_token")), Lit (ast.Char (CHR 44))], ast.Ident («namespace».Short (mlit "cs"))])
                                 (Mat (ast.Ident («namespace».Short (mlit " v3")))
                                    [(Pcon (some («namespace».Short (mlit "None"))) [],Con (some («namespace».Short (mlit "None"))) []),
                                     (Pcon (some («namespace».Short (mlit "Some"))) [Pvar (mlit "cs")],
                                      Let (some (mlit " v4")) (App Opapp [ast.Ident («namespace».Short (mlit "parse_skip_space")), ast.Ident («namespace».Short (mlit "cs"))])
                                        (Let (some (mlit " v5")) (App Opapp [ast.Ident («namespace».Short (mlit "parse_snd")), ast.Ident («namespace».Short (mlit " v4"))])
                                           (Mat (ast.Ident («namespace».Short (mlit " v5")))
                                              [(Pcon (some («namespace».Short (mlit "None"))) [],Con (some («namespace».Short (mlit "None"))) []),
                                               (Pcon (some («namespace».Short (mlit "Some"))) [Pcon none [Pvar (mlit "second"), Pvar (mlit "cs")]],
                                                Let (some (mlit " v6"))
                                                  (App Opapp
                                                     [App Opapp [ast.Ident («namespace».Short (mlit "parse_token")), Lit (ast.Char (CHR 41))],
                                                      ast.Ident («namespace».Short (mlit "cs"))])
                                                  (Mat (ast.Ident («namespace».Short (mlit " v6")))
                                                     [(Pcon (some («namespace».Short (mlit "None"))) [],Con (some («namespace».Short (mlit "None"))) []),
                                                      (Pcon (some («namespace».Short (mlit "Some"))) [Pvar (mlit "cs")],
                                                       Let (some (mlit " v7"))
                                                         (Con none [ast.Ident («namespace».Short (mlit "first")), ast.Ident («namespace».Short (mlit "second"))])
                                                         (Let (some (mlit " v8"))
                                                            (Con none [ast.Ident («namespace».Short (mlit " v7")), ast.Ident («namespace».Short (mlit "cs"))])
                                                            (Con (some («namespace».Short (mlit "Some"))) [ast.Ident («namespace».Short (mlit " v8"))])))]))])))]))])))]))))]
      (mlit "parse_pair")

/- HOL4: ⊢ ml_cyclicityCheckerProg_env_7 = write «parse_pair» parse_pair_v ml_cyclicityCheckerProg_env_6 -/
def ml_cyclicityCheckerProg_env_7 : sem_env v :=
  write (mlit "parse_pair") parse_pair_v ml_cyclicityCheckerProg_env_6

/- HOL4: ⊢ parse_sum_v =
  Recclosure (merge_env ml_cyclicityCheckerProg_env_7 init_env)
    [(«parse_sum»,«parse_inl»,
      Fun «parse_inr»
        (Fun «cs»
           (Let (SOME «cs») (App Opapp [Var (Short «parse_skip_space»); Var (Short «cs»)])
              (Let (SOME « v0») (App Opapp [Var (Short «parse_inr»); Var (Short «cs»)])
                 (Mat (Var (Short « v0»))
                    [(Pcon (SOME (Short «None»)) [],
                      Let (SOME « v1») (App Opapp [Var (Short «parse_inl»); Var (Short «cs»)])
                        (Mat (Var (Short « v1»))
                           [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                            (Pcon (SOME (Short «Some»)) [Pcon NONE [Pvar «inl»; Pvar «cs»]],
                             Let (SOME « v2») (Con (SOME (Short «Inl»)) [Var (Short «inl»)])
                               (Let (SOME « v3») (Con NONE [Var (Short « v2»); Var (Short «cs»)])
                                  (Con (SOME (Short «Some»)) [Var (Short « v3»)])))]));
                     (Pcon (SOME (Short «Some»)) [Pcon NONE [Pvar «inr»; Pvar «cs»]],
                      Let (SOME « v4») (Con (SOME (Short «Inr»)) [Var (Short «inr»)])
                        (Let (SOME « v5») (Con NONE [Var (Short « v4»); Var (Short «cs»)])
                           (Con (SOME (Short «Some»)) [Var (Short « v5»)])))])))))] «parse_sum» -/
def parse_sum_v : v :=
  Recclosure (merge_env ml_cyclicityCheckerProg_env_7 init_env)
      [((mlit "parse_sum"),(mlit "parse_inl"),
        Fun (mlit "parse_inr")
          (Fun (mlit "cs")
             (Let (some (mlit "cs")) (App Opapp [ast.Ident («namespace».Short (mlit "parse_skip_space")), ast.Ident («namespace».Short (mlit "cs"))])
                (Let (some (mlit " v0")) (App Opapp [ast.Ident («namespace».Short (mlit "parse_inr")), ast.Ident («namespace».Short (mlit "cs"))])
                   (Mat (ast.Ident («namespace».Short (mlit " v0")))
                      [(Pcon (some («namespace».Short (mlit "None"))) [],
                        Let (some (mlit " v1")) (App Opapp [ast.Ident («namespace».Short (mlit "parse_inl")), ast.Ident («namespace».Short (mlit "cs"))])
                          (Mat (ast.Ident («namespace».Short (mlit " v1")))
                             [(Pcon (some («namespace».Short (mlit "None"))) [],Con (some («namespace».Short (mlit "None"))) []),
                              (Pcon (some («namespace».Short (mlit "Some"))) [Pcon none [Pvar (mlit "inl"), Pvar (mlit "cs")]],
                               Let (some (mlit " v2")) (Con (some («namespace».Short (mlit "Inl"))) [ast.Ident («namespace».Short (mlit "inl"))])
                                 (Let (some (mlit " v3")) (Con none [ast.Ident («namespace».Short (mlit " v2")), ast.Ident («namespace».Short (mlit "cs"))])
                                    (Con (some («namespace».Short (mlit "Some"))) [ast.Ident («namespace».Short (mlit " v3"))])))])),
                       (Pcon (some («namespace».Short (mlit "Some"))) [Pcon none [Pvar (mlit "inr"), Pvar (mlit "cs")]],
                        Let (some (mlit " v4")) (Con (some («namespace».Short (mlit "Inr"))) [ast.Ident («namespace».Short (mlit "inr"))])
                          (Let (some (mlit " v5")) (Con none [ast.Ident («namespace».Short (mlit " v4")), ast.Ident («namespace».Short (mlit "cs"))])
                             (Con (some («namespace».Short (mlit "Some"))) [ast.Ident («namespace».Short (mlit " v5"))])))])))))] (mlit "parse_sum")

/- HOL4: ⊢ ml_cyclicityCheckerProg_env_8 = write «parse_sum» parse_sum_v ml_cyclicityCheckerProg_env_7 -/
def ml_cyclicityCheckerProg_env_8 : sem_env v :=
  write (mlit "parse_sum") parse_sum_v ml_cyclicityCheckerProg_env_7

/- HOL4: ⊢ parse_sum_hol_type_v =
  Recclosure (merge_env ml_cyclicityCheckerProg_env_8 init_env)
    [(«parse_sum_hol_type»,«x»,
      Let (SOME « v0»)
        (App Opapp [App Opapp [Var (Short «parse_pair»); Var (Short «parse_string»)]; Var (Short «parse_type»)])
        (App Opapp
           [App Opapp [App Opapp [Var (Short «parse_sum»); Var (Short «parse_type»)]; Var (Short « v0»)];
            Var (Short «x»)]))] «parse_sum_hol_type» -/
def parse_sum_hol_type_v : v :=
  Recclosure (merge_env ml_cyclicityCheckerProg_env_8 init_env)
      [((mlit "parse_sum_hol_type"),(mlit "x"),
        Let (some (mlit " v0"))
          (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "parse_pair")), ast.Ident («namespace».Short (mlit "parse_string"))], ast.Ident («namespace».Short (mlit "parse_type"))])
          (App Opapp
             [App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "parse_sum")), ast.Ident («namespace».Short (mlit "parse_type"))], ast.Ident («namespace».Short (mlit " v0"))],
              ast.Ident («namespace».Short (mlit "x"))]))] (mlit "parse_sum_hol_type")

/- HOL4: ⊢ ml_cyclicityCheckerProg_env_9 = write «parse_sum_hol_type» parse_sum_hol_type_v ml_cyclicityCheckerProg_env_8 -/
def ml_cyclicityCheckerProg_env_9 : sem_env v :=
  write (mlit "parse_sum_hol_type") parse_sum_hol_type_v ml_cyclicityCheckerProg_env_8

/- HOL4: ⊢ hol_type_sum_pairs_v =
  Recclosure (merge_env ml_cyclicityCheckerProg_env_9 init_env)
    [(«hol_type_sum_pairs»,«x»,
      App Opapp
        [App Opapp
           [App Opapp [Var (Short «parse_pair»); Var (Short «parse_sum_hol_type»)]; Var (Short «parse_sum_hol_type»)];
         Var (Short «x»)])] «hol_type_sum_pairs» -/
def hol_type_sum_pairs_v : v :=
  Recclosure (merge_env ml_cyclicityCheckerProg_env_9 init_env)
      [((mlit "hol_type_sum_pairs"),(mlit "x"),
        App Opapp
          [App Opapp
             [App Opapp [ast.Ident («namespace».Short (mlit "parse_pair")), ast.Ident («namespace».Short (mlit "parse_sum_hol_type"))], ast.Ident («namespace».Short (mlit "parse_sum_hol_type"))],
           ast.Ident («namespace».Short (mlit "x"))])] (mlit "hol_type_sum_pairs")

/- HOL4: ⊢ ml_cyclicityCheckerProg_env_10 = write «hol_type_sum_pairs» hol_type_sum_pairs_v ml_cyclicityCheckerProg_env_9 -/
def ml_cyclicityCheckerProg_env_10 : sem_env v :=
  write (mlit "hol_type_sum_pairs") hol_type_sum_pairs_v ml_cyclicityCheckerProg_env_9

/- HOL4: ⊢ intersperse_commas_v =
  Recclosure (merge_env ml_cyclicityCheckerProg_env_10 init_env)
    [(«intersperse_commas»,«l»,
      Mat (Var (Short «l»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «e»; Pcon (SOME (Short «[]»)) []],
          Let (SOME « v0») (Con (SOME (Short «[]»)) []) (Con (SOME (Short «::»)) [Var (Short «e»); Var (Short « v0»)]));
         (Pcon (SOME (Short «::»)) [Pvar «e»; Pvar «l»],
          Let (SOME « v1») (App Opapp [Var (Short «intersperse_commas»); Var (Short «l»)])
            (Let (SOME « v2») (Con (SOME (Short «::»)) [Lit (StrLit «,»); Var (Short « v1»)])
               (Con (SOME (Short «::»)) [Var (Short «e»); Var (Short « v2»)])))])] «intersperse_commas» -/
def intersperse_commas_v : v :=
  Recclosure (merge_env ml_cyclicityCheckerProg_env_10 init_env)
      [((mlit "intersperse_commas"),(mlit "l"),
        Mat (ast.Ident («namespace».Short (mlit "l")))
          [(Pcon (some («namespace».Short (mlit "[]"))) [],Con (some («namespace».Short (mlit "[]"))) []),
           (Pcon (some («namespace».Short (mlit "::"))) [Pvar (mlit "e"), Pcon (some («namespace».Short (mlit "[]"))) []],
            Let (some (mlit " v0")) (Con (some («namespace».Short (mlit "[]"))) []) (Con (some («namespace».Short (mlit "::"))) [ast.Ident («namespace».Short (mlit "e")), ast.Ident («namespace».Short (mlit " v0"))])),
           (Pcon (some («namespace».Short (mlit "::"))) [Pvar (mlit "e"), Pvar (mlit "l")],
            Let (some (mlit " v1")) (App Opapp [ast.Ident («namespace».Short (mlit "intersperse_commas")), ast.Ident («namespace».Short (mlit "l"))])
              (Let (some (mlit " v2")) (Con (some («namespace».Short (mlit "::"))) [Lit (StrLit (mlit ",")), ast.Ident («namespace».Short (mlit " v1"))])
                 (Con (some («namespace».Short (mlit "::"))) [ast.Ident («namespace».Short (mlit "e")), ast.Ident («namespace».Short (mlit " v2"))])))])] (mlit "intersperse_commas")

/- HOL4: ⊢ ml_cyclicityCheckerProg_env_11 = write «intersperse_commas» intersperse_commas_v ml_cyclicityCheckerProg_env_10 -/
def ml_cyclicityCheckerProg_env_11 : sem_env v :=
  write (mlit "intersperse_commas") intersperse_commas_v ml_cyclicityCheckerProg_env_10

/- HOL4: ⊢ present_type_v =
  Recclosure (merge_env ml_cyclicityCheckerProg_env_11 init_env)
    [(«present_type»,«ty»,
      Mat (Var (Short «ty»))
        [(Pcon (SOME (Long «Kernel» (Short «Tyvar»))) [Pvar «s»],
          App Opapp [App Opapp [Var (Short «^»); Lit (StrLit «'»)]; Var (Short «s»)]);
         (Pcon (SOME (Long «Kernel» (Short «Tyapp»))) [Pvar «s»; Pcon (SOME (Short «[]»)) []],Var (Short «s»));
         (Pcon (SOME (Long «Kernel» (Short «Tyapp»)))
            [Pvar «s»; Pcon (SOME (Short «::»)) [Pvar «t»; Pcon (SOME (Short «[]»)) []]],
          Let (SOME « v0») (App Opapp [Var (Short «present_type»); Var (Short «t»)])
            (Let (SOME « v1») (App Opapp [App Opapp [Var (Short «^»); Var (Short « v0»)]; Lit (StrLit « »)])
               (App Opapp [App Opapp [Var (Short «^»); Var (Short « v1»)]; Var (Short «s»)])));
         (Pcon (SOME (Long «Kernel» (Short «Tyapp»))) [Pvar «s»; Pvar «l»],
          Let (SOME « v2»)
            (App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «present_type»)]; Var (Short «l»)])
            (Let (SOME « v3») (App Opapp [Var (Short «intersperse_commas»); Var (Short « v2»)])
               (Let (SOME «ps») (App Opapp [Var (Long «String» (Short «concat»)); Var (Short « v3»)])
                  (Let (SOME « v4») (App Opapp [App Opapp [Var (Short «^»); Lit (StrLit «(»)]; Var (Short «ps»)])
                     (Let (SOME « v5») (App Opapp [App Opapp [Var (Short «^»); Var (Short « v4»)]; Lit (StrLit «) »)])
                        (App Opapp [App Opapp [Var (Short «^»); Var (Short « v5»)]; Var (Short «s»)]))))))])]
    «present_type» -/
def present_type_v : v :=
  Recclosure (merge_env ml_cyclicityCheckerProg_env_11 init_env)
      [((mlit "present_type"),(mlit "ty"),
        Mat (ast.Ident («namespace».Short (mlit "ty")))
          [(Pcon (some («namespace».Long (mlit "Kernel") («namespace».Short (mlit "Tyvar")))) [Pvar (mlit "s")],
            App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "^")), Lit (StrLit (mlit "'"))], ast.Ident («namespace».Short (mlit "s"))]),
           (Pcon (some («namespace».Long (mlit "Kernel") («namespace».Short (mlit "Tyapp")))) [Pvar (mlit "s"), Pcon (some («namespace».Short (mlit "[]"))) []],ast.Ident («namespace».Short (mlit "s"))),
           (Pcon (some («namespace».Long (mlit "Kernel") («namespace».Short (mlit "Tyapp"))))
              [Pvar (mlit "s"), Pcon (some («namespace».Short (mlit "::"))) [Pvar (mlit "t"), Pcon (some («namespace».Short (mlit "[]"))) []]],
            Let (some (mlit " v0")) (App Opapp [ast.Ident («namespace».Short (mlit "present_type")), ast.Ident («namespace».Short (mlit "t"))])
              (Let (some (mlit " v1")) (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "^")), ast.Ident («namespace».Short (mlit " v0"))], Lit (StrLit (mlit " "))])
                 (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "^")), ast.Ident («namespace».Short (mlit " v1"))], ast.Ident («namespace».Short (mlit "s"))]))),
           (Pcon (some («namespace».Long (mlit "Kernel") («namespace».Short (mlit "Tyapp")))) [Pvar (mlit "s"), Pvar (mlit "l")],
            Let (some (mlit " v2"))
              (App Opapp [App Opapp [ast.Ident («namespace».Long (mlit "List") («namespace».Short (mlit "map"))), ast.Ident («namespace».Short (mlit "present_type"))], ast.Ident («namespace».Short (mlit "l"))])
              (Let (some (mlit " v3")) (App Opapp [ast.Ident («namespace».Short (mlit "intersperse_commas")), ast.Ident («namespace».Short (mlit " v2"))])
                 (Let (some (mlit "ps")) (App Opapp [ast.Ident («namespace».Long (mlit "String") («namespace».Short (mlit "concat"))), ast.Ident («namespace».Short (mlit " v3"))])
                    (Let (some (mlit " v4")) (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "^")), Lit (StrLit (mlit "("))], ast.Ident («namespace».Short (mlit "ps"))])
                       (Let (some (mlit " v5")) (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "^")), ast.Ident («namespace».Short (mlit " v4"))], Lit (StrLit (mlit ") "))])
                          (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "^")), ast.Ident («namespace».Short (mlit " v5"))], ast.Ident («namespace».Short (mlit "s"))]))))))])]
      (mlit "present_type")

/- HOL4: ⊢ ml_cyclicityCheckerProg_env_12 = write «present_type» present_type_v ml_cyclicityCheckerProg_env_11 -/
def ml_cyclicityCheckerProg_env_12 : sem_env v :=
  write (mlit "present_type") present_type_v ml_cyclicityCheckerProg_env_11

/- HOL4: ⊢ present_tot_v =
  Recclosure (merge_env ml_cyclicityCheckerProg_env_12 init_env)
    [(«present_tot»,«ty»,
      Mat (Var (Short «ty»))
        [(Pcon (SOME (Short «Inl»)) [Pvar «ty»],App Opapp [Var (Short «present_type»); Var (Short «ty»)]);
         (Pcon (SOME (Short «Inr»)) [Pcon (SOME (Long «Kernel» (Short «Const»))) [Pvar «name»; Pvar «ty»]],
          Let (SOME « v1») (App Opapp [Var (Short «present_type»); Var (Short «ty»)])
            (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «^»); Var (Short «name»)]; Lit (StrLit « : »)])
               (App Opapp [App Opapp [Var (Short «^»); Var (Short « v0»)]; Var (Short « v1»)])))])] «present_tot» -/
def present_tot_v : v :=
  Recclosure (merge_env ml_cyclicityCheckerProg_env_12 init_env)
      [((mlit "present_tot"),(mlit "ty"),
        Mat (ast.Ident («namespace».Short (mlit "ty")))
          [(Pcon (some («namespace».Short (mlit "Inl"))) [Pvar (mlit "ty")],App Opapp [ast.Ident («namespace».Short (mlit "present_type")), ast.Ident («namespace».Short (mlit "ty"))]),
           (Pcon (some («namespace».Short (mlit "Inr"))) [Pcon (some («namespace».Long (mlit "Kernel") («namespace».Short (mlit "Const")))) [Pvar (mlit "name"), Pvar (mlit "ty")]],
            Let (some (mlit " v1")) (App Opapp [ast.Ident («namespace».Short (mlit "present_type")), ast.Ident («namespace».Short (mlit "ty"))])
              (Let (some (mlit " v0")) (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "^")), ast.Ident («namespace».Short (mlit "name"))], Lit (StrLit (mlit " : "))])
                 (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "^")), ast.Ident («namespace».Short (mlit " v0"))], ast.Ident («namespace».Short (mlit " v1"))])))])] (mlit "present_tot")

/- HOL4: ⊢ ml_cyclicityCheckerProg_env_13 = write «present_tot» present_tot_v ml_cyclicityCheckerProg_env_12 -/
def ml_cyclicityCheckerProg_env_13 : sem_env v :=
  write (mlit "present_tot") present_tot_v ml_cyclicityCheckerProg_env_12

/- HOL4: ⊢ main_v =
  Recclosure (merge_env ml_cyclicityCheckerProg_env_13 init_env)
    [(«main»,«u»,
      Let (SOME « v0») (Con NONE [])
        (Let (SOME « v1») (App Opapp [Var (Long «TextIO» (Short «openStdIn»)); Var (Short « v0»)])
           (Let (SOME « v2») (App Opapp [Var (Long «TextIO» (Short «inputAll»)); Var (Short « v1»)])
              (Let (SOME «cs») (App Opapp [Var (Long «String» (Short «explode»)); Var (Short « v2»)])
                 (Handle
                    (Let (SOME « v3») (Con (SOME (Short «False»)) [])
                       (Let (SOME « v4»)
                          (App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «parse_list»); Var (Short « v3»)];
                                 Var (Short «hol_type_sum_pairs»)]; Var (Short «cs»)])
                          (Mat (Var (Short « v4»))
                             [(Pcon (SOME (Short «None»)) [],
                               App Opapp [Var (Short «print»); Lit (StrLit «Parse error!\n»)]);
                              (Pcon (SOME (Short «Some»)) [Pcon NONE [Pvar «deps»; Pany]],
                               Let (SOME « v9»)
                                 (Fun «»
                                    (Mat (Var (Short «»))
                                       [(Pcon NONE [Pvar «x»; Pvar «y»],
                                         Let (SOME « v8»)
                                           (Mat (Var (Short «y»))
                                              [(Pcon (SOME (Short «Inl»)) [Pvar «x»],
                                                Con (SOME (Short «Inl»)) [Var (Short «x»)]);
                                               (Pcon (SOME (Short «Inr»)) [Pcon NONE [Pvar «a»; Pvar «b»]],
                                                Let (SOME « v7»)
                                                  (Con (SOME (Long «Kernel» (Short «Const»)))
                                                     [Var (Short «a»); Var (Short «b»)])
                                                  (Con (SOME (Short «Inr»)) [Var (Short « v7»)]))])
                                           (Let (SOME « v6»)
                                              (Mat (Var (Short «x»))
                                                 [(Pcon (SOME (Short «Inl»)) [Pvar «x»],
                                                   Con (SOME (Short «Inl»)) [Var (Short «x»)]);
                                                  (Pcon (SOME (Short «Inr»)) [Pcon NONE [Pvar «a»; Pvar «b»]],
                                                   Let (SOME « v5»)
                                                     (Con (SOME (Long «Kernel» (Short «Const»)))
                                                        [Var (Short «a»); Var (Short «b»)])
                                                     (Con (SOME (Short «Inr»)) [Var (Short « v5»)]))])
                                              (Con NONE [Var (Short « v6»); Var (Short « v8»)])))]))
                                 (Let (SOME «new_deps»)
                                    (App Opapp
                                       [App Opapp [Var (Long «List» (Short «map»)); Var (Short « v9»)];
                                        Var (Short «deps»)])
                                    (Let (SOME «max_depth») (Lit (IntLit 32767))
                                       (Let (SOME « v10»)
                                          (App Opapp
                                             [App Opapp
                                                [App Opapp
                                                   [Var (Long «Kernel» (Short «dep_steps_compute»));
                                                    Var (Short «new_deps»)]; Var (Short «max_depth»)];
                                              Var (Short «new_deps»)])
                                          (Mat (Var (Short « v10»))
                                             [(Pcon (SOME (Long «Kernel» (Short «Maybe_cyclic»))) [],
                                               App Opapp
                                                 [Var (Short «print»); Lit (StrLit «Cyclicity check timed out!\n»)]);
                                              (Pcon (SOME (Long «Kernel» (Short «Cyclic_step»)))
                                                 [Pcon NONE [Pvar «tot1»; Pcon NONE [Pvar «tot2»; Pvar «tot3»]]],
                                               Let NONE
                                                 (App Opapp [Var (Short «print»); Lit (StrLit «Found a cycle!\n»)])
                                                 (Let (SOME « v11»)
                                                    (App Opapp [Var (Short «present_tot»); Var (Short «tot1»)])
                                                    (Let (SOME « v12»)
                                                       (App Opapp
                                                          [App Opapp [Var (Short «^»); Lit (StrLit «  The path from »)];
                                                           Var (Short « v11»)])
                                                       (Let (SOME « v13»)
                                                          (App Opapp
                                                             [App Opapp [Var (Short «^»); Var (Short « v12»)];
                                                              Lit (StrLit «\n»)])
                                                          (Let NONE
                                                             (App Opapp [Var (Short «print»); Var (Short « v13»)])
                                                             (Let (SOME « v14»)
                                                                (App Opapp
                                                                   [Var (Short «present_tot»); Var (Short «tot2»)])
                                                                (Let (SOME « v15»)
                                                                   (App Opapp
                                                                      [App Opapp [Var (Short «^»); Lit (StrLit «  to »)];
                                                                       Var (Short « v14»)])
                                                                   (Let (SOME « v16»)
                                                                      (App Opapp
                                                                         [App Opapp
                                                                            [Var (Short «^»); Var (Short « v15»)];
                                                                          Lit (StrLit «\n»)])
                                                                      (Let NONE
                                                                         (App Opapp
                                                                            [Var (Short «print»); Var (Short « v16»)])
                                                                         (Let (SOME « v17»)
                                                                            (App Opapp
                                                                               [Var (Short «present_tot»);
                                                                                Var (Short «tot3»)])
                                                                            (Let (SOME « v18»)
                                                                               (App Opapp
                                                                                  [App Opapp
                                                                                     [Var (Short «^»);
                                                                                      Lit (StrLit «  starts a cycle »)];
                                                                                   Var (Short « v17»)])
                                                                               (Let (SOME « v19»)
                                                                                  (App Opapp
                                                                                     [App Opapp
                                                                                        [Var (Short «^»);
                                                                                         Var (Short « v18»)];
                                                                                      Lit (StrLit «\n»)])
                                                                                  (App Opapp
                                                                                     [Var (Short «print»);
                                                                                      Var (Short « v19»)])))))))))))));
                                              (Pcon (SOME (Long «Kernel» (Short «Non_comp_step»)))
                                                 [Pcon NONE
                                                    [Pvar «p»; Pcon NONE [Pvar «q»; Pcon NONE [Pvar «p'»; Pany]]]],
                                               Let NONE
                                                 (App Opapp
                                                    [Var (Short «print»);
                                                     Lit (StrLit «Dependency graph is non-composable!\n»)])
                                                 (Let (SOME « v20»)
                                                    (App Opapp [Var (Short «present_tot»); Var (Short «p»)])
                                                    (Let (SOME « v21»)
                                                       (App Opapp
                                                          [App Opapp [Var (Short «^»); Lit (StrLit «  The path from »)];
                                                           Var (Short « v20»)])
                                                       (Let (SOME « v22»)
                                                          (App Opapp
                                                             [App Opapp [Var (Short «^»); Var (Short « v21»)];
                                                              Lit (StrLit «\n»)])
                                                          (Let NONE
                                                             (App Opapp [Var (Short «print»); Var (Short « v22»)])
                                                             (Let (SOME « v23»)
                                                                (App Opapp [Var (Short «present_tot»); Var (Short «q»)])
                                                                (Let (SOME « v24»)
                                                                   (App Opapp
                                                                      [App Opapp [Var (Short «^»); Lit (StrLit «  to »)];
                                                                       Var (Short « v23»)])
                                                                   (Let (SOME « v25»)
                                                                      (App Opapp
                                                                         [App Opapp
                                                                            [Var (Short «^»); Var (Short « v24»)];
                                                                          Lit (StrLit «\n»)])
                                                                      (Let NONE
                                                                         (App Opapp
                                                                            [Var (Short «print»); Var (Short « v25»)])
                                                                         (Let (SOME « v26»)
                                                                            (App Opapp
                                                                               [Var (Short «present_tot»);
                                                                                Var (Short «p'»)])
                                                                            (Let (SOME « v27»)
                                                                               (App Opapp
                                                                                  [App Opapp
                                                                                     [Var (Short «^»);
                                                                                      Lit
                                                                                        (StrLit
                                                                                           «  does not compose with »)];
                                                                                   Var (Short « v26»)])
                                                                               (Let (SOME « v28»)
                                                                                  (App Opapp
                                                                                     [App Opapp
                                                                                        [Var (Short «^»);
                                                                                         Var (Short « v27»)];
                                                                                      Lit (StrLit «\n»)])
                                                                                  (App Opapp
                                                                                     [Var (Short «print»);
                                                                                      Var (Short « v28»)])))))))))))));
                                              (Pcon (SOME (Long «Kernel» (Short «Acyclic»))) [Pvar «k»],
                                               Let NONE
                                                 (App Opapp
                                                    [Var (Short «print»);
                                                     Lit (StrLit «SUCCESS: Dependency graph is acyclic!\n»)])
                                                 (Let (SOME « v29»)
                                                    (App Opapp
                                                       [App Opapp [Var (Short «-»); Var (Short «max_depth»)];
                                                        Var (Short «k»)])
                                                    (Let (SOME « v30»)
                                                       (App Opapp
                                                          [Var (Long «Int» (Short «toString»)); Var (Short « v29»)])
                                                       (Let (SOME « v31»)
                                                          (App Opapp
                                                             [App Opapp
                                                                [Var (Short «^»);
                                                                 Lit (StrLit «  Longest checked path: »)];
                                                              Var (Short « v30»)])
                                                          (Let (SOME « v32»)
                                                             (App Opapp
                                                                [App Opapp [Var (Short «^»); Var (Short « v31»)];
                                                                 Lit (StrLit «\n»)])
                                                             (App Opapp [Var (Short «print»); Var (Short « v32»)]))))))])))))])))
                    [(Pcon (SOME (Long «Kernel» (Short «Fail»))) [Pvar «s»],
                      App Opapp [Var (Short «print»); Var (Short «s»)]);
                     (Pany,App Opapp [Var (Short «print»); Lit (StrLit «Unhandled exception raised!\n»)])])))))] «main» -/
def main_v : v :=
  Recclosure (merge_env ml_cyclicityCheckerProg_env_13 init_env)
      [((mlit "main"),(mlit "u"),
        Let (some (mlit " v0")) (Con none [])
          (Let (some (mlit " v1")) (App Opapp [ast.Ident («namespace».Long (mlit "TextIO") («namespace».Short (mlit "openStdIn"))), ast.Ident («namespace».Short (mlit " v0"))])
             (Let (some (mlit " v2")) (App Opapp [ast.Ident («namespace».Long (mlit "TextIO") («namespace».Short (mlit "inputAll"))), ast.Ident («namespace».Short (mlit " v1"))])
                (Let (some (mlit "cs")) (App Opapp [ast.Ident («namespace».Long (mlit "String") («namespace».Short (mlit "explode"))), ast.Ident («namespace».Short (mlit " v2"))])
                   (Handle
                      (Let (some (mlit " v3")) (Con (some («namespace».Short (mlit "False"))) [])
                         (Let (some (mlit " v4"))
                            (App Opapp
                               [App Opapp
                                  [App Opapp [ast.Ident («namespace».Short (mlit "parse_list")), ast.Ident («namespace».Short (mlit " v3"))],
                                   ast.Ident («namespace».Short (mlit "hol_type_sum_pairs"))], ast.Ident («namespace».Short (mlit "cs"))])
                            (Mat (ast.Ident («namespace».Short (mlit " v4")))
                               [(Pcon (some («namespace».Short (mlit "None"))) [],
                                 App Opapp [ast.Ident («namespace».Short (mlit "print")), Lit (StrLit (mlit "Parse error!\n"))]),
                                (Pcon (some («namespace».Short (mlit "Some"))) [Pcon none [Pvar (mlit "deps"), Pany]],
                                 Let (some (mlit " v9"))
                                   (Fun (mlit "")
                                      (Mat (ast.Ident («namespace».Short (mlit "")))
                                         [(Pcon none [Pvar (mlit "x"), Pvar (mlit "y")],
                                           Let (some (mlit " v8"))
                                             (Mat (ast.Ident («namespace».Short (mlit "y")))
                                                [(Pcon (some («namespace».Short (mlit "Inl"))) [Pvar (mlit "x")],
                                                  Con (some («namespace».Short (mlit "Inl"))) [ast.Ident («namespace».Short (mlit "x"))]),
                                                 (Pcon (some («namespace».Short (mlit "Inr"))) [Pcon none [Pvar (mlit "a"), Pvar (mlit "b")]],
                                                  Let (some (mlit " v7"))
                                                    (Con (some («namespace».Long (mlit "Kernel") («namespace».Short (mlit "Const"))))
                                                       [ast.Ident («namespace».Short (mlit "a")), ast.Ident («namespace».Short (mlit "b"))])
                                                    (Con (some («namespace».Short (mlit "Inr"))) [ast.Ident («namespace».Short (mlit " v7"))]))])
                                             (Let (some (mlit " v6"))
                                                (Mat (ast.Ident («namespace».Short (mlit "x")))
                                                   [(Pcon (some («namespace».Short (mlit "Inl"))) [Pvar (mlit "x")],
                                                     Con (some («namespace».Short (mlit "Inl"))) [ast.Ident («namespace».Short (mlit "x"))]),
                                                    (Pcon (some («namespace».Short (mlit "Inr"))) [Pcon none [Pvar (mlit "a"), Pvar (mlit "b")]],
                                                     Let (some (mlit " v5"))
                                                       (Con (some («namespace».Long (mlit "Kernel") («namespace».Short (mlit "Const"))))
                                                          [ast.Ident («namespace».Short (mlit "a")), ast.Ident («namespace».Short (mlit "b"))])
                                                       (Con (some («namespace».Short (mlit "Inr"))) [ast.Ident («namespace».Short (mlit " v5"))]))])
                                                (Con none [ast.Ident («namespace».Short (mlit " v6")), ast.Ident («namespace».Short (mlit " v8"))])))]))
                                   (Let (some (mlit "new_deps"))
                                      (App Opapp
                                         [App Opapp [ast.Ident («namespace».Long (mlit "List") («namespace».Short (mlit "map"))), ast.Ident («namespace».Short (mlit " v9"))],
                                          ast.Ident («namespace».Short (mlit "deps"))])
                                      (Let (some (mlit "max_depth")) (Lit (IntLit 32767))
                                         (Let (some (mlit " v10"))
                                            (App Opapp
                                               [App Opapp
                                                  [App Opapp
                                                     [ast.Ident («namespace».Long (mlit "Kernel") («namespace».Short (mlit "dep_steps_compute"))),
                                                      ast.Ident («namespace».Short (mlit "new_deps"))], ast.Ident («namespace».Short (mlit "max_depth"))],
                                                ast.Ident («namespace».Short (mlit "new_deps"))])
                                            (Mat (ast.Ident («namespace».Short (mlit " v10")))
                                               [(Pcon (some («namespace».Long (mlit "Kernel") («namespace».Short (mlit "Maybe_cyclic")))) [],
                                                 App Opapp
                                                   [ast.Ident («namespace».Short (mlit "print")), Lit (StrLit (mlit "Cyclicity check timed out!\n"))]),
                                                (Pcon (some («namespace».Long (mlit "Kernel") («namespace».Short (mlit "Cyclic_step"))))
                                                   [Pcon none [Pvar (mlit "tot1"), Pcon none [Pvar (mlit "tot2"), Pvar (mlit "tot3")]]],
                                                 Let none
                                                   (App Opapp [ast.Ident («namespace».Short (mlit "print")), Lit (StrLit (mlit "Found a cycle!\n"))])
                                                   (Let (some (mlit " v11"))
                                                      (App Opapp [ast.Ident («namespace».Short (mlit "present_tot")), ast.Ident («namespace».Short (mlit "tot1"))])
                                                      (Let (some (mlit " v12"))
                                                         (App Opapp
                                                            [App Opapp [ast.Ident («namespace».Short (mlit "^")), Lit (StrLit (mlit "  The path from "))],
                                                             ast.Ident («namespace».Short (mlit " v11"))])
                                                         (Let (some (mlit " v13"))
                                                            (App Opapp
                                                               [App Opapp [ast.Ident («namespace».Short (mlit "^")), ast.Ident («namespace».Short (mlit " v12"))],
                                                                Lit (StrLit (mlit "\n"))])
                                                            (Let none
                                                               (App Opapp [ast.Ident («namespace».Short (mlit "print")), ast.Ident («namespace».Short (mlit " v13"))])
                                                               (Let (some (mlit " v14"))
                                                                  (App Opapp
                                                                     [ast.Ident («namespace».Short (mlit "present_tot")), ast.Ident («namespace».Short (mlit "tot2"))])
                                                                  (Let (some (mlit " v15"))
                                                                     (App Opapp
                                                                        [App Opapp [ast.Ident («namespace».Short (mlit "^")), Lit (StrLit (mlit "  to "))],
                                                                         ast.Ident («namespace».Short (mlit " v14"))])
                                                                     (Let (some (mlit " v16"))
                                                                        (App Opapp
                                                                           [App Opapp
                                                                              [ast.Ident («namespace».Short (mlit "^")), ast.Ident («namespace».Short (mlit " v15"))],
                                                                            Lit (StrLit (mlit "\n"))])
                                                                        (Let none
                                                                           (App Opapp
                                                                              [ast.Ident («namespace».Short (mlit "print")), ast.Ident («namespace».Short (mlit " v16"))])
                                                                           (Let (some (mlit " v17"))
                                                                              (App Opapp
                                                                                 [ast.Ident («namespace».Short (mlit "present_tot")),
                                                                                  ast.Ident («namespace».Short (mlit "tot3"))])
                                                                              (Let (some (mlit " v18"))
                                                                                 (App Opapp
                                                                                    [App Opapp
                                                                                       [ast.Ident («namespace».Short (mlit "^")),
                                                                                        Lit (StrLit (mlit "  starts a cycle "))],
                                                                                     ast.Ident («namespace».Short (mlit " v17"))])
                                                                                 (Let (some (mlit " v19"))
                                                                                    (App Opapp
                                                                                       [App Opapp
                                                                                          [ast.Ident («namespace».Short (mlit "^")),
                                                                                           ast.Ident («namespace».Short (mlit " v18"))],
                                                                                        Lit (StrLit (mlit "\n"))])
                                                                                    (App Opapp
                                                                                       [ast.Ident («namespace».Short (mlit "print")),
                                                                                        ast.Ident («namespace».Short (mlit " v19"))]))))))))))))),
                                                (Pcon (some («namespace».Long (mlit "Kernel") («namespace».Short (mlit "Non_comp_step"))))
                                                   [Pcon none
                                                      [Pvar (mlit "p"), Pcon none [Pvar (mlit "q"), Pcon none [Pvar (mlit "p'"), Pany]]]],
                                                 Let none
                                                   (App Opapp
                                                      [ast.Ident («namespace».Short (mlit "print")),
                                                       Lit (StrLit (mlit "Dependency graph is non-composable!\n"))])
                                                   (Let (some (mlit " v20"))
                                                      (App Opapp [ast.Ident («namespace».Short (mlit "present_tot")), ast.Ident («namespace».Short (mlit "p"))])
                                                      (Let (some (mlit " v21"))
                                                         (App Opapp
                                                            [App Opapp [ast.Ident («namespace».Short (mlit "^")), Lit (StrLit (mlit "  The path from "))],
                                                             ast.Ident («namespace».Short (mlit " v20"))])
                                                         (Let (some (mlit " v22"))
                                                            (App Opapp
                                                               [App Opapp [ast.Ident («namespace».Short (mlit "^")), ast.Ident («namespace».Short (mlit " v21"))],
                                                                Lit (StrLit (mlit "\n"))])
                                                            (Let none
                                                               (App Opapp [ast.Ident («namespace».Short (mlit "print")), ast.Ident («namespace».Short (mlit " v22"))])
                                                               (Let (some (mlit " v23"))
                                                                  (App Opapp [ast.Ident («namespace».Short (mlit "present_tot")), ast.Ident («namespace».Short (mlit "q"))])
                                                                  (Let (some (mlit " v24"))
                                                                     (App Opapp
                                                                        [App Opapp [ast.Ident («namespace».Short (mlit "^")), Lit (StrLit (mlit "  to "))],
                                                                         ast.Ident («namespace».Short (mlit " v23"))])
                                                                     (Let (some (mlit " v25"))
                                                                        (App Opapp
                                                                           [App Opapp
                                                                              [ast.Ident («namespace».Short (mlit "^")), ast.Ident («namespace».Short (mlit " v24"))],
                                                                            Lit (StrLit (mlit "\n"))])
                                                                        (Let none
                                                                           (App Opapp
                                                                              [ast.Ident («namespace».Short (mlit "print")), ast.Ident («namespace».Short (mlit " v25"))])
                                                                           (Let (some (mlit " v26"))
                                                                              (App Opapp
                                                                                 [ast.Ident («namespace».Short (mlit "present_tot")),
                                                                                  ast.Ident («namespace».Short (mlit "p'"))])
                                                                              (Let (some (mlit " v27"))
                                                                                 (App Opapp
                                                                                    [App Opapp
                                                                                       [ast.Ident («namespace».Short (mlit "^")),
                                                                                        Lit
                                                                                          (StrLit
                                                                                             (mlit "  does not compose with "))],
                                                                                     ast.Ident («namespace».Short (mlit " v26"))])
                                                                                 (Let (some (mlit " v28"))
                                                                                    (App Opapp
                                                                                       [App Opapp
                                                                                          [ast.Ident («namespace».Short (mlit "^")),
                                                                                           ast.Ident («namespace».Short (mlit " v27"))],
                                                                                        Lit (StrLit (mlit "\n"))])
                                                                                    (App Opapp
                                                                                       [ast.Ident («namespace».Short (mlit "print")),
                                                                                        ast.Ident («namespace».Short (mlit " v28"))]))))))))))))),
                                                (Pcon (some («namespace».Long (mlit "Kernel") («namespace».Short (mlit "Acyclic")))) [Pvar (mlit "k")],
                                                 Let none
                                                   (App Opapp
                                                      [ast.Ident («namespace».Short (mlit "print")),
                                                       Lit (StrLit (mlit "SUCCESS: Dependency graph is acyclic!\n"))])
                                                   (Let (some (mlit " v29"))
                                                      (App Opapp
                                                         [App Opapp [ast.Ident («namespace».Short (mlit "-")), ast.Ident («namespace».Short (mlit "max_depth"))],
                                                          ast.Ident («namespace».Short (mlit "k"))])
                                                      (Let (some (mlit " v30"))
                                                         (App Opapp
                                                            [ast.Ident («namespace».Long (mlit "Int") («namespace».Short (mlit "toString"))), ast.Ident («namespace».Short (mlit " v29"))])
                                                         (Let (some (mlit " v31"))
                                                            (App Opapp
                                                               [App Opapp
                                                                  [ast.Ident («namespace».Short (mlit "^")),
                                                                   Lit (StrLit (mlit "  Longest checked path: "))],
                                                                ast.Ident («namespace».Short (mlit " v30"))])
                                                            (Let (some (mlit " v32"))
                                                               (App Opapp
                                                                  [App Opapp [ast.Ident («namespace».Short (mlit "^")), ast.Ident («namespace».Short (mlit " v31"))],
                                                                   Lit (StrLit (mlit "\n"))])
                                                               (App Opapp [ast.Ident («namespace».Short (mlit "print")), ast.Ident («namespace».Short (mlit " v32"))]))))))])))))])))
                      [(Pcon (some («namespace».Long (mlit "Kernel") («namespace».Short (mlit "Fail")))) [Pvar (mlit "s")],
                        App Opapp [ast.Ident («namespace».Short (mlit "print")), ast.Ident («namespace».Short (mlit "s"))]),
                       (Pany,App Opapp [ast.Ident («namespace».Short (mlit "print")), Lit (StrLit (mlit "Unhandled exception raised!\n"))])])))))] (mlit "main")

/- HOL4: ⊢ ml_cyclicityCheckerProg_env_14 = write «main» main_v ml_cyclicityCheckerProg_env_13 -/
def ml_cyclicityCheckerProg_env_14 : sem_env v :=
  write (mlit "main") main_v ml_cyclicityCheckerProg_env_13

/- HOL4: parse_strlit_innards_ind -/
theorem parse_strlit_innards_ind_thm :
    parse_strlit_innards_ind := by
  intro P h cs
  induction cs with
  | nil => intro acc; apply h; intro _; exact ⟨by intros; contradiction, by intros; rfl⟩
  | cons x xs ih =>
    intro acc
    apply h
    intro _
    constructor
    · intro y ys he
      cases he
      exact ih _
    · intro hn
      exact False.elim (hn x xs rfl)

end ml_cyclicityCheckerProg

namespace Aux.M15PartB
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ml_cyclicityCheckerProg
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def parser_quote : exp :=
  Con (some (Short (mlit "Some")))
    [Con none [App Opapp [ast.Ident (Long (mlit "List") (Short (mlit "rev"))),
        ast.Ident (Short (mlit "v16"))], ast.Ident (Short (mlit "v3"))]]

def parser_next : exp :=
  App Opapp [App Opapp [ast.Ident (Short (mlit "parse_strlit_innards")),
      ast.Ident (Short (mlit "v10"))],
    Con (some (Short (mlit "::")))
      [ast.Ident (Short (mlit "v11")), ast.Ident (Short (mlit "v16"))]]

def parser_body : exp :=
  Mat (ast.Ident (Short (mlit "v17")))
    (parser_cases parser_quote parser_next (Con (some (Short (mlit "None"))) []))

def parser_fn_env (cs : HOL.string) : sem_env v :=
  write (mlit "v17") (LIST_v CHAR_v cs)
    (write (mlit "parse_strlit_innards") parse_strlit_innards_v parser_base)

def parser_acc_env (cs acc : HOL.string) : sem_env v :=
  write (mlit "v16") (LIST_v CHAR_v acc) (parser_fn_env cs)

theorem parser_var {env : sem_env v} {name : «namespace».id modN varN}
    {P : v → Prop} {w : v} (h : nsLookup env.v name = some w) (hw : P w) :
    Eval env (ast.Ident name) P := Aux.M5PartA.varIff.mpr ⟨w,h,hw⟩

theorem parser_arrow :
    Arrow (LIST_TYPE CHAR)
      (Arrow (LIST_TYPE CHAR) (std_prelude.OPTION_TYPE (PAIR_TYPE (LIST_TYPE CHAR) (LIST_TYPE CHAR))))
      parse_strlit_innards parse_strlit_innards_v := by
  have step (cs : HOL.string)
      (ih : ∀ x xs, cs = x :: xs → AppReturns (LIST_TYPE CHAR xs) parse_strlit_innards_v
        (Arrow (LIST_TYPE CHAR)
          (std_prelude.OPTION_TYPE (PAIR_TYPE (LIST_TYPE CHAR) (LIST_TYPE CHAR)))
          (parse_strlit_innards xs))) :
      AppReturns (LIST_TYPE CHAR cs) parse_strlit_innards_v
        (Arrow (LIST_TYPE CHAR)
          (std_prelude.OPTION_TYPE (PAIR_TYPE (LIST_TYPE CHAR) (LIST_TYPE CHAR)))
          (parse_strlit_innards cs)) := by
    intro w hw rs po
    obtain rfl := (parser_list_value cs w).mp hw
    have he : Eval (parser_fn_env cs) (Fun (mlit "v16") parser_body)
        (Arrow (LIST_TYPE CHAR)
          (std_prelude.OPTION_TYPE (PAIR_TYPE (LIST_TYPE CHAR) (LIST_TYPE CHAR)))
          (parse_strlit_innards cs)) := by
      apply Eval_Fun
      intro av acc hav
      obtain rfl := (parser_list_value acc av).mp hav
      change Eval (parser_acc_env cs acc) parser_body _
      unfold parser_body
      apply parser_match (env := parser_acc_env cs acc) (cs := cs)
        (by exact parser_base_cons) (by exact parser_base_nil)
      · apply parser_var
        · simp only [parser_acc_env, parser_fn_env, write, namespaceProps.Aux.nsLookup_nsBind_eq]
          repeat' first | rfl | rw [if_pos rfl] | rw [if_neg (by intro h; cases h)]
        · exact (parser_list_value cs _).mpr rfl
      · intro xs hcs
        subst cs
        simp only [parse_strlit_innards]
        unfold parser_quote
        apply parser_some (env := write (mlit "v3") (LIST_v CHAR_v xs)
          (parser_acc_env (CHR 34 :: xs) acc)) (by exact parser_base_some)
        apply parser_pair
        · apply Eval_Arrow (LIST_TYPE CHAR) (LIST_TYPE CHAR) List.reverse _ _ _ acc
          · apply parser_var (w := ListProg.reverse_v) _ parser_reverse
            simpa [parser_acc_env, parser_fn_env, write,
              namespaceProps.Aux.nsLookup_nsBind_eq] using parser_base_rev
          · apply parser_var
            · simp only [parser_acc_env, parser_fn_env, write, namespaceProps.Aux.nsLookup_nsBind_eq]
              repeat' first | rfl | rw [if_pos rfl] | rw [if_neg (by intro h; cases h)]
            · exact (parser_list_value acc _).mpr rfl
        · apply parser_var (w := LIST_v CHAR_v xs)
          · simp only [write, namespaceProps.Aux.nsLookup_nsBind_eq, if_true]
          · exact (parser_list_value xs _).mpr rfl
      · intro x xs hcs hx
        have hi := ih x xs hcs
        subst cs
        simp only [parse_strlit_innards, if_neg hx]
        unfold parser_next
        apply Eval_Arrow (LIST_TYPE CHAR)
          (std_prelude.OPTION_TYPE (PAIR_TYPE (LIST_TYPE CHAR) (LIST_TYPE CHAR)))
          (parse_strlit_innards xs) _ _ _ (x :: acc)
        · apply parser_apply (P := LIST_TYPE CHAR xs)
          · apply parser_var (w := parse_strlit_innards_v) _ hi
            simp only [parser_acc_env, parser_fn_env, write, namespaceProps.Aux.nsLookup_nsBind_eq]
            repeat' first | rfl | rw [if_pos rfl] | rw [if_neg (by intro h; cases h)]
          · apply parser_var (w := LIST_v CHAR_v xs)
            · simp only [write, namespaceProps.Aux.nsLookup_nsBind_eq, if_true]
            · exact (parser_list_value xs _).mpr rfl
        · apply Aux.M5PartA.listCons (env := write (mlit "v10") (LIST_v CHAR_v xs)
            (write (mlit "v11") (CHAR_v x) (parser_acc_env (x :: xs) acc)))
            (by exact parser_base_cons)
          · apply parser_var
            · simp only [write, namespaceProps.Aux.nsLookup_nsBind_eq]
              repeat' first | rfl | rw [if_pos rfl] | rw [if_neg (by intro h; cases h)]
            · rfl
          · apply parser_var
            · simp only [parser_acc_env, write, namespaceProps.Aux.nsLookup_nsBind_eq]
              repeat' first | rfl | rw [if_pos rfl] | rw [if_neg (by intro h; cases h)]
            · exact (parser_list_value acc _).mpr rfl
      · intro hcs
        subst cs
        exact parser_none (env := parser_acc_env [] acc) (by exact parser_base_none)
    obtain ⟨u,m,p,hu,hpu⟩ := he rs po
    refine ⟨parser_fn_env cs,Fun (mlit "v16") parser_body,m,p,u,?_,hu,hpu⟩
    simp [parse_strlit_innards_v, do_opapp, ALL_DISTINCT, MAP, find_recfun,
      build_rec_env, FOLDR, parser_fn_env, parser_base, parser_body, parser_cases,
      parser_quote, parser_next, write]
  intro cs
  induction cs with
  | nil => exact step [] (by intro x xs h; cases h)
  | cons x xs ih =>
    apply step (x :: xs)
    intro y ys h
    cases h
    exact ih

def parser_start_env (cs : HOL.string) : sem_env v :=
  write (mlit "v7") (LIST_v CHAR_v cs) (merge_env ml_cyclicityCheckerProg_env init_env)

def parser_start_quote : exp :=
  App Opapp [App Opapp [ast.Ident (Short (mlit "parse_strlit_innards")),
    ast.Ident (Short (mlit "v3"))], Con (some (Short (mlit "[]"))) []]

def parser_start_cases : List (pat × exp) :=
  [(Pcon (some (Short (mlit "::"))) [Plit (ast.Char (CHR 34)), Pvar (mlit "v3")],
      parser_start_quote),
   (Pvar (mlit "v6"), Con (some (Short (mlit "None"))) [])]

theorem parser_start_match {env : sem_env v} {a : exp} {cs : HOL.string} {Q : v → Prop}
    (hc : lookup_cons (Short (mlit "::")) env = some (2,TypeStamp (mlit "::") 1 1))
    (ha : Eval env a (LIST_TYPE CHAR cs))
    (hq : ∀ xs, cs = CHR 34 :: xs →
      Eval (write (mlit "v3") (LIST_v CHAR_v xs) env) parser_start_quote Q)
    (hn : (∀ xs, cs ≠ CHR 34 :: xs) →
      Eval (write (mlit "v6") (LIST_v CHAR_v cs) env) (Con (some (Short (mlit "None"))) []) Q) :
    Eval env (Mat a parser_start_cases) Q := by
  apply Aux.M5PartA.matEval ha
  intro w hw s
  obtain rfl := (parser_list_value cs w).mp hw
  unfold lookup_cons at hc
  rcases env with ⟨⟨vs,ms⟩,ec⟩
  cases cs with
  | nil =>
    refine ⟨?_,_,_,hn (by intros; simp),?_⟩
    · simp [parser_start_cases, MAP, can_pmatch_all, LIST_v, pmatch, hc,
        same_type, same_ctor, LENGTH]
    · intro j
      simp [parser_start_cases, evaluate.evaluate_match_def, LIST_v, pmatch, hc,
        same_type, same_ctor, LENGTH, pat_bindings, pats_bindings, ALL_DISTINCT,
        alist_to_ns, nsAppend, write, nsBind]
  | cons x xs =>
    by_cases hx : x = CHR 34
    · subst x
      refine ⟨?_,_,_,hq xs rfl,?_⟩
      · simp [parser_start_cases, MAP, can_pmatch_all, LIST_v, CHAR_v, pmatch,
          pmatch_list, hc, same_type, same_ctor, LENGTH]
      · intro j
        simp [parser_start_cases, evaluate.evaluate_match_def, LIST_v, CHAR_v, pmatch,
          pmatch_list, hc, same_type, same_ctor, LENGTH, pat_bindings,
          pats_bindings, ALL_DISTINCT, alist_to_ns, nsAppend, nsBind, write]
    · refine ⟨?_,_,_,hn (by intro ys hy; exact hx (List.cons.inj hy).1),?_⟩
      · simp [parser_start_cases, MAP, can_pmatch_all, LIST_v, CHAR_v, pmatch,
          pmatch_list, hc, same_type, same_ctor, LENGTH, Ne.symm hx, lit_same_type]
      · intro j
        simp [parser_start_cases, evaluate.evaluate_match_def, LIST_v, CHAR_v, pmatch,
          pmatch_list, hc, same_type, same_ctor, LENGTH, Ne.symm hx, lit_same_type,
          pat_bindings, pats_bindings, ALL_DISTINCT, alist_to_ns, nsAppend, nsBind, write]

theorem parser_start_arrow :
    Arrow (LIST_TYPE CHAR) (std_prelude.OPTION_TYPE (PAIR_TYPE (LIST_TYPE CHAR) (LIST_TYPE CHAR)))
      parse_strlit parse_strlit_v := by
  unfold parse_strlit_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  intro w cs hw
  obtain rfl := (parser_list_value cs w).mp hw
  change Eval (parser_start_env cs)
    (Mat (ast.Ident (Short (mlit "v7"))) parser_start_cases) _
  apply parser_start_match (env := parser_start_env cs) (cs := cs)
    (by exact parser_base_cons)
  · apply parser_var (w := LIST_v CHAR_v cs)
    · simp [parser_start_env, write, namespaceProps.Aux.nsLookup_nsBind_eq]
    · exact (parser_list_value cs _).mpr rfl
  · intro xs he
    subst cs
    simp only [parse_strlit]
    unfold parser_start_quote
    apply Eval_Arrow (LIST_TYPE CHAR)
      (std_prelude.OPTION_TYPE (PAIR_TYPE (LIST_TYPE CHAR) (LIST_TYPE CHAR)))
      (parse_strlit_innards xs) _ _ _ []
    · apply Eval_Arrow (LIST_TYPE CHAR)
        (Arrow (LIST_TYPE CHAR) (std_prelude.OPTION_TYPE (PAIR_TYPE (LIST_TYPE CHAR) (LIST_TYPE CHAR))))
        parse_strlit_innards _ _ _ xs
      · apply parser_var (w := parse_strlit_innards_v) _ parser_arrow
        simp only [parser_start_env, ml_cyclicityCheckerProg_env, merge_env, write,
          namespaceProps.nsAppend_nsBind, namespaceProps.Aux.nsLookup_nsBind_eq]
        repeat' first | rfl | rw [if_pos rfl] | rw [if_neg (by intro h; cases h)]
      · apply parser_var (w := LIST_v CHAR_v xs)
        · simp only [write, namespaceProps.Aux.nsLookup_nsBind_eq, if_true]
        · exact (parser_list_value xs _).mpr rfl
    · exact Aux.M5PartA.listNil CHAR (by exact parser_base_nil)
  · intro hn
    have he : parse_strlit cs = none := by
      cases cs with
      | nil => rfl
      | cons x xs =>
        have hx : x ≠ CHR 34 := by intro h; exact hn xs (by rw [h])
        simp [parse_strlit, hx]
    rw [he]
    exact parser_none (by exact parser_base_none)

end Aux.M15PartB

namespace ml_cyclicityCheckerProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And

/- HOL4: hypotheses: none
conclusion:
  (LIST_TYPE CHAR --> OPTION_TYPE (PAIR_TYPE (LIST_TYPE CHAR) (LIST_TYPE CHAR))) parse_strlit parse_strlit_v -/
theorem parse_strlit_v_thm :
    Arrow (LIST_TYPE CHAR) (std_prelude.OPTION_TYPE (PAIR_TYPE (LIST_TYPE CHAR) (LIST_TYPE CHAR)))
      parse_strlit parse_strlit_v := by
  exact Aux.M15PartB.parser_start_arrow

/- HOL4: hypotheses: none
conclusion:
  (LIST_TYPE CHAR --> LIST_TYPE CHAR --> OPTION_TYPE (PAIR_TYPE (LIST_TYPE CHAR) (LIST_TYPE CHAR))) parse_strlit_innards
  parse_strlit_innards_v -/
theorem parse_strlit_innards_v_thm :
    Arrow (LIST_TYPE CHAR)
      (Arrow (LIST_TYPE CHAR) (std_prelude.OPTION_TYPE (PAIR_TYPE (LIST_TYPE CHAR) (LIST_TYPE CHAR))))
      parse_strlit_innards parse_strlit_innards_v := by
  exact Aux.M15PartB.parser_arrow

end ml_cyclicityCheckerProg
