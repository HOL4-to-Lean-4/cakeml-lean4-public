import CakeML.Prelude.InferenceSizes
import CakeML.Translator.MlPmatch
import CakeML.Translator.MlOptimise

noncomputable section
open Classical
namespace Aux.M5PartC
open HOL

theorem row {a b c : Type} [Nonempty c] (p : a → b) (f : a → c) (x : b) (l) (y : c)
    (yes : ∀ v, p v = x → y = f v)
    (no : (∀ v, p v ≠ x) → y = PMATCH x l) :
    y = PMATCH x (PMATCH_ROW p (fun _ => True) f :: l) := by
  rw [PMATCH,PMATCH_ROW,option_some]
  split
  next h => exact yes _ (Classical.epsilon_spec h).1
  next h => exact no (fun v e => h ⟨v,e,trivial⟩)

theorem lastRow {b c : Type} [Nonempty c] (x : b) (l) (y : c) :
    PMATCH x (PMATCH_ROW id (fun _ => True) (fun _ => y) :: l) = y := by
  symm
  exact row _ _ _ _ _ (fun _ _ => rfl) (fun h => (h x rfl).elim)

end Aux.M5PartC

namespace ml_pmatch_demo
open HOL mlstring
open ast hiding If Let Raise Handle Var
open «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And


/- HOL4: (∀t_'a_v. OPTION_v t_'a_v NONE = Conv (SOME (TypeStamp «None» 2 0)) []) ∧
  ∀t_'a_v a. OPTION_v t_'a_v (SOME a) = Conv (SOME (TypeStamp «Some» 2 1)) [t_'a_v a] -/
def OPTION_v {α : Type} (f : α → v) : Option α → v
  | none => Conv (some (TypeStamp (mlit "None") 2 0)) []
  | some x => Conv (some (TypeStamp (mlit "Some") 2 1)) [f x]
/- HOL4: (∀a v. OPTION_TYPE a NONE v ⇔ v = Conv (SOME (TypeStamp «None» 2 0)) []) ∧
  ∀a x_1_x2_1_ v.
    OPTION_TYPE a (SOME x_1_x2_1_) v ⇔ ∃v1_1. v = Conv (SOME (TypeStamp «Some» 2 1)) [v1_1] ∧ a x_1_x2_1_ v1_1 -/
def OPTION_TYPE {α : Type} (f : α → v → Prop) : Option α → v → Prop
  | none, u => u = Conv (some (TypeStamp (mlit "None") 2 0)) []
  | some x, u => ∃ y, u = Conv (some (TypeStamp (mlit "Some") 2 1)) [y] ∧ f x y

abbrev PO := Nat → Nat → Prop
/- HOL4: ml_pmatch_demo_env = write_cons «Some» (1,TypeStamp «Some» 2 1) (write_cons «None» (0,TypeStamp «None» 2 0) empty_env) -/
def ml_pmatch_demo_env : sem_env v :=
  write_cons (mlit "Some") (1,TypeStamp (mlit "Some") 2 1) (write_cons (mlit "None") (0,TypeStamp (mlit "None") 2 0) empty_env)

/- HOL4: foo_v =
  Closure (merge_env ml_pmatch_demo_env init_env) «v106»
    (Fun «v108»
       (Fun «v107»
          (Mat (App Opapp [Var (Short «v106»); Var (Short «v108»)])
             [(Pcon (SOME (Short «[]»)) [],Lit (IntLit 5));
              (Pcon (SOME (Short «::»)) [Pcon (SOME (Short «[]»)) []; Pvar «v6»],Lit (IntLit 5));
              (Pcon (SOME (Short «::»)) [Pcon (SOME (Short «::»)) [Pvar «v14»; Pvar «v13»]; Pcon (SOME (Short «[]»)) []],
               Lit (IntLit 5));
              (Pcon (SOME (Short «::»))
                 [Pcon (SOME (Short «::»)) [Pvar «v29»; Pvar «v27»];
                  Pcon (SOME (Short «::»)) [Pcon (SOME (Short «[]»)) []; Pvar «v26»]],Lit (IntLit 5));
              (Pcon (SOME (Short «::»))
                 [Pcon (SOME (Short «::»)) [Pvar «v44»; Pcon (SOME (Short «[]»)) []];
                  Pcon (SOME (Short «::»))
                    [Pcon (SOME (Short «::»)) [Pvar «v42»; Pcon (SOME (Short «[]»)) []]; Pvar «v41»]],
               App (Arith Add IntT)
                 [App (Arith Add IntT) [App (Arith Add IntT) [Var (Short «v44»); Var (Short «v42»)]; Lit (IntLit 3)];
                  Var (Short «v107»)]);
              (Pcon (SOME (Short «::»))
                 [Pcon (SOME (Short «::»)) [Pvar «v71»; Pcon (SOME (Short «::»)) [Pvar «v69»; Pvar «v67»]];
                  Pcon (SOME (Short «::»))
                    [Pcon (SOME (Short «::»)) [Pvar «v65»; Pcon (SOME (Short «[]»)) []]; Pvar «v64»]],Lit (IntLit 5));
              (Pcon (SOME (Short «::»))
                 [Pcon (SOME (Short «::»)) [Pvar «v104»; Pvar «v102»];
                  Pcon (SOME (Short «::»))
                    [Pcon (SOME (Short «::»)) [Pvar «v100»; Pcon (SOME (Short «::»)) [Pvar «v98»; Pvar «v96»]];
                     Pvar «v95»]],Lit (IntLit 5))]))) -/
def foo_v : v :=
  Closure (merge_env ml_pmatch_demo_env init_env) (mlit "v106")
    (ast.Fun (mlit "v108")
       (ast.Fun (mlit "v107")
          (ast.Mat (ast.App ast.Opapp [ast.Var (Short (mlit "v106")), ast.Var (Short (mlit "v108"))])
             [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Lit (ast.IntLit 5)),
              (ast.Pcon (some (Short (mlit "::"))) [ast.Pcon (some (Short (mlit "[]"))) [], ast.Pvar (mlit "v6")],ast.Lit (ast.IntLit 5)),
              (ast.Pcon (some (Short (mlit "::"))) [ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v14"), ast.Pvar (mlit "v13")], ast.Pcon (some (Short (mlit "[]"))) []],
               ast.Lit (ast.IntLit 5)),
              (ast.Pcon (some (Short (mlit "::")))
                 [ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v29"), ast.Pvar (mlit "v27")],
                  ast.Pcon (some (Short (mlit "::"))) [ast.Pcon (some (Short (mlit "[]"))) [], ast.Pvar (mlit "v26")]],ast.Lit (ast.IntLit 5)),
              (ast.Pcon (some (Short (mlit "::")))
                 [ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v44"), ast.Pcon (some (Short (mlit "[]"))) []],
                  ast.Pcon (some (Short (mlit "::")))
                    [ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v42"), ast.Pcon (some (Short (mlit "[]"))) []], ast.Pvar (mlit "v41")]],
               ast.App (Arith ast.Add IntT)
                 [ast.App (Arith ast.Add IntT) [ast.App (Arith ast.Add IntT) [ast.Var (Short (mlit "v44")), ast.Var (Short (mlit "v42"))], ast.Lit (ast.IntLit 3)],
                  ast.Var (Short (mlit "v107"))]),
              (ast.Pcon (some (Short (mlit "::")))
                 [ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v71"), ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v69"), ast.Pvar (mlit "v67")]],
                  ast.Pcon (some (Short (mlit "::")))
                    [ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v65"), ast.Pcon (some (Short (mlit "[]"))) []], ast.Pvar (mlit "v64")]],ast.Lit (ast.IntLit 5)),
              (ast.Pcon (some (Short (mlit "::")))
                 [ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v104"), ast.Pvar (mlit "v102")],
                  ast.Pcon (some (Short (mlit "::")))
                    [ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v100"), ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v98"), ast.Pvar (mlit "v96")]],
                     ast.Pvar (mlit "v95")]],ast.Lit (ast.IntLit 5))])))

/- HOL4: ml_pmatch_demo_env_0 = write «foo» foo_v ml_pmatch_demo_env -/
def ml_pmatch_demo_env_0 : sem_env v :=
  write (mlit "foo") foo_v ml_pmatch_demo_env

/- HOL4: ml_pmatch_demo_env_1 =
  write_cons «Black» (3,TypeStamp «Black» 3 2)
    (write_cons «Red» (3,TypeStamp «Red» 3 1) (write_cons «Empty» (0,TypeStamp «Empty» 3 0) ml_pmatch_demo_env_0)) -/
def ml_pmatch_demo_env_1 : sem_env v :=
  write_cons (mlit "Black") (3,TypeStamp (mlit "Black") 3 2)
    (write_cons (mlit "Red") (3,TypeStamp (mlit "Red") 3 1) (write_cons (mlit "Empty") (0,TypeStamp (mlit "Empty") 3 0) ml_pmatch_demo_env_0))

/- HOL4: balance_black_v =
  Closure (merge_env ml_pmatch_demo_env_1 init_env) «v136»
    (Fun «v138»
       (Fun «v137»
          (Mat (Con NONE [Var (Short «v136»); Var (Short «v137»)])
             [(Pcon NONE
                 [Pcon (SOME (Short «Red»))
                    [Pcon (SOME (Short «Red»)) [Pvar «v32»; Pvar «v30»; Pvar «v28»]; Pvar «v26»; Pvar «v24»];
                  Pvar «v23»],
               Con (SOME (Short «Red»))
                 [Con (SOME (Short «Black»)) [Var (Short «v32»); Var (Short «v30»); Var (Short «v28»)];
                  Var (Short «v26»);
                  Con (SOME (Short «Black»)) [Var (Short «v24»); Var (Short «v138»); Var (Short «v23»)]]);
              (Pcon NONE
                 [Pcon (SOME (Short «Red»))
                    [Pvar «v65»; Pvar «v63»; Pcon (SOME (Short «Red»)) [Pvar «v61»; Pvar «v59»; Pvar «v57»]];
                  Pvar «v56»],
               Con (SOME (Short «Red»))
                 [Con (SOME (Short «Black»)) [Var (Short «v65»); Var (Short «v63»); Var (Short «v61»)];
                  Var (Short «v59»);
                  Con (SOME (Short «Black»)) [Var (Short «v57»); Var (Short «v138»); Var (Short «v56»)]]);
              (Pcon NONE
                 [Pvar «v98»;
                  Pcon (SOME (Short «Red»))
                    [Pcon (SOME (Short «Red»)) [Pvar «v96»; Pvar «v94»; Pvar «v92»]; Pvar «v90»; Pvar «v89»]],
               Con (SOME (Short «Red»))
                 [Con (SOME (Short «Black»)) [Var (Short «v98»); Var (Short «v138»); Var (Short «v96»)];
                  Var (Short «v94»);
                  Con (SOME (Short «Black»)) [Var (Short «v92»); Var (Short «v90»); Var (Short «v89»)]]);
              (Pcon NONE
                 [Pvar «v131»;
                  Pcon (SOME (Short «Red»))
                    [Pvar «v129»; Pvar «v127»; Pcon (SOME (Short «Red»)) [Pvar «v125»; Pvar «v123»; Pvar «v122»]]],
               Con (SOME (Short «Red»))
                 [Con (SOME (Short «Black»)) [Var (Short «v131»); Var (Short «v138»); Var (Short «v129»)];
                  Var (Short «v127»);
                  Con (SOME (Short «Black»)) [Var (Short «v125»); Var (Short «v123»); Var (Short «v122»)]]);
              (Pvar «v135»,Con (SOME (Short «Black»)) [Var (Short «v136»); Var (Short «v138»); Var (Short «v137»)])]))) -/
def balance_black_v : v :=
  Closure (merge_env ml_pmatch_demo_env_1 init_env) (mlit "v136")
    (ast.Fun (mlit "v138")
       (ast.Fun (mlit "v137")
          (ast.Mat (ast.Con none [ast.Var (Short (mlit "v136")), ast.Var (Short (mlit "v137"))])
             [(ast.Pcon none
                 [ast.Pcon (some (Short (mlit "Red")))
                    [ast.Pcon (some (Short (mlit "Red"))) [ast.Pvar (mlit "v32"), ast.Pvar (mlit "v30"), ast.Pvar (mlit "v28")], ast.Pvar (mlit "v26"), ast.Pvar (mlit "v24")],
                  ast.Pvar (mlit "v23")],
               ast.Con (some (Short (mlit "Red")))
                 [ast.Con (some (Short (mlit "Black"))) [ast.Var (Short (mlit "v32")), ast.Var (Short (mlit "v30")), ast.Var (Short (mlit "v28"))],
                  ast.Var (Short (mlit "v26")),
                  ast.Con (some (Short (mlit "Black"))) [ast.Var (Short (mlit "v24")), ast.Var (Short (mlit "v138")), ast.Var (Short (mlit "v23"))]]),
              (ast.Pcon none
                 [ast.Pcon (some (Short (mlit "Red")))
                    [ast.Pvar (mlit "v65"), ast.Pvar (mlit "v63"), ast.Pcon (some (Short (mlit "Red"))) [ast.Pvar (mlit "v61"), ast.Pvar (mlit "v59"), ast.Pvar (mlit "v57")]],
                  ast.Pvar (mlit "v56")],
               ast.Con (some (Short (mlit "Red")))
                 [ast.Con (some (Short (mlit "Black"))) [ast.Var (Short (mlit "v65")), ast.Var (Short (mlit "v63")), ast.Var (Short (mlit "v61"))],
                  ast.Var (Short (mlit "v59")),
                  ast.Con (some (Short (mlit "Black"))) [ast.Var (Short (mlit "v57")), ast.Var (Short (mlit "v138")), ast.Var (Short (mlit "v56"))]]),
              (ast.Pcon none
                 [ast.Pvar (mlit "v98"),
                  ast.Pcon (some (Short (mlit "Red")))
                    [ast.Pcon (some (Short (mlit "Red"))) [ast.Pvar (mlit "v96"), ast.Pvar (mlit "v94"), ast.Pvar (mlit "v92")], ast.Pvar (mlit "v90"), ast.Pvar (mlit "v89")]],
               ast.Con (some (Short (mlit "Red")))
                 [ast.Con (some (Short (mlit "Black"))) [ast.Var (Short (mlit "v98")), ast.Var (Short (mlit "v138")), ast.Var (Short (mlit "v96"))],
                  ast.Var (Short (mlit "v94")),
                  ast.Con (some (Short (mlit "Black"))) [ast.Var (Short (mlit "v92")), ast.Var (Short (mlit "v90")), ast.Var (Short (mlit "v89"))]]),
              (ast.Pcon none
                 [ast.Pvar (mlit "v131"),
                  ast.Pcon (some (Short (mlit "Red")))
                    [ast.Pvar (mlit "v129"), ast.Pvar (mlit "v127"), ast.Pcon (some (Short (mlit "Red"))) [ast.Pvar (mlit "v125"), ast.Pvar (mlit "v123"), ast.Pvar (mlit "v122")]]],
               ast.Con (some (Short (mlit "Red")))
                 [ast.Con (some (Short (mlit "Black"))) [ast.Var (Short (mlit "v131")), ast.Var (Short (mlit "v138")), ast.Var (Short (mlit "v129"))],
                  ast.Var (Short (mlit "v127")),
                  ast.Con (some (Short (mlit "Black"))) [ast.Var (Short (mlit "v125")), ast.Var (Short (mlit "v123")), ast.Var (Short (mlit "v122"))]]),
              (ast.Pvar (mlit "v135"),ast.Con (some (Short (mlit "Black"))) [ast.Var (Short (mlit "v136")), ast.Var (Short (mlit "v138")), ast.Var (Short (mlit "v137"))])])))

/- HOL4: ml_pmatch_demo_env_2 = write «balance_black» balance_black_v ml_pmatch_demo_env_1 -/
def ml_pmatch_demo_env_2 : sem_env v :=
  write (mlit "balance_black") balance_black_v ml_pmatch_demo_env_1

/- HOL4: ml_pmatch_demo_env_3 =
  write_cons «Op» (2,TypeStamp «Op» 4 7)
    (write_cons «Call» (3,TypeStamp «Call» 4 6)
       (write_cons «Tick» (1,TypeStamp «Tick» 4 5)
          (write_cons «Handle» (2,TypeStamp «Handle» 4 4)
             (write_cons «Raise» (1,TypeStamp «Raise» 4 3)
                (write_cons «Let» (2,TypeStamp «Let» 4 2)
                   (write_cons «If» (3,TypeStamp «If» 4 1)
                      (write_cons «Var» (1,TypeStamp «Var» 4 0) ml_pmatch_demo_env_2))))))) -/
def ml_pmatch_demo_env_3 : sem_env v :=
  write_cons (mlit "Op") (2,TypeStamp (mlit "Op") 4 7)
    (write_cons (mlit "Call") (3,TypeStamp (mlit "Call") 4 6)
       (write_cons (mlit "Tick") (1,TypeStamp (mlit "Tick") 4 5)
          (write_cons (mlit "Handle") (2,TypeStamp (mlit "Handle") 4 4)
             (write_cons (mlit "Raise") (1,TypeStamp (mlit "Raise") 4 3)
                (write_cons (mlit "Let") (2,TypeStamp (mlit "Let") 4 2)
                   (write_cons (mlit "If") (3,TypeStamp (mlit "If") 4 1)
                      (write_cons (mlit "Var") (1,TypeStamp (mlit "Var") 4 0) ml_pmatch_demo_env_2)))))))

/- HOL4: dest_seq_v =
  Closure (merge_env ml_pmatch_demo_env_3 init_env) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Short «Let»))
           [Pcon (SOME (Short «::»)) [Pvar «v8»; Pcon (SOME (Short «::»)) [Pvar «v7»; Pcon (SOME (Short «[]»)) []]];
            Pcon (SOME (Short «Var»)) [Plit (IntLit 1)]],
         Con (SOME (Short «Some»)) [Con NONE [Var (Short «v8»); Var (Short «v7»)]]);
        (Pvar «v12»,Con (SOME (Short «None»)) [])]) -/
def dest_seq_v : v :=
  Closure (merge_env ml_pmatch_demo_env_3 init_env) (mlit "v13")
    (ast.Mat (ast.Var (Short (mlit "v13")))
       [(ast.Pcon (some (Short (mlit "Let")))
           [ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v8"), ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v7"), ast.Pcon (some (Short (mlit "[]"))) []]],
            ast.Pcon (some (Short (mlit "Var"))) [Plit (ast.IntLit 1)]],
         ast.Con (some (Short (mlit "Some"))) [ast.Con none [ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7"))]]),
        (ast.Pvar (mlit "v12"),ast.Con (some (Short (mlit "None"))) [])])

/- HOL4: ml_pmatch_demo_env_4 = write «dest_seq» dest_seq_v ml_pmatch_demo_env_3 -/
def ml_pmatch_demo_env_4 : sem_env v :=
  write (mlit "dest_seq") dest_seq_v ml_pmatch_demo_env_3

/- HOL4: ml_pmatch_demo_env_5 =
  write_cons «Tyapp» (2,TypeStamp «Tyapp» 5 1) (write_cons «Tyvar» (1,TypeStamp «Tyvar» 5 0) ml_pmatch_demo_env_4) -/
def ml_pmatch_demo_env_5 : sem_env v :=
  write_cons (mlit "Tyapp") (2,TypeStamp (mlit "Tyapp") 5 1) (write_cons (mlit "Tyvar") (1,TypeStamp (mlit "Tyvar") 5 0) ml_pmatch_demo_env_4)

/- HOL4: ml_pmatch_demo_env_6 =
  write_cons «Abs» (2,TypeStamp «Abs» 6 3)
    (write_cons «Comb» (2,TypeStamp «Comb» 6 2)
       (write_cons «Const» (2,TypeStamp «Const» 6 1) (write_cons «Vart» (2,TypeStamp «Vart» 6 0) ml_pmatch_demo_env_5))) -/
def ml_pmatch_demo_env_6 : sem_env v :=
  write_cons (mlit "Abs") (2,TypeStamp (mlit "Abs") 6 3)
    (write_cons (mlit "Comb") (2,TypeStamp (mlit "Comb") 6 2)
       (write_cons (mlit "Const") (2,TypeStamp (mlit "Const") 6 1) (write_cons (mlit "Vart") (2,TypeStamp (mlit "Vart") 6 0) ml_pmatch_demo_env_5)))

/- HOL4: trans_v =
  Closure (merge_env ml_pmatch_demo_env_6 init_env) «v37»
    (Fun «v38»
       (Mat (Con NONE [Var (Short «v37»); Var (Short «v38»)])
          [(Pcon NONE
              [Pcon (SOME (Short «Comb»))
                 [Pcon (SOME (Short «Comb»)) [Pcon (SOME (Short «Const»)) [Plit (StrLit «=»); Pvar «v32»]; Pvar «v30»];
                  Pvar «v28»];
               Pcon (SOME (Short «Comb»))
                 [Pcon (SOME (Short «Comb»)) [Pcon (SOME (Short «Const»)) [Plit (StrLit «=»); Pvar «v26»]; Pvar «v24»];
                  Pvar «v23»]],
            Con (SOME (Short «::»))
              [Lit (Char #"y");
               Con (SOME (Short «::»))
                 [Lit (Char #"e"); Con (SOME (Short «::»)) [Lit (Char #"s"); Con (SOME (Short «[]»)) []]]]);
           (Pvar «v36»,
            Con (SOME (Short «::»))
              [Lit (Char #"n"); Con (SOME (Short «::»)) [Lit (Char #"o"); Con (SOME (Short «[]»)) []]])])) -/
def trans_v : v :=
  Closure (merge_env ml_pmatch_demo_env_6 init_env) (mlit "v37")
    (ast.Fun (mlit "v38")
       (ast.Mat (ast.Con none [ast.Var (Short (mlit "v37")), ast.Var (Short (mlit "v38"))])
          [(ast.Pcon none
              [ast.Pcon (some (Short (mlit "Comb")))
                 [ast.Pcon (some (Short (mlit "Comb"))) [ast.Pcon (some (Short (mlit "Const"))) [Plit (ast.StrLit (mlit "=")), ast.Pvar (mlit "v32")], ast.Pvar (mlit "v30")],
                  ast.Pvar (mlit "v28")],
               ast.Pcon (some (Short (mlit "Comb")))
                 [ast.Pcon (some (Short (mlit "Comb"))) [ast.Pcon (some (Short (mlit "Const"))) [Plit (ast.StrLit (mlit "=")), ast.Pvar (mlit "v26")], ast.Pvar (mlit "v24")],
                  ast.Pvar (mlit "v23")]],
            ast.Con (some (Short (mlit "::")))
              [ast.Lit (ast.Char (CHR 121)),
               ast.Con (some (Short (mlit "::")))
                 [ast.Lit (ast.Char (CHR 101)), ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (CHR 115)), ast.Con (some (Short (mlit "[]"))) []]]]),
           (ast.Pvar (mlit "v36"),
            ast.Con (some (Short (mlit "::")))
              [ast.Lit (ast.Char (CHR 110)), ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (CHR 111)), ast.Con (some (Short (mlit "[]"))) []]])]))

/- HOL4: ml_pmatch_demo_env_7 = write «trans» trans_v ml_pmatch_demo_env_6 -/
def ml_pmatch_demo_env_7 : sem_env v :=
  write (mlit "trans") trans_v ml_pmatch_demo_env_6

/- HOL4: codomain_v =
  Closure (merge_env ml_pmatch_demo_env_7 init_env) «v25»
    (Mat (Var (Short «v25»))
       [(Pcon (SOME (Short «Tyapp»))
           [Pvar «v20»; Pcon (SOME (Short «::»)) [Pvar «v18»; Pcon (SOME (Short «::»)) [Pvar «v16»; Pvar «v15»]]],
         Var (Short «v16»)); (Pvar «v24»,Var (Short «v25»))]) -/
def codomain_v : v :=
  Closure (merge_env ml_pmatch_demo_env_7 init_env) (mlit "v25")
    (ast.Mat (ast.Var (Short (mlit "v25")))
       [(ast.Pcon (some (Short (mlit "Tyapp")))
           [ast.Pvar (mlit "v20"), ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v18"), ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v16"), ast.Pvar (mlit "v15")]]],
         ast.Var (Short (mlit "v16"))), (ast.Pvar (mlit "v24"),ast.Var (Short (mlit "v25")))])

/- HOL4: ml_pmatch_demo_env_8 = write «codomain» codomain_v ml_pmatch_demo_env_7 -/
def ml_pmatch_demo_env_8 : sem_env v :=
  write (mlit "codomain") codomain_v ml_pmatch_demo_env_7

/- HOL4: rev_assocd_v =
  Recclosure (merge_env ml_pmatch_demo_env_8 init_env)
    [(«rev_assocd»,«v19»,
      Fun «v21»
        (Fun «v20»
           (Mat (Var (Short «v21»))
              [(Pcon (SOME (Short «::»)) [Pcon NONE [Pvar «v14»; Pvar «v12»]; Pvar «v11»],
                If (App Equality [Var (Short «v12»); Var (Short «v19»)]) (Var (Short «v14»))
                  (App Opapp
                     [App Opapp [App Opapp [Var (Short «rev_assocd»); Var (Short «v19»)]; Var (Short «v11»)];
                      Var (Short «v20»)])); (Pvar «v18»,Var (Short «v20»))])))] «rev_assocd» -/
def rev_assocd_v : v :=
  Recclosure (merge_env ml_pmatch_demo_env_8 init_env)
    [((mlit "rev_assocd"),(mlit "v19"),
      ast.Fun (mlit "v21")
        (ast.Fun (mlit "v20")
           (ast.Mat (ast.Var (Short (mlit "v21")))
              [(ast.Pcon (some (Short (mlit "::"))) [ast.Pcon none [ast.Pvar (mlit "v14"), ast.Pvar (mlit "v12")], ast.Pvar (mlit "v11")],
                ast.If (ast.App Equality [ast.Var (Short (mlit "v12")), ast.Var (Short (mlit "v19"))]) (ast.Var (Short (mlit "v14")))
                  (ast.App ast.Opapp
                     [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "rev_assocd")), ast.Var (Short (mlit "v19"))], ast.Var (Short (mlit "v11"))],
                      ast.Var (Short (mlit "v20"))])), (ast.Pvar (mlit "v18"),ast.Var (Short (mlit "v20")))])))] (mlit "rev_assocd")

/- HOL4: ml_pmatch_demo_env_9 = write «rev_assocd» rev_assocd_v ml_pmatch_demo_env_8 -/
def ml_pmatch_demo_env_9 : sem_env v :=
  write (mlit "rev_assocd") rev_assocd_v ml_pmatch_demo_env_8

/- HOL4: alphavars_v =
  Recclosure (merge_env ml_pmatch_demo_env_9 init_env)
    [(«alphavars»,«v5»,
      Fun «v6»
        (Fun «v7»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],App Equality [Var (Short «v6»); Var (Short «v7»)]);
               (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                Mat (Var (Short «v4»))
                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                    Log Orelse
                      (Log Andalso (App Equality [Var (Short «v2»); Var (Short «v6»)])
                         (App Equality [Var (Short «v1»); Var (Short «v7»)]))
                      (Log Andalso
                         (Log Andalso (App (Arith Not BoolT) [App Equality [Var (Short «v2»); Var (Short «v6»)]])
                            (App (Arith Not BoolT) [App Equality [Var (Short «v1»); Var (Short «v7»)]]))
                         (App Opapp
                            [App Opapp [App Opapp [Var (Short «alphavars»); Var (Short «v3»)]; Var (Short «v6»)];
                             Var (Short «v7»)])))])])))] «alphavars» -/
def alphavars_v : v :=
  Recclosure (merge_env ml_pmatch_demo_env_9 init_env)
    [((mlit "alphavars"),(mlit "v5"),
      ast.Fun (mlit "v6")
        (ast.Fun (mlit "v7")
           (ast.Mat (ast.Var (Short (mlit "v5")))
              [(ast.Pcon (some (Short (mlit "[]"))) [],ast.App Equality [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v7"))]),
               (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")],
                ast.Mat (ast.Var (Short (mlit "v4")))
                  [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
                    ast.Log Orelse
                      (ast.Log Andalso (ast.App Equality [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v6"))])
                         (ast.App Equality [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v7"))]))
                      (ast.Log Andalso
                         (ast.Log Andalso (ast.App (Arith ast.Not BoolT) [ast.App Equality [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v6"))]])
                            (ast.App (Arith ast.Not BoolT) [ast.App Equality [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v7"))]]))
                         (ast.App ast.Opapp
                            [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "alphavars")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v6"))],
                             ast.Var (Short (mlit "v7"))])))])])))] (mlit "alphavars")

/- HOL4: ml_pmatch_demo_env_10 = write «alphavars» alphavars_v ml_pmatch_demo_env_9 -/
def ml_pmatch_demo_env_10 : sem_env v :=
  write (mlit "alphavars") alphavars_v ml_pmatch_demo_env_9

/- HOL4: variant_v = Closure (merge_env ml_pmatch_demo_env_10 init_env) «v2» (Fun «v1» (Var (Short «v1»))) -/
def variant_v : v :=
  Closure (merge_env ml_pmatch_demo_env_10 init_env) (mlit "v2") (ast.Fun (mlit "v1") (ast.Var (Short (mlit "v1"))))

/- HOL4: ml_pmatch_demo_env_11 = write «variant» variant_v ml_pmatch_demo_env_10 -/
def ml_pmatch_demo_env_11 : sem_env v :=
  write (mlit "variant") variant_v ml_pmatch_demo_env_10

/- HOL4: vfree_in_v =
  Recclosure (merge_env ml_pmatch_demo_env_11 init_env)
    [(«vfree_in»,«v9»,
      Fun «v10»
        (Mat (Var (Short «v10»))
           [(Pcon (SOME (Short «Vart»)) [Pvar «v2»; Pvar «v1»],App Equality [Var (Short «v10»); Var (Short «v9»)]);
            (Pcon (SOME (Short «Const»)) [Pvar «v4»; Pvar «v3»],App Equality [Var (Short «v10»); Var (Short «v9»)]);
            (Pcon (SOME (Short «Comb»)) [Pvar «v6»; Pvar «v5»],
             Log Orelse (App Opapp [App Opapp [Var (Short «vfree_in»); Var (Short «v9»)]; Var (Short «v6»)])
               (App Opapp [App Opapp [Var (Short «vfree_in»); Var (Short «v9»)]; Var (Short «v5»)]));
            (Pcon (SOME (Short «Abs»)) [Pvar «v8»; Pvar «v7»],
             Log Andalso (App (Arith Not BoolT) [App Equality [Var (Short «v9»); Var (Short «v8»)]])
               (App Opapp [App Opapp [Var (Short «vfree_in»); Var (Short «v9»)]; Var (Short «v7»)]))]))] «vfree_in» -/
def vfree_in_v : v :=
  Recclosure (merge_env ml_pmatch_demo_env_11 init_env)
    [((mlit "vfree_in"),(mlit "v9"),
      ast.Fun (mlit "v10")
        (ast.Mat (ast.Var (Short (mlit "v10")))
           [(ast.Pcon (some (Short (mlit "Vart"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.App Equality [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9"))]),
            (ast.Pcon (some (Short (mlit "Const"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")],ast.App Equality [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9"))]),
            (ast.Pcon (some (Short (mlit "Comb"))) [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5")],
             ast.Log Orelse (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "vfree_in")), ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v6"))])
               (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "vfree_in")), ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v5"))])),
            (ast.Pcon (some (Short (mlit "Abs"))) [ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7")],
             ast.Log Andalso (ast.App (Arith ast.Not BoolT) [ast.App Equality [ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8"))]])
               (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "vfree_in")), ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v7"))]))]))] (mlit "vfree_in")

/- HOL4: ml_pmatch_demo_env_12 = write «vfree_in» vfree_in_v ml_pmatch_demo_env_11 -/
def ml_pmatch_demo_env_12 : sem_env v :=
  write (mlit "vfree_in") vfree_in_v ml_pmatch_demo_env_11

/- HOL4: is_var_v =
  Closure (merge_env ml_pmatch_demo_env_12 init_env) «v9»
    (Mat (Var (Short «v9»))
       [(Pcon (SOME (Short «Vart»)) [Pvar «v2»; Pvar «v1»],
         App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Const»)) [Pvar «v4»; Pvar «v3»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Comb»)) [Pvar «v6»; Pvar «v5»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Abs»)) [Pvar «v8»; Pvar «v7»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def is_var_v : v :=
  Closure (merge_env ml_pmatch_demo_env_12 init_env) (mlit "v9")
    (ast.Mat (ast.Var (Short (mlit "v9")))
       [(ast.Pcon (some (Short (mlit "Vart"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
         ast.App (ast.Test (ast.Compare Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]),
        (ast.Pcon (some (Short (mlit "Const"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")],
         ast.App (ast.Test (ast.Compare Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]),
        (ast.Pcon (some (Short (mlit "Comb"))) [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5")],ast.App (ast.Test (ast.Compare Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]),
        (ast.Pcon (some (Short (mlit "Abs"))) [ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7")],ast.App (ast.Test (ast.Compare Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])])

/- HOL4: ml_pmatch_demo_env_13 = write «is_var» is_var_v ml_pmatch_demo_env_12 -/
def ml_pmatch_demo_env_13 : sem_env v :=
  write (mlit "is_var") is_var_v ml_pmatch_demo_env_12

/- HOL4: filter_v =
  Recclosure (merge_env ml_pmatch_demo_env_13 init_env)
    [(«filter»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             If (App Opapp [Var (Short «v3»); Var (Short «v2»)])
               (Con (SOME (Short «::»))
                  [Var (Short «v2»); App Opapp [App Opapp [Var (Short «filter»); Var (Short «v3»)]; Var (Short «v1»)]])
               (App Opapp [App Opapp [Var (Short «filter»); Var (Short «v3»)]; Var (Short «v1»)]))]))] «filter» -/
def filter_v : v :=
  Recclosure (merge_env ml_pmatch_demo_env_13 init_env)
    [((mlit "filter"),(mlit "v3"),
      ast.Fun (mlit "v4")
        (ast.Mat (ast.Var (Short (mlit "v4")))
           [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []),
            (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
             ast.If (ast.App ast.Opapp [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2"))])
               (ast.Con (some (Short (mlit "::")))
                  [ast.Var (Short (mlit "v2")), ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "filter")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))]])
               (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "filter")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))]))]))] (mlit "filter")

/- HOL4: ml_pmatch_demo_env_14 = write «filter» filter_v ml_pmatch_demo_env_13 -/
def ml_pmatch_demo_env_14 : sem_env v :=
  write (mlit "filter") filter_v ml_pmatch_demo_env_13

/- HOL4: exists_v =
  Recclosure (merge_env ml_pmatch_demo_env_14 init_env)
    [(«exists»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Log Orelse (App Opapp [Var (Short «v3»); Var (Short «v2»)])
               (App Opapp [App Opapp [Var (Short «exists»); Var (Short «v3»)]; Var (Short «v1»)]))]))] «exists» -/
def exists_v : v :=
  Recclosure (merge_env ml_pmatch_demo_env_14 init_env)
    [((mlit "exists"),(mlit "v3"),
      ast.Fun (mlit "v4")
        (ast.Mat (ast.Var (Short (mlit "v4")))
           [(ast.Pcon (some (Short (mlit "[]"))) [],ast.App (ast.Test (ast.Compare Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]),
            (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
             ast.Log Orelse (ast.App ast.Opapp [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2"))])
               (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "exists")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))]))]))] (mlit "exists")

/- HOL4: ml_pmatch_demo_env_15 = write «exists» exists_v ml_pmatch_demo_env_14 -/
def ml_pmatch_demo_env_15 : sem_env v :=
  write (mlit "exists") exists_v ml_pmatch_demo_env_14

/- HOL4: vsubst_aux_v =
  Recclosure (merge_env ml_pmatch_demo_env_15 init_env)
    [(«vsubst_aux»,«v20»,
      Fun «v21»
        (Mat (Var (Short «v21»))
           [(Pcon (SOME (Short «Vart»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [App Opapp [App Opapp [Var (Short «rev_assocd»); Var (Short «v21»)]; Var (Short «v20»)];
                Var (Short «v21»)]); (Pcon (SOME (Short «Const»)) [Pvar «v4»; Pvar «v3»],Var (Short «v21»));
            (Pcon (SOME (Short «Comb»)) [Pvar «v8»; Pvar «v7»],
             Let (SOME «v6») (App Opapp [App Opapp [Var (Short «vsubst_aux»); Var (Short «v20»)]; Var (Short «v8»)])
               (Let (SOME «v5») (App Opapp [App Opapp [Var (Short «vsubst_aux»); Var (Short «v20»)]; Var (Short «v7»)])
                  (Con (SOME (Short «Comb»)) [Var (Short «v6»); Var (Short «v5»)])));
            (Pcon (SOME (Short «Abs»)) [Pvar «v19»; Pvar «v18»],
             If (App (Arith Not BoolT) [App Opapp [Var (Short «is_var»); Var (Short «v19»)]]) (Var (Short «v21»))
               (Let (SOME «v14»)
                  (App Opapp
                     [App Opapp
                        [Var (Short «filter»);
                         Fun «v17»
                           (Mat (Var (Short «v17»))
                              [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                                App (Arith Not BoolT) [App Equality [Var (Short «v15»); Var (Short «v19»)]])])];
                      Var (Short «v20»)])
                  (If (App Equality [Var (Short «v14»); Con (SOME (Short «[]»)) []]) (Var (Short «v21»))
                     (Let (SOME «v13»)
                        (App Opapp [App Opapp [Var (Short «vsubst_aux»); Var (Short «v14»)]; Var (Short «v18»)])
                        (If
                           (App Opapp
                              [App Opapp
                                 [Var (Short «exists»);
                                  Fun «v11»
                                    (Mat (Var (Short «v11»))
                                       [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                                         Log Andalso
                                           (App Opapp
                                              [App Opapp [Var (Short «vfree_in»); Var (Short «v19»)]; Var (Short «v10»)])
                                           (App Opapp
                                              [App Opapp [Var (Short «vfree_in»); Var (Short «v9»)]; Var (Short «v18»)]))])];
                               Var (Short «v14»)])
                           (Let (SOME «v12»)
                              (App Opapp
                                 [App Opapp
                                    [Var (Short «variant»);
                                     Con (SOME (Short «::»)) [Var (Short «v13»); Con (SOME (Short «[]»)) []]];
                                  Var (Short «v19»)])
                              (Con (SOME (Short «Abs»))
                                 [Var (Short «v12»);
                                  App Opapp
                                    [App Opapp
                                       [Var (Short «vsubst_aux»);
                                        Con (SOME (Short «::»))
                                          [Con NONE [Var (Short «v12»); Var (Short «v19»)]; Var (Short «v14»)]];
                                     Var (Short «v18»)]]))
                           (Con (SOME (Short «Abs»)) [Var (Short «v19»); Var (Short «v13»)]))))))]))] «vsubst_aux» -/
def vsubst_aux_v : v :=
  Recclosure (merge_env ml_pmatch_demo_env_15 init_env)
    [((mlit "vsubst_aux"),(mlit "v20"),
      ast.Fun (mlit "v21")
        (ast.Mat (ast.Var (Short (mlit "v21")))
           [(ast.Pcon (some (Short (mlit "Vart"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
             ast.App ast.Opapp
               [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "rev_assocd")), ast.Var (Short (mlit "v21"))], ast.Var (Short (mlit "v20"))],
                ast.Var (Short (mlit "v21"))]), (ast.Pcon (some (Short (mlit "Const"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")],ast.Var (Short (mlit "v21"))),
            (ast.Pcon (some (Short (mlit "Comb"))) [ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7")],
             ast.Let (some (mlit "v6")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "vsubst_aux")), ast.Var (Short (mlit "v20"))], ast.Var (Short (mlit "v8"))])
               (ast.Let (some (mlit "v5")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "vsubst_aux")), ast.Var (Short (mlit "v20"))], ast.Var (Short (mlit "v7"))])
                  (ast.Con (some (Short (mlit "Comb"))) [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5"))]))),
            (ast.Pcon (some (Short (mlit "Abs"))) [ast.Pvar (mlit "v19"), ast.Pvar (mlit "v18")],
             ast.If (ast.App (Arith ast.Not BoolT) [ast.App ast.Opapp [ast.Var (Short (mlit "is_var")), ast.Var (Short (mlit "v19"))]]) (ast.Var (Short (mlit "v21")))
               (ast.Let (some (mlit "v14"))
                  (ast.App ast.Opapp
                     [ast.App ast.Opapp
                        [ast.Var (Short (mlit "filter")),
                         ast.Fun (mlit "v17")
                           (ast.Mat (ast.Var (Short (mlit "v17")))
                              [(ast.Pcon none [ast.Pvar (mlit "v16"), ast.Pvar (mlit "v15")],
                                ast.App (Arith ast.Not BoolT) [ast.App Equality [ast.Var (Short (mlit "v15")), ast.Var (Short (mlit "v19"))]])])],
                      ast.Var (Short (mlit "v20"))])
                  (ast.If (ast.App Equality [ast.Var (Short (mlit "v14")), ast.Con (some (Short (mlit "[]"))) []]) (ast.Var (Short (mlit "v21")))
                     (ast.Let (some (mlit "v13"))
                        (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "vsubst_aux")), ast.Var (Short (mlit "v14"))], ast.Var (Short (mlit "v18"))])
                        (ast.If
                           (ast.App ast.Opapp
                              [ast.App ast.Opapp
                                 [ast.Var (Short (mlit "exists")),
                                  ast.Fun (mlit "v11")
                                    (ast.Mat (ast.Var (Short (mlit "v11")))
                                       [(ast.Pcon none [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9")],
                                         ast.Log Andalso
                                           (ast.App ast.Opapp
                                              [ast.App ast.Opapp [ast.Var (Short (mlit "vfree_in")), ast.Var (Short (mlit "v19"))], ast.Var (Short (mlit "v10"))])
                                           (ast.App ast.Opapp
                                              [ast.App ast.Opapp [ast.Var (Short (mlit "vfree_in")), ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v18"))]))])],
                               ast.Var (Short (mlit "v14"))])
                           (ast.Let (some (mlit "v12"))
                              (ast.App ast.Opapp
                                 [ast.App ast.Opapp
                                    [ast.Var (Short (mlit "variant")),
                                     ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v13")), ast.Con (some (Short (mlit "[]"))) []]],
                                  ast.Var (Short (mlit "v19"))])
                              (ast.Con (some (Short (mlit "Abs")))
                                 [ast.Var (Short (mlit "v12")),
                                  ast.App ast.Opapp
                                    [ast.App ast.Opapp
                                       [ast.Var (Short (mlit "vsubst_aux")),
                                        ast.Con (some (Short (mlit "::")))
                                          [ast.Con none [ast.Var (Short (mlit "v12")), ast.Var (Short (mlit "v19"))], ast.Var (Short (mlit "v14"))]],
                                     ast.Var (Short (mlit "v18"))]]))
                           (ast.Con (some (Short (mlit "Abs"))) [ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v13"))]))))))]))] (mlit "vsubst_aux")

/- HOL4: ml_pmatch_demo_env_16 = write «vsubst_aux» vsubst_aux_v ml_pmatch_demo_env_15 -/
def ml_pmatch_demo_env_16 : sem_env v :=
  write (mlit "vsubst_aux") vsubst_aux_v ml_pmatch_demo_env_15

/- HOL4: foo1_v =
  Closure (merge_env ml_pmatch_demo_env_16 init_env) «v1»
    (Fun «v2» (App Opapp [App Opapp [Var (Short «vsubst_aux»); Var (Short «v1»)]; Var (Short «v2»)])) -/
def foo1_v : v :=
  Closure (merge_env ml_pmatch_demo_env_16 init_env) (mlit "v1")
    (ast.Fun (mlit "v2") (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "vsubst_aux")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))]))

/- HOL4: ml_pmatch_demo_env_17 = write «foo1» foo1_v ml_pmatch_demo_env_16 -/
def ml_pmatch_demo_env_17 : sem_env v :=
  write (mlit "foo1") foo1_v ml_pmatch_demo_env_16

/- HOL4: ∀ffi po.
    ml_pmatch_demo_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 4; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_pmatch_demo_st_0 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 4, next_exn_stamp := 4, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    ml_pmatch_demo_st_1 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 5; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_pmatch_demo_st_1 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 5, next_exn_stamp := 4, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    ml_pmatch_demo_st_2 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 6; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_pmatch_demo_st_2 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 6, next_exn_stamp := 4, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    ml_pmatch_demo_st_3 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 7; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_pmatch_demo_st_3 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 7, next_exn_stamp := 4, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    ml_pmatch_demo_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_pmatch_demo_st {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 3, next_exn_stamp := 4, ptr_eq_oracle := x.2}

variable {α β : Type}
/- HOL4: Definition foo_def:
  foo f x k = case f x of ([t]::[y]::ys) => t + y + (3:num) + k | _ => 5 -/
def foo (f : α → List (List Nat)) (x : α) (k : Nat) :=
  match f x with | [a]::[b]::_ => a+b+3+k | _ => 5
/- HOL4: ∀v106 v108 v107.
    foo_side v106 v108 v107 ⇔
    ((((([] = v106 v108 ∨ ∃vars. []::vars = v106 v108) ∨ ∃p_1 p_2. [p_1::p_2] = v106 v108) ∨
       ∃p_1 p_1' p_2. (p_1::p_1')::[]::p_2 = v106 v108) ∨ ∃p_1 p_1' p_2. [p_1]::[p_1']::p_2 = v106 v108) ∨
     ∃p_1 p_1' p_1'' p_1'³' p_2. (p_1::p_1'::p_1'')::[p_1'³']::p_2 = v106 v108) ∨
    ∃p_1 p_1' p_1'' p_1'³' p_1'⁴' p_2. (p_1::p_1')::(p_1''::p_1'³'::p_1'⁴')::p_2 = v106 v108 -/
def foo_side (_ : α → List (List Nat)) (_ : α) (_ : Nat) := True
/- HOL4: Datatype:
  tree = Empty
       | Red tree 'a tree
       | Black tree 'a tree -/
inductive tree (α : Type) where
  | Empty : tree α
  | Red : tree α → α → tree α → tree α
  | Black : tree α → α → tree α → tree α
export tree (Empty Red Black)

/- HOL4: (∀v f f0. tree_CASE Empty v f f0 = v) ∧ (∀a0 a1 a2 v f f0. tree_CASE (Red a0 a1 a2) v f f0 = f a0 a1 a2) ∧
  ∀a0 a1 a2 v f f0. tree_CASE (Black a0 a1 a2) v f f0 = f0 a0 a1 a2 -/
def tree_CASE {α : Type} {ρ : Type} (x : tree α)
    (f0 : ρ)
    (f1 : tree α → α → tree α → ρ)
    (f2 : tree α → α → tree α → ρ) : ρ :=
  match x with
  | .Empty => f0
  | .Red x0 x1 x2 => f1 x0 x1 x2
  | .Black x0 x1 x2 => f2 x0 x1 x2

/- HOL4: (∀f0. tree_size f0 Empty = 0) ∧
  (∀f0 a0 a1 a2. tree_size f0 (Red a0 a1 a2) = 1 + (tree_size f0 a0 + (f0 a1 + tree_size f0 a2))) ∧
  ∀f0 a0 a1 a2. tree_size f0 (Black a0 a1 a2) = 1 + (tree_size f0 a0 + (f0 a1 + tree_size f0 a2)) -/
def tree_size {α : Type} (f : α → Nat) : tree α → Nat
  | .Empty => 0
  | .Red x0 x1 x2 => 1 + tree_size f x0 + f x1 + tree_size f x2
  | .Black x0 x1 x2 => 1 + tree_size f x0 + f x1 + tree_size f x2



/- HOL4: Definition balance_black_def:
  balance_black a n b =
    pmatch (a,b) of
    | (Red (Red a x b) y c,d) => Red (Black a x b) y (Black c n d)
    | (Red a x (Red b y c),d) => Red (Black a x b) y (Black c n d)
    | (a,Red (Red b y c) z d) => Red (Black a n b) y (Black c z d)
    | (a,Red b y (Red c z d)) => Red (Black a n b) y (Black c z d)
    | other => Black a n b -/
def balance_black (l : tree α) (n : α) (r : tree α) :=
  match l,r with
  | .Red (.Red a x b) y c,d | .Red a x (.Red b y c),d => Red (Black a x b) y (Black c n d)
  | a,.Red (.Red b y c) z d | a,.Red b y (.Red c z d) => Red (Black a n b) y (Black c z d)
  | _,_ => Black l n r
/- HOL4: ∀f af.
    treeMAP f (tree_CONS af) =
    tree_CONS (SUM_MAP I (SUM_MAP (treeMAP f ## f ## treeMAP f) (treeMAP f ## f ## treeMAP f)) af) -/
def treeMAP (f : α → β) : tree α → tree β
  | .Empty => .Empty
  | .Red l x r => .Red (treeMAP f l) (f x) (treeMAP f r)
  | .Black l x r => .Black (treeMAP f l) (f x) (treeMAP f r)
/- HOL4: ∀af.
    treeSET (tree_CONS af) =
    S ($UNION ∘ BIMG (K ∅) ∘ setL)
      (BIMG
         (S
            ($UNION ∘
             BIMG
               (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG (K ∅) ∘ setSND)) ∘ setSND)) ∘
             setL)
            (BIMG
               (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG (K ∅) ∘ setSND)) ∘ setSND)) ∘
             setR)) ∘ setR) af ∪
    BIGUNION
      (IMAGE treeSET
         (S ($UNION ∘ BIMG (K ∅) ∘ setL)
            (BIMG
               (S
                  ($UNION ∘
                   BIMG
                     (S ($UNION ∘ BIMG $= ∘ setFST)
                        (BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG $= ∘ setSND)) ∘ setSND)) ∘ setL)
                  (BIMG
                     (S ($UNION ∘ BIMG $= ∘ setFST)
                        (BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG $= ∘ setSND)) ∘ setSND)) ∘ setR)) ∘ setR) af)) -/
def treeSET : tree α → set α
  | .Empty => EMPTY
  | .Red l x r | .Black l x r => INSERT x (UNION (treeSET l) (treeSET r))
/- HOL4: treeREL = (λR x y. ∃z. (∀p. p ∈ treeSET z ⇒ R (FST p) (SND p)) ∧ treeMAP FST z = x ∧ treeMAP SND z = y) -/
def treeREL (R : α → β → Prop) (x : tree α) (y : tree β) :=
  ∃ z : tree (α × β), (∀ p ∈ treeSET z, R p.1 p.2) ∧ treeMAP Prod.fst z = x ∧ treeMAP Prod.snd z = y
/- HOL4: (∀a v. ML_PMATCH_DEMO_TREE_TYPE a Empty v ⇔ v = Conv (SOME (TypeStamp «Empty» 3 0)) []) ∧
  (∀a x_3_x2_1_ x_2_x2_2_ x_1_x2_3_ v.
     ML_PMATCH_DEMO_TREE_TYPE a (Red x_3_x2_1_ x_2_x2_2_ x_1_x2_3_) v ⇔
     ∃v2_1 v2_2 v2_3.
       v = Conv (SOME (TypeStamp «Red» 3 1)) [v2_1; v2_2; v2_3] ∧ ML_PMATCH_DEMO_TREE_TYPE a x_3_x2_1_ v2_1 ∧
       a x_2_x2_2_ v2_2 ∧ ML_PMATCH_DEMO_TREE_TYPE a x_1_x2_3_ v2_3) ∧
  ∀a x_6_x3_1_ x_5_x3_2_ x_4_x3_3_ v.
    ML_PMATCH_DEMO_TREE_TYPE a (Black x_6_x3_1_ x_5_x3_2_ x_4_x3_3_) v ⇔
    ∃v1_1 v1_2 v1_3.
      v = Conv (SOME (TypeStamp «Black» 3 2)) [v1_1; v1_2; v1_3] ∧ ML_PMATCH_DEMO_TREE_TYPE a x_6_x3_1_ v1_1 ∧
      a x_5_x3_2_ v1_2 ∧ ML_PMATCH_DEMO_TREE_TYPE a x_4_x3_3_ v1_3 -/
def ML_PMATCH_DEMO_TREE_TYPE {α : Type} (a : α → v → Prop) : tree α → v → Prop
  | .Empty, u => u = Conv (some (TypeStamp (mlit "Empty") 3 0)) []
  | .Red x0 x1 x2, u => ∃ y0 y1 y2, u = Conv (some (TypeStamp (mlit "Red") 3 1)) [y0, y1, y2] ∧ ML_PMATCH_DEMO_TREE_TYPE a x0 y0 ∧ a x1 y1 ∧ ML_PMATCH_DEMO_TREE_TYPE a x2 y2
  | .Black x0 x1 x2, u => ∃ y0 y1 y2, u = Conv (some (TypeStamp (mlit "Black") 3 2)) [y0, y1, y2] ∧ ML_PMATCH_DEMO_TREE_TYPE a x0 y0 ∧ a x1 y1 ∧ ML_PMATCH_DEMO_TREE_TYPE a x2 y2

/- HOL4: (∀t_'a_v. ML_PMATCH_DEMO_TREE_v t_'a_v Empty = Conv (SOME (TypeStamp «Empty» 3 0)) []) ∧
  (∀t_'a_v t a t0.
     ML_PMATCH_DEMO_TREE_v t_'a_v (Red t a t0) =
     Conv (SOME (TypeStamp «Red» 3 1)) [ML_PMATCH_DEMO_TREE_v t_'a_v t; t_'a_v a; ML_PMATCH_DEMO_TREE_v t_'a_v t0]) ∧
  ∀t_'a_v t a t0.
    ML_PMATCH_DEMO_TREE_v t_'a_v (Black t a t0) =
    Conv (SOME (TypeStamp «Black» 3 2)) [ML_PMATCH_DEMO_TREE_v t_'a_v t; t_'a_v a; ML_PMATCH_DEMO_TREE_v t_'a_v t0] -/
def ML_PMATCH_DEMO_TREE_v {α : Type} (a : α → v) : tree α → v
  | .Empty => Conv (some (TypeStamp (mlit "Empty") 3 0)) []
  | .Red x0 x1 x2 => Conv (some (TypeStamp (mlit "Red") 3 1)) [ML_PMATCH_DEMO_TREE_v a x0, a x1, ML_PMATCH_DEMO_TREE_v a x2]
  | .Black x0 x1 x2 => Conv (some (TypeStamp (mlit "Black") 3 2)) [ML_PMATCH_DEMO_TREE_v a x0, a x1, ML_PMATCH_DEMO_TREE_v a x2]
/- HOL4: Datatype:
  exp = Var num
      | If exp exp exp
      | Let (exp list) exp
      | Raise exp
      | Handle exp exp
      | Tick exp
      | Call num (num option) (exp list)
      | Op num (exp list) -/
inductive exp where
  | Var : Nat → exp
  | If : exp → exp → exp → exp
  | Let : List exp → exp → exp
  | Raise : exp → exp
  | Handle : exp → exp → exp
  | Tick : exp → exp
  | Call : Nat → Option Nat → List exp → exp
  | Op : Nat → List exp → exp


/- HOL4: (∀a0 f f0 f1 f2 f3 f4 f5 f6. exp_CASE (Var a0) f f0 f1 f2 f3 f4 f5 f6 = f a0) ∧
  (∀a0 a1 a2 f f0 f1 f2 f3 f4 f5 f6. exp_CASE (If a0 a1 a2) f f0 f1 f2 f3 f4 f5 f6 = f0 a0 a1 a2) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6. exp_CASE (Let a0 a1) f f0 f1 f2 f3 f4 f5 f6 = f1 a0 a1) ∧
  (∀a0 f f0 f1 f2 f3 f4 f5 f6. exp_CASE (Raise a0) f f0 f1 f2 f3 f4 f5 f6 = f2 a0) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6. exp_CASE (Handle a0 a1) f f0 f1 f2 f3 f4 f5 f6 = f3 a0 a1) ∧
  (∀a0 f f0 f1 f2 f3 f4 f5 f6. exp_CASE (Tick a0) f f0 f1 f2 f3 f4 f5 f6 = f4 a0) ∧
  (∀a0 a1 a2 f f0 f1 f2 f3 f4 f5 f6. exp_CASE (Call a0 a1 a2) f f0 f1 f2 f3 f4 f5 f6 = f5 a0 a1 a2) ∧
  ∀a0 a1 f f0 f1 f2 f3 f4 f5 f6. exp_CASE (Op a0 a1) f f0 f1 f2 f3 f4 f5 f6 = f6 a0 a1 -/
def exp_CASE {ρ : Type} (x : exp)
    (f0 : Nat → ρ)
    (f1 : exp → exp → exp → ρ)
    (f2 : List exp → exp → ρ)
    (f3 : exp → ρ)
    (f4 : exp → exp → ρ)
    (f5 : exp → ρ)
    (f6 : Nat → Option Nat → List exp → ρ)
    (f7 : Nat → List exp → ρ) : ρ :=
  match x with
  | .Var x0 => f0 x0
  | .If x0 x1 x2 => f1 x0 x1 x2
  | .Let x0 x1 => f2 x0 x1
  | .Raise x0 => f3 x0
  | .Handle x0 x1 => f4 x0 x1
  | .Tick x0 => f5 x0
  | .Call x0 x1 x2 => f6 x0 x1 x2
  | .Op x0 x1 => f7 x0 x1

/- HOL4: (∀a0. exp_size (Var a0) = 1 + a0) ∧
  (∀a0 a1 a2. exp_size (If a0 a1 a2) = 1 + (exp_size a0 + (exp_size a1 + exp_size a2))) ∧
  (∀a0 a1. exp_size (Let a0 a1) = 1 + (list_size exp_size a0 + exp_size a1)) ∧
  (∀a0. exp_size (Raise a0) = 1 + exp_size a0) ∧ (∀a0 a1. exp_size (Handle a0 a1) = 1 + (exp_size a0 + exp_size a1)) ∧
  (∀a0. exp_size (Tick a0) = 1 + exp_size a0) ∧
  (∀a0 a1 a2. exp_size (Call a0 a1 a2) = 1 + (a0 + (option_size (λx. x) a1 + list_size exp_size a2))) ∧
  ∀a0 a1. exp_size (Op a0 a1) = 1 + (a0 + list_size exp_size a1) -/
def exp_size : exp → Nat
  | .Var x0 => 1+x0
  | .If x0 x1 x2 => 1 + exp_size x0 + exp_size x1 + exp_size x2
  | .Let x0 x1 => 1 + (x0.map fun t => 1 + exp_size t).sum + exp_size x1
  | .Raise x0 => 1 + exp_size x0
  | .Handle x0 x1 => 1 + exp_size x0 + exp_size x1
  | .Tick x0 => 1 + exp_size x0
  | .Call x0 x1 x2 => 1+x0 + option_size (fun x => x) x1 + (x2.map fun t => 1 + exp_size t).sum
  | .Op x0 x1 => 1+x0 + (x1.map fun t => 1 + exp_size t).sum



/- HOL4: dest_Seq (Let [e1; e2] (Var 1)) = SOME (e1,e2) ∧ dest_Seq (Var v) = NONE ∧ dest_Seq (If v1 v2 v3) = NONE ∧
  dest_Seq (Let [] v5) = NONE ∧ dest_Seq (Let [v30] v5) = NONE ∧
  dest_Seq (Let [v30; v34] (Var v72)) = (if v72 = 1 then SOME (v30,v34) else NONE) ∧
  dest_Seq (Let [v30; v34] (If v43 v44 v45)) = NONE ∧ dest_Seq (Let [v30; v34] (Let v46 v47)) = NONE ∧
  dest_Seq (Let [v30; v34] (Raise v48)) = NONE ∧ dest_Seq (Let [v30; v34] (Handle v49 v50)) = NONE ∧
  dest_Seq (Let [v30; v34] (Tick v51)) = NONE ∧ dest_Seq (Let [v30; v34] (Call v52 v53 v54)) = NONE ∧
  dest_Seq (Let [v30; v34] (Op v55 v56)) = NONE ∧ dest_Seq (Let (v30::v34::v38::v39) v5) = NONE ∧
  dest_Seq (Raise v6) = NONE ∧ dest_Seq (Handle v7 v8) = NONE ∧ dest_Seq (Tick v9) = NONE ∧
  dest_Seq (Call v10 v11 v12) = NONE ∧ dest_Seq (Op v13 v14) = NONE -/
def dest_Seq : exp → Option (exp × exp)
  | .Let [a,b] (.Var 1) => some (a,b)
  | _ => none
mutual
/- HOL4: (∀x_1_x1_1_ v.
     ML_PMATCH_DEMO_EXP_TYPE (Var x_1_x1_1_) v ⇔
     ∃v8_1. v = Conv (SOME (TypeStamp «Var» 4 0)) [v8_1] ∧ NUM x_1_x1_1_ v8_1) ∧
  (∀x_4_x2_1_ x_3_x2_2_ x_2_x2_3_ v.
     ML_PMATCH_DEMO_EXP_TYPE (If x_4_x2_1_ x_3_x2_2_ x_2_x2_3_) v ⇔
     ∃v7_1 v7_2 v7_3.
       v = Conv (SOME (TypeStamp «If» 4 1)) [v7_1; v7_2; v7_3] ∧ ML_PMATCH_DEMO_EXP_TYPE x_4_x2_1_ v7_1 ∧
       ML_PMATCH_DEMO_EXP_TYPE x_3_x2_2_ v7_2 ∧ ML_PMATCH_DEMO_EXP_TYPE x_2_x2_3_ v7_3) ∧
  (∀x_6_x3_1_ x_5_x3_2_ v.
     ML_PMATCH_DEMO_EXP_TYPE (Let x_6_x3_1_ x_5_x3_2_) v ⇔
     ∃v6_1 v6_2.
       v = Conv (SOME (TypeStamp «Let» 4 2)) [v6_1; v6_2] ∧ LIST_TYPE ML_PMATCH_DEMO_EXP_TYPE x_6_x3_1_ v6_1 ∧
       ML_PMATCH_DEMO_EXP_TYPE x_5_x3_2_ v6_2) ∧
  (∀x_7_x4_1_ v.
     ML_PMATCH_DEMO_EXP_TYPE (Raise x_7_x4_1_) v ⇔
     ∃v5_1. v = Conv (SOME (TypeStamp «Raise» 4 3)) [v5_1] ∧ ML_PMATCH_DEMO_EXP_TYPE x_7_x4_1_ v5_1) ∧
  (∀x_9_x5_1_ x_8_x5_2_ v.
     ML_PMATCH_DEMO_EXP_TYPE (Handle x_9_x5_1_ x_8_x5_2_) v ⇔
     ∃v4_1 v4_2.
       v = Conv (SOME (TypeStamp «Handle» 4 4)) [v4_1; v4_2] ∧ ML_PMATCH_DEMO_EXP_TYPE x_9_x5_1_ v4_1 ∧
       ML_PMATCH_DEMO_EXP_TYPE x_8_x5_2_ v4_2) ∧
  (∀x_10_x6_1_ v.
     ML_PMATCH_DEMO_EXP_TYPE (Tick x_10_x6_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Tick» 4 5)) [v3_1] ∧ ML_PMATCH_DEMO_EXP_TYPE x_10_x6_1_ v3_1) ∧
  (∀x_13_x7_1_ x_12_x7_2_ x_11_x7_3_ v.
     ML_PMATCH_DEMO_EXP_TYPE (Call x_13_x7_1_ x_12_x7_2_ x_11_x7_3_) v ⇔
     ∃v2_1 v2_2 v2_3.
       v = Conv (SOME (TypeStamp «Call» 4 6)) [v2_1; v2_2; v2_3] ∧ NUM x_13_x7_1_ v2_1 ∧
       OPTION_TYPE NUM x_12_x7_2_ v2_2 ∧ LIST_TYPE ML_PMATCH_DEMO_EXP_TYPE x_11_x7_3_ v2_3) ∧
  ∀x_15_x8_1_ x_14_x8_2_ v.
    ML_PMATCH_DEMO_EXP_TYPE (Op x_15_x8_1_ x_14_x8_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Op» 4 7)) [v1_1; v1_2] ∧ NUM x_15_x8_1_ v1_1 ∧
      LIST_TYPE ML_PMATCH_DEMO_EXP_TYPE x_14_x8_2_ v1_2 -/
def ML_PMATCH_DEMO_EXP_TYPE : exp → v → Prop
  | .Var x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Var") 4 0)) [y0] ∧ NUM x0 y0
  | .If x0 x1 x2, u => ∃ y0 y1 y2, u = Conv (some (TypeStamp (mlit "If") 4 1)) [y0, y1, y2] ∧ ML_PMATCH_DEMO_EXP_TYPE x0 y0 ∧ ML_PMATCH_DEMO_EXP_TYPE x1 y1 ∧ ML_PMATCH_DEMO_EXP_TYPE x2 y2
  | .Let x0 x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "Let") 4 2)) [y0, y1] ∧ Aux.ML_PMATCH_DEMO_EXP_TYPEList x0 y0 ∧ ML_PMATCH_DEMO_EXP_TYPE x1 y1
  | .Raise x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Raise") 4 3)) [y0] ∧ ML_PMATCH_DEMO_EXP_TYPE x0 y0
  | .Handle x0 x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "Handle") 4 4)) [y0, y1] ∧ ML_PMATCH_DEMO_EXP_TYPE x0 y0 ∧ ML_PMATCH_DEMO_EXP_TYPE x1 y1
  | .Tick x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Tick") 4 5)) [y0] ∧ ML_PMATCH_DEMO_EXP_TYPE x0 y0
  | .Call x0 x1 x2, u => ∃ y0 y1 y2, u = Conv (some (TypeStamp (mlit "Call") 4 6)) [y0, y1, y2] ∧ NUM x0 y0 ∧ OPTION_TYPE NUM x1 y1 ∧ Aux.ML_PMATCH_DEMO_EXP_TYPEList x2 y2
  | .Op x0 x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "Op") 4 7)) [y0, y1] ∧ NUM x0 y0 ∧ Aux.ML_PMATCH_DEMO_EXP_TYPEList x1 y1
/- HOL4: (∀x_1_x1_1_ v.
     ML_PMATCH_DEMO_EXP_TYPE (Var x_1_x1_1_) v ⇔
     ∃v8_1. v = Conv (SOME (TypeStamp «Var» 4 0)) [v8_1] ∧ NUM x_1_x1_1_ v8_1) ∧
  (∀x_4_x2_1_ x_3_x2_2_ x_2_x2_3_ v.
     ML_PMATCH_DEMO_EXP_TYPE (If x_4_x2_1_ x_3_x2_2_ x_2_x2_3_) v ⇔
     ∃v7_1 v7_2 v7_3.
       v = Conv (SOME (TypeStamp «If» 4 1)) [v7_1; v7_2; v7_3] ∧ ML_PMATCH_DEMO_EXP_TYPE x_4_x2_1_ v7_1 ∧
       ML_PMATCH_DEMO_EXP_TYPE x_3_x2_2_ v7_2 ∧ ML_PMATCH_DEMO_EXP_TYPE x_2_x2_3_ v7_3) ∧
  (∀x_6_x3_1_ x_5_x3_2_ v.
     ML_PMATCH_DEMO_EXP_TYPE (Let x_6_x3_1_ x_5_x3_2_) v ⇔
     ∃v6_1 v6_2.
       v = Conv (SOME (TypeStamp «Let» 4 2)) [v6_1; v6_2] ∧ LIST_TYPE ML_PMATCH_DEMO_EXP_TYPE x_6_x3_1_ v6_1 ∧
       ML_PMATCH_DEMO_EXP_TYPE x_5_x3_2_ v6_2) ∧
  (∀x_7_x4_1_ v.
     ML_PMATCH_DEMO_EXP_TYPE (Raise x_7_x4_1_) v ⇔
     ∃v5_1. v = Conv (SOME (TypeStamp «Raise» 4 3)) [v5_1] ∧ ML_PMATCH_DEMO_EXP_TYPE x_7_x4_1_ v5_1) ∧
  (∀x_9_x5_1_ x_8_x5_2_ v.
     ML_PMATCH_DEMO_EXP_TYPE (Handle x_9_x5_1_ x_8_x5_2_) v ⇔
     ∃v4_1 v4_2.
       v = Conv (SOME (TypeStamp «Handle» 4 4)) [v4_1; v4_2] ∧ ML_PMATCH_DEMO_EXP_TYPE x_9_x5_1_ v4_1 ∧
       ML_PMATCH_DEMO_EXP_TYPE x_8_x5_2_ v4_2) ∧
  (∀x_10_x6_1_ v.
     ML_PMATCH_DEMO_EXP_TYPE (Tick x_10_x6_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Tick» 4 5)) [v3_1] ∧ ML_PMATCH_DEMO_EXP_TYPE x_10_x6_1_ v3_1) ∧
  (∀x_13_x7_1_ x_12_x7_2_ x_11_x7_3_ v.
     ML_PMATCH_DEMO_EXP_TYPE (Call x_13_x7_1_ x_12_x7_2_ x_11_x7_3_) v ⇔
     ∃v2_1 v2_2 v2_3.
       v = Conv (SOME (TypeStamp «Call» 4 6)) [v2_1; v2_2; v2_3] ∧ NUM x_13_x7_1_ v2_1 ∧
       OPTION_TYPE NUM x_12_x7_2_ v2_2 ∧ LIST_TYPE ML_PMATCH_DEMO_EXP_TYPE x_11_x7_3_ v2_3) ∧
  ∀x_15_x8_1_ x_14_x8_2_ v.
    ML_PMATCH_DEMO_EXP_TYPE (Op x_15_x8_1_ x_14_x8_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Op» 4 7)) [v1_1; v1_2] ∧ NUM x_15_x8_1_ v1_1 ∧
      LIST_TYPE ML_PMATCH_DEMO_EXP_TYPE x_14_x8_2_ v1_2 -/
def Aux.ML_PMATCH_DEMO_EXP_TYPEList : List (exp) → v → Prop
  | [], u => u = Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x0::x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "::") 1 1)) [y0, y1] ∧ ML_PMATCH_DEMO_EXP_TYPE x0 y0 ∧ Aux.ML_PMATCH_DEMO_EXP_TYPEList x1 y1
end

mutual
/- HOL4: (∀n. ML_PMATCH_DEMO_EXP_v (Var n) = Conv (SOME (TypeStamp «Var» 4 0)) [NUM_v n]) ∧
  (∀e1 e0 e.
     ML_PMATCH_DEMO_EXP_v (If e e0 e1) =
     Conv (SOME (TypeStamp «If» 4 1)) [ML_PMATCH_DEMO_EXP_v e; ML_PMATCH_DEMO_EXP_v e0; ML_PMATCH_DEMO_EXP_v e1]) ∧
  (∀l e.
     ML_PMATCH_DEMO_EXP_v (Let l e) =
     Conv (SOME (TypeStamp «Let» 4 2)) [ML_PMATCH_DEMO_EXP_v_aux_1 l; ML_PMATCH_DEMO_EXP_v e]) ∧
  (∀e. ML_PMATCH_DEMO_EXP_v (Raise e) = Conv (SOME (TypeStamp «Raise» 4 3)) [ML_PMATCH_DEMO_EXP_v e]) ∧
  (∀e0 e.
     ML_PMATCH_DEMO_EXP_v (Handle e e0) =
     Conv (SOME (TypeStamp «Handle» 4 4)) [ML_PMATCH_DEMO_EXP_v e; ML_PMATCH_DEMO_EXP_v e0]) ∧
  (∀e. ML_PMATCH_DEMO_EXP_v (Tick e) = Conv (SOME (TypeStamp «Tick» 4 5)) [ML_PMATCH_DEMO_EXP_v e]) ∧
  (∀ $o n l.
     ML_PMATCH_DEMO_EXP_v (Call n $o l) =
     Conv (SOME (TypeStamp «Call» 4 6)) [NUM_v n; OPTION_v NUM_v $o; ML_PMATCH_DEMO_EXP_v_aux_1 l]) ∧
  (∀n l. ML_PMATCH_DEMO_EXP_v (Op n l) = Conv (SOME (TypeStamp «Op» 4 7)) [NUM_v n; ML_PMATCH_DEMO_EXP_v_aux_1 l]) ∧
  ML_PMATCH_DEMO_EXP_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h.
    ML_PMATCH_DEMO_EXP_v_aux_1 (h::t) =
    Conv (SOME (TypeStamp «::» 1 1)) [ML_PMATCH_DEMO_EXP_v h; ML_PMATCH_DEMO_EXP_v_aux_1 t] -/
def ML_PMATCH_DEMO_EXP_v : exp → v
  | .Var x0 => Conv (some (TypeStamp (mlit "Var") 4 0)) [NUM_v x0]
  | .If x0 x1 x2 => Conv (some (TypeStamp (mlit "If") 4 1)) [ML_PMATCH_DEMO_EXP_v x0, ML_PMATCH_DEMO_EXP_v x1, ML_PMATCH_DEMO_EXP_v x2]
  | .Let x0 x1 => Conv (some (TypeStamp (mlit "Let") 4 2)) [ML_PMATCH_DEMO_EXP_v_aux_1 x0, ML_PMATCH_DEMO_EXP_v x1]
  | .Raise x0 => Conv (some (TypeStamp (mlit "Raise") 4 3)) [ML_PMATCH_DEMO_EXP_v x0]
  | .Handle x0 x1 => Conv (some (TypeStamp (mlit "Handle") 4 4)) [ML_PMATCH_DEMO_EXP_v x0, ML_PMATCH_DEMO_EXP_v x1]
  | .Tick x0 => Conv (some (TypeStamp (mlit "Tick") 4 5)) [ML_PMATCH_DEMO_EXP_v x0]
  | .Call x0 x1 x2 => Conv (some (TypeStamp (mlit "Call") 4 6)) [NUM_v x0, OPTION_v NUM_v x1, ML_PMATCH_DEMO_EXP_v_aux_1 x2]
  | .Op x0 x1 => Conv (some (TypeStamp (mlit "Op") 4 7)) [NUM_v x0, ML_PMATCH_DEMO_EXP_v_aux_1 x1]
/- HOL4: (∀n. ML_PMATCH_DEMO_EXP_v (Var n) = Conv (SOME (TypeStamp «Var» 4 0)) [NUM_v n]) ∧
  (∀e1 e0 e.
     ML_PMATCH_DEMO_EXP_v (If e e0 e1) =
     Conv (SOME (TypeStamp «If» 4 1)) [ML_PMATCH_DEMO_EXP_v e; ML_PMATCH_DEMO_EXP_v e0; ML_PMATCH_DEMO_EXP_v e1]) ∧
  (∀l e.
     ML_PMATCH_DEMO_EXP_v (Let l e) =
     Conv (SOME (TypeStamp «Let» 4 2)) [ML_PMATCH_DEMO_EXP_v_aux_1 l; ML_PMATCH_DEMO_EXP_v e]) ∧
  (∀e. ML_PMATCH_DEMO_EXP_v (Raise e) = Conv (SOME (TypeStamp «Raise» 4 3)) [ML_PMATCH_DEMO_EXP_v e]) ∧
  (∀e0 e.
     ML_PMATCH_DEMO_EXP_v (Handle e e0) =
     Conv (SOME (TypeStamp «Handle» 4 4)) [ML_PMATCH_DEMO_EXP_v e; ML_PMATCH_DEMO_EXP_v e0]) ∧
  (∀e. ML_PMATCH_DEMO_EXP_v (Tick e) = Conv (SOME (TypeStamp «Tick» 4 5)) [ML_PMATCH_DEMO_EXP_v e]) ∧
  (∀ $o n l.
     ML_PMATCH_DEMO_EXP_v (Call n $o l) =
     Conv (SOME (TypeStamp «Call» 4 6)) [NUM_v n; OPTION_v NUM_v $o; ML_PMATCH_DEMO_EXP_v_aux_1 l]) ∧
  (∀n l. ML_PMATCH_DEMO_EXP_v (Op n l) = Conv (SOME (TypeStamp «Op» 4 7)) [NUM_v n; ML_PMATCH_DEMO_EXP_v_aux_1 l]) ∧
  ML_PMATCH_DEMO_EXP_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h.
    ML_PMATCH_DEMO_EXP_v_aux_1 (h::t) =
    Conv (SOME (TypeStamp «::» 1 1)) [ML_PMATCH_DEMO_EXP_v h; ML_PMATCH_DEMO_EXP_v_aux_1 t] -/
def ML_PMATCH_DEMO_EXP_v_aux_1 : List (exp) → v
  | [] => Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x0::x1 => Conv (some (TypeStamp (mlit "::") 1 1)) [ML_PMATCH_DEMO_EXP_v x0, ML_PMATCH_DEMO_EXP_v_aux_1 x1]
end
/- HOL4: Datatype:
  type
  = Tyvar mlstring
  | Tyapp mlstring (type list) -/
inductive type where
  | Tyvar : mlstring → type
  | Tyapp : mlstring → List type → type
export type (Tyvar Tyapp)

/- HOL4: (∀a0 f f0. type_CASE (Tyvar a0) f f0 = f a0) ∧ ∀a0 a1 f f0. type_CASE (Tyapp a0 a1) f f0 = f0 a0 a1 -/
def type_CASE {ρ : Type} (x : type)
    (f0 : mlstring → ρ)
    (f1 : mlstring → List type → ρ) : ρ :=
  match x with
  | .Tyvar x0 => f0 x0
  | .Tyapp x0 x1 => f1 x0 x1

/- HOL4: (∀a0. type_size (Tyvar a0) = 1 + mlstring_size a0) ∧
  ∀a0 a1. type_size (Tyapp a0 a1) = 1 + (mlstring_size a0 + list_size type_size a1) -/
def type_size : type → Nat
  | .Tyvar x0 => 1 + mlstring_size x0
  | .Tyapp x0 x1 => 1 + mlstring_size x0 + (x1.map fun t => 1 + type_size t).sum


/- HOL4: Datatype:
  term
  = Vart mlstring type
  | Const mlstring type
  | Comb term term
  | Abs term term -/
inductive term where
  | Vart : mlstring → type → term
  | Const : mlstring → type → term
  | Comb : term → term → term
  | Abs : term → term → term
export term (Vart Const Comb Abs)

/- HOL4: (∀a0 a1 f f0 f1 f2. term_CASE (Vart a0 a1) f f0 f1 f2 = f a0 a1) ∧
  (∀a0 a1 f f0 f1 f2. term_CASE (Const a0 a1) f f0 f1 f2 = f0 a0 a1) ∧
  (∀a0 a1 f f0 f1 f2. term_CASE (Comb a0 a1) f f0 f1 f2 = f1 a0 a1) ∧
  ∀a0 a1 f f0 f1 f2. term_CASE (Abs a0 a1) f f0 f1 f2 = f2 a0 a1 -/
def term_CASE {ρ : Type} (x : term)
    (f0 : mlstring → type → ρ)
    (f1 : mlstring → type → ρ)
    (f2 : term → term → ρ)
    (f3 : term → term → ρ) : ρ :=
  match x with
  | .Vart x0 x1 => f0 x0 x1
  | .Const x0 x1 => f1 x0 x1
  | .Comb x0 x1 => f2 x0 x1
  | .Abs x0 x1 => f3 x0 x1

/- HOL4: (∀a0 a1. term_size (Vart a0 a1) = 1 + (mlstring_size a0 + type_size a1)) ∧
  (∀a0 a1. term_size (Const a0 a1) = 1 + (mlstring_size a0 + type_size a1)) ∧
  (∀a0 a1. term_size (Comb a0 a1) = 1 + (term_size a0 + term_size a1)) ∧
  ∀a0 a1. term_size (Abs a0 a1) = 1 + (term_size a0 + term_size a1) -/
def term_size : term → Nat
  | .Vart x0 x1 => 1 + mlstring_size x0 + type_size x1
  | .Const x0 x1 => 1 + mlstring_size x0 + type_size x1
  | .Comb x0 x1 => 1 + term_size x0 + term_size x1
  | .Abs x0 x1 => 1 + term_size x0 + term_size x1


mutual
/- HOL4: (∀x_1_x1_1_ v.
     ML_PMATCH_DEMO_TYPE_TYPE (Tyvar x_1_x1_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Tyvar» 5 0)) [v2_1] ∧ STRING_TYPE x_1_x1_1_ v2_1) ∧
  ∀x_3_x2_1_ x_2_x2_2_ v.
    ML_PMATCH_DEMO_TYPE_TYPE (Tyapp x_3_x2_1_ x_2_x2_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Tyapp» 5 1)) [v1_1; v1_2] ∧ STRING_TYPE x_3_x2_1_ v1_1 ∧
      LIST_TYPE ML_PMATCH_DEMO_TYPE_TYPE x_2_x2_2_ v1_2 -/
def ML_PMATCH_DEMO_TYPE_TYPE : type → v → Prop
  | .Tyvar x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Tyvar") 5 0)) [y0] ∧ STRING_TYPE x0 y0
  | .Tyapp x0 x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "Tyapp") 5 1)) [y0, y1] ∧ STRING_TYPE x0 y0 ∧ Aux.ML_PMATCH_DEMO_TYPE_TYPEList x1 y1
/- HOL4: (∀x_1_x1_1_ v.
     ML_PMATCH_DEMO_TYPE_TYPE (Tyvar x_1_x1_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Tyvar» 5 0)) [v2_1] ∧ STRING_TYPE x_1_x1_1_ v2_1) ∧
  ∀x_3_x2_1_ x_2_x2_2_ v.
    ML_PMATCH_DEMO_TYPE_TYPE (Tyapp x_3_x2_1_ x_2_x2_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Tyapp» 5 1)) [v1_1; v1_2] ∧ STRING_TYPE x_3_x2_1_ v1_1 ∧
      LIST_TYPE ML_PMATCH_DEMO_TYPE_TYPE x_2_x2_2_ v1_2 -/
def Aux.ML_PMATCH_DEMO_TYPE_TYPEList : List (type) → v → Prop
  | [], u => u = Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x0::x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "::") 1 1)) [y0, y1] ∧ ML_PMATCH_DEMO_TYPE_TYPE x0 y0 ∧ Aux.ML_PMATCH_DEMO_TYPE_TYPEList x1 y1
end

mutual
/- HOL4: (∀m. ML_PMATCH_DEMO_v_v (Tyvar m) = Conv (SOME (TypeStamp «Tyvar» 5 0)) [STRING_v m]) ∧
  (∀m l. ML_PMATCH_DEMO_v_v (Tyapp m l) = Conv (SOME (TypeStamp «Tyapp» 5 1)) [STRING_v m; ML_PMATCH_DEMO_v_v_aux_1 l]) ∧
  ML_PMATCH_DEMO_v_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h.
    ML_PMATCH_DEMO_v_v_aux_1 (h::t) =
    Conv (SOME (TypeStamp «::» 1 1)) [ML_PMATCH_DEMO_v_v h; ML_PMATCH_DEMO_v_v_aux_1 t] -/
def ML_PMATCH_DEMO_v_v : type → v
  | .Tyvar x0 => Conv (some (TypeStamp (mlit "Tyvar") 5 0)) [STRING_v x0]
  | .Tyapp x0 x1 => Conv (some (TypeStamp (mlit "Tyapp") 5 1)) [STRING_v x0, ML_PMATCH_DEMO_v_v_aux_1 x1]
/- HOL4: (∀m. ML_PMATCH_DEMO_v_v (Tyvar m) = Conv (SOME (TypeStamp «Tyvar» 5 0)) [STRING_v m]) ∧
  (∀m l. ML_PMATCH_DEMO_v_v (Tyapp m l) = Conv (SOME (TypeStamp «Tyapp» 5 1)) [STRING_v m; ML_PMATCH_DEMO_v_v_aux_1 l]) ∧
  ML_PMATCH_DEMO_v_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h.
    ML_PMATCH_DEMO_v_v_aux_1 (h::t) =
    Conv (SOME (TypeStamp «::» 1 1)) [ML_PMATCH_DEMO_v_v h; ML_PMATCH_DEMO_v_v_aux_1 t] -/
def ML_PMATCH_DEMO_v_v_aux_1 : List (type) → v
  | [] => Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x0::x1 => Conv (some (TypeStamp (mlit "::") 1 1)) [ML_PMATCH_DEMO_v_v x0, ML_PMATCH_DEMO_v_v_aux_1 x1]
end
/- HOL4: (∀x_2_x1_1_ x_1_x1_2_ v.
     ML_PMATCH_DEMO_TERM_TYPE (Vart x_2_x1_1_ x_1_x1_2_) v ⇔
     ∃v4_1 v4_2.
       v = Conv (SOME (TypeStamp «Vart» 6 0)) [v4_1; v4_2] ∧ STRING_TYPE x_2_x1_1_ v4_1 ∧
       ML_PMATCH_DEMO_TYPE_TYPE x_1_x1_2_ v4_2) ∧
  (∀x_4_x2_1_ x_3_x2_2_ v.
     ML_PMATCH_DEMO_TERM_TYPE (Const x_4_x2_1_ x_3_x2_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Const» 6 1)) [v3_1; v3_2] ∧ STRING_TYPE x_4_x2_1_ v3_1 ∧
       ML_PMATCH_DEMO_TYPE_TYPE x_3_x2_2_ v3_2) ∧
  (∀x_6_x3_1_ x_5_x3_2_ v.
     ML_PMATCH_DEMO_TERM_TYPE (Comb x_6_x3_1_ x_5_x3_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Comb» 6 2)) [v2_1; v2_2] ∧ ML_PMATCH_DEMO_TERM_TYPE x_6_x3_1_ v2_1 ∧
       ML_PMATCH_DEMO_TERM_TYPE x_5_x3_2_ v2_2) ∧
  ∀x_8_x4_1_ x_7_x4_2_ v.
    ML_PMATCH_DEMO_TERM_TYPE (Abs x_8_x4_1_ x_7_x4_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Abs» 6 3)) [v1_1; v1_2] ∧ ML_PMATCH_DEMO_TERM_TYPE x_8_x4_1_ v1_1 ∧
      ML_PMATCH_DEMO_TERM_TYPE x_7_x4_2_ v1_2 -/
def ML_PMATCH_DEMO_TERM_TYPE : term → v → Prop
  | .Vart x0 x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "Vart") 6 0)) [y0, y1] ∧ STRING_TYPE x0 y0 ∧ ML_PMATCH_DEMO_TYPE_TYPE x1 y1
  | .Const x0 x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "Const") 6 1)) [y0, y1] ∧ STRING_TYPE x0 y0 ∧ ML_PMATCH_DEMO_TYPE_TYPE x1 y1
  | .Comb x0 x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "Comb") 6 2)) [y0, y1] ∧ ML_PMATCH_DEMO_TERM_TYPE x0 y0 ∧ ML_PMATCH_DEMO_TERM_TYPE x1 y1
  | .Abs x0 x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "Abs") 6 3)) [y0, y1] ∧ ML_PMATCH_DEMO_TERM_TYPE x0 y0 ∧ ML_PMATCH_DEMO_TERM_TYPE x1 y1

/- HOL4: (∀m t. ML_PMATCH_DEMO_TERM_v (Vart m t) = Conv (SOME (TypeStamp «Vart» 6 0)) [STRING_v m; ML_PMATCH_DEMO_v_v t]) ∧
  (∀m t. ML_PMATCH_DEMO_TERM_v (Const m t) = Conv (SOME (TypeStamp «Const» 6 1)) [STRING_v m; ML_PMATCH_DEMO_v_v t]) ∧
  (∀t t0.
     ML_PMATCH_DEMO_TERM_v (Comb t t0) =
     Conv (SOME (TypeStamp «Comb» 6 2)) [ML_PMATCH_DEMO_TERM_v t; ML_PMATCH_DEMO_TERM_v t0]) ∧
  ∀t t0.
    ML_PMATCH_DEMO_TERM_v (Abs t t0) =
    Conv (SOME (TypeStamp «Abs» 6 3)) [ML_PMATCH_DEMO_TERM_v t; ML_PMATCH_DEMO_TERM_v t0] -/
def ML_PMATCH_DEMO_TERM_v : term → v
  | .Vart x0 x1 => Conv (some (TypeStamp (mlit "Vart") 6 0)) [STRING_v x0, ML_PMATCH_DEMO_v_v x1]
  | .Const x0 x1 => Conv (some (TypeStamp (mlit "Const") 6 1)) [STRING_v x0, ML_PMATCH_DEMO_v_v x1]
  | .Comb x0 x1 => Conv (some (TypeStamp (mlit "Comb") 6 2)) [ML_PMATCH_DEMO_TERM_v x0, ML_PMATCH_DEMO_TERM_v x1]
  | .Abs x0 x1 => Conv (some (TypeStamp (mlit "Abs") 6 3)) [ML_PMATCH_DEMO_TERM_v x0, ML_PMATCH_DEMO_TERM_v x1]

/- HOL4: Definition TRANS_def:
  TRANS c1 c2 =
    pmatch (c1,c2) of
    | (Comb (Comb (Const «=» _) l) m1,
       Comb (Comb (Const «=» _) m2) r) => "yes"
    | _ => "no" -/
def TRANS : term → term → string
  | .Comb (.Comb (.Const n _) _) _, .Comb (.Comb (.Const m _) _) _ =>
    if n = mlit "=" ∧ m = mlit "=" then HOL.lit "yes" else HOL.lit "no"
  | _,_ => HOL.lit "no"
/- HOL4: Definition codomain_def:
  codomain ty = case ty of Tyapp n (y::x::xs) => x | _ => ty -/
def codomain : type → type
  | .Tyapp _ (_::x::_) => x
  | t => t
/- HOL4: Definition rev_assocd_def:
  rev_assocd a l d =
    case l of
      [] => d
    | ((x,y)::l) => if y = a then x else rev_assocd a l d -/
def rev_assocd (a : α) : List (β × α) → β → β
  | [], d => d
  | (x,y)::l, d => if y = a then x else rev_assocd a l d
/- HOL4: Definition alphavars_def:
  alphavars env tm1 tm2 =
    case env of
      [] => (tm1 = tm2)
    | (t1,t2)::oenv =>
         ((t1 = tm1) /\ (t2 = tm2)) \/
         ((t1 <> tm1) /\ (t2 <> tm2) /\ alphavars oenv tm1 tm2) -/
def alphavars : List (α × α) → α → α → Prop
  | [], x,y => x = y
  | (a,b)::l, x,y => (a = x ∧ b = y) ∨ (a ≠ x ∧ b ≠ y ∧ alphavars l x y)
/- HOL4: Definition raconv_def:
  raconv env tm1 tm2 =
    case (tm1,tm2) of
      (Vart _ _, Vart _ _) => alphavars env tm1 tm2
    | (Const _ _, Const _ _) => (tm1 = tm2)
    | (Comb s1 t1, Comb s2 t2) => raconv env s1 s2 /\ raconv env t1 t2
    | (Abs v1 t1, Abs v2 t2) =>
       (case (v1,v2) of
          (Vart n1 ty1, Vart n2 ty2) => (ty1 = ty2) /\
                                      raconv ((v1,v2)::env) t1 t2
        | _ => F)
    | _ => F -/
def raconv (e : List (term × term)) : term → term → Prop
  | x@(.Vart ..),y@(.Vart ..) => alphavars e x y
  | x@(.Const ..),y@(.Const ..) => x = y
  | .Comb s t,.Comb u v => raconv e s u ∧ raconv e t v
  | .Abs (x@(.Vart _ a)) t,.Abs (y@(.Vart _ b)) u => a = b ∧ raconv ((x,y)::e) t u
  | _,_ => False
/- HOL4: Definition variant_def:
  variant _ v = v -/
def variant (_ : α) (x : β) := x
/- HOL4: Definition vfree_in_def:
  vfree_in v tm =
    case tm of
      Abs bv bod => v <> bv /\ vfree_in v bod
    | Comb s t => vfree_in v s \/ vfree_in v t
    | _ => (tm = v) -/
def vfree_in (x : term) : term → Prop
  | .Abs y b => x ≠ y ∧ vfree_in x b
  | .Comb a b => vfree_in x a ∨ vfree_in x b
  | t => t = x
/- HOL4: Definition is_var_def:
  is_var tm =
    case tm of
      Vart bv bod => T
    | _ => F -/
def is_var : term → Prop
  | .Vart .. => True
  | _ => False
/- HOL4: Definition vsubst_aux_def:
  vsubst_aux ilist tm =
    case tm of
      Vart _ _ => rev_assocd tm ilist tm
    | Const _ _ => tm
    | Comb s t => let s' = vsubst_aux ilist s in
                  let t' = vsubst_aux ilist t in
                    Comb s' t'
    | Abs v s  => if ~is_var v then tm else
                  let ilist' = FILTER (\(t,x). x <> v) ilist in
                  if ilist' = [] then tm else
                  let s' = vsubst_aux ilist' s in
                  (* if s' = s then tm else --- commented out becuase it doesn't
                                             seem to fit Harrison's formalisation *)
                  if EXISTS (\(t,x). vfree_in v t /\ vfree_in x s) ilist'
                  then let v' = variant [s'] v in
                         Abs v' (vsubst_aux ((v',v)::ilist') s)
                  else Abs v s' -/
def vsubst_aux (l : List (term × term)) : term → term
  | t@(.Vart ..) => rev_assocd t l t
  | t@(.Const ..) => t
  | .Comb a b => Comb (vsubst_aux l a) (vsubst_aux l b)
  | .Abs x b =>
    let m := FILTER (fun p => p.2 ≠ x) l
    if ¬is_var x ∨ m = [] then Abs x b else
    let t := vsubst_aux m b
    if ∃ p ∈ m, vfree_in x p.1 ∧ vfree_in p.2 b then
      let y := variant [t] x
      Abs y (vsubst_aux ((y,x)::m) b)
    else Abs x t
/- HOL4: Definition foo1_def:
  foo1 theta tm = vsubst_aux theta tm -/
def foo1 := vsubst_aux

/- HOL4: ∀exp.
  dest_Seq exp =
    pmatch exp of
      Let [e1;e2] (Var 1) => SOME (e1,e2)
     | _ => NONE -/
theorem dest_Seq_pmatch :
    ∀ e, dest_Seq e = PMATCH e [
      PMATCH_ROW (fun p : exp × exp => exp.Let [p.1,p.2] (.Var 1)) (fun _ => True) some,
      PMATCH_ROW id (fun _ => True) (fun _ => none)] := by
  intro e
  apply Aux.M5PartC.row
  · rintro ⟨a,b⟩ rfl
    rfl
  · intro h
    rw [Aux.M5PartC.lastRow]
    unfold dest_Seq
    split
    · rename_i a b
      exact (h (a,b) rfl).elim
    · rfl

/- HOL4: (((FST x = (a:'a)) /\ (SND x = (b:'b))) = (x = (a, b))) -/
theorem PAIR_EQ_COLLAPSE :
    ∀ (x : α × β) a b, (x.1 = a ∧ x.2 = b) ↔ x = (a,b) := by
  rintro ⟨x,y⟩ a b
  simp

/- HOL4: ^(rhs(concl(SPEC_ALL codomain_def))) =
    pmatch ty of Tyapp n (y::x::xs) => x | _ => ty -/
theorem codomain_PMATCH :
    ∀ ty : type,
      (match ty with | .Tyapp _ (_ :: x :: _) => x | _ => ty) =
      @PMATCH type type ⟨ty⟩ ty [
        PMATCH_ROW (fun (n,y,x,xs) => Tyapp n (y :: x :: xs)) (fun _ => True) (fun (_,_,x,_) => x),
        PMATCH_ROW id (fun _ => True) (fun _ => ty)] := by
  intro t
  haveI : Nonempty type := ⟨t⟩
  apply Aux.M5PartC.row
  · rintro ⟨a,b,c,d⟩ rfl
    rfl
  · intro h
    rw [Aux.M5PartC.lastRow]
    split
    · rename_i a b c d
      exact (h (a,b,c,d) rfl).elim
    · rfl

/- HOL4: ^(rhs(concl(SPEC_ALL rev_assocd_def))) =
    pmatch l of
       (x,y)::l1 => if y = a then x else rev_assocd a l1 d
     | _ => d -/
theorem rev_assocd_PMATCH :
    ∀ (a : α) (l : List (β × α)) (d : β),
      (match l with
       | [] => d
       | (x,y) :: l1 => if y = a then x else rev_assocd a l1 d) =
      @PMATCH _ β ⟨d⟩ l [
        PMATCH_ROW (fun (x,y,l1) => (x,y) :: l1) (fun _ => True)
          (fun (x,y,l1) => if y = a then x else rev_assocd a l1 d),
        PMATCH_ROW id (fun _ => True) (fun _ => d)] := by
  intro a l d
  haveI : Nonempty β := ⟨d⟩
  apply Aux.M5PartC.row
  · rintro ⟨x,y,t⟩ rfl
    rfl
  · intro h
    rw [Aux.M5PartC.lastRow]
    cases l with
    | nil => rfl
    | cons x t => exact (h (x.1,x.2,t) rfl).elim

/- HOL4: ^(rhs(concl(SPEC_ALL raconv_def))) =
    pmatch (tm1,tm2) of
    | (Vart _ _, Vart _ _) => alphavars env tm1 tm2
    | (Const _ _, Const _ _) => (tm1 = tm2)
    | (Comb s1 t1, Comb s2 t2)
        => raconv env s1 s2 ∧ raconv env t1 t2
    | (Abs v1 t1, Abs v2 t2)
        => (pmatch (v1,v2) of
            | (Vart n1 ty1,Vart n2 ty2)
                => (ty1 = ty2) ∧ raconv ((v1,v2)::env) t1 t2
            | _ => F)
    | _ => F -/
theorem raconv_PMATCH :
    ∀ (env : List (term × term)) (tm1 tm2 : term),
      (match tm1, tm2 with
       | .Vart _ _, .Vart _ _ => alphavars env tm1 tm2
       | .Const _ _, .Const _ _ => tm1 = tm2
       | .Comb s1 t1, .Comb s2 t2 => raconv env s1 s2 ∧ raconv env t1 t2
       | .Abs v1 t1, .Abs v2 t2 =>
         (match v1, v2 with
          | .Vart _ ty1, .Vart _ ty2 => ty1 = ty2 ∧ raconv ((v1,v2) :: env) t1 t2
          | _, _ => False)
       | _, _ => False) ↔
      PMATCH (tm1,tm2) [
        PMATCH_ROW (fun (a,b,c,d) => (Vart a b,Vart c d)) (fun _ => True)
          (fun _ => alphavars env tm1 tm2),
        PMATCH_ROW (fun (a,b,c,d) => (Const a b,Const c d)) (fun _ => True)
          (fun _ => tm1 = tm2),
        PMATCH_ROW (fun (s1,t1,s2,t2) => (Comb s1 t1,Comb s2 t2)) (fun _ => True)
          (fun (s1,t1,s2,t2) => raconv env s1 s2 ∧ raconv env t1 t2),
        PMATCH_ROW (fun (v1,t1,v2,t2) => (Abs v1 t1,Abs v2 t2)) (fun _ => True)
          (fun (v1,t1,v2,t2) => PMATCH (v1,v2) [
            PMATCH_ROW (fun (a,b,c,d) => (Vart a b,Vart c d)) (fun _ => True)
              (fun (_,ty1,_,ty2) => ty1 = ty2 ∧ raconv ((v1,v2) :: env) t1 t2),
            PMATCH_ROW id (fun _ => True) (fun _ => False)]),
        PMATCH_ROW id (fun _ => True) (fun _ => False)] := by
  intro e x y
  apply Iff.of_eq
  apply Aux.M5PartC.row
  · rintro ⟨a,b,c,d⟩ h
    cases h
    rfl
  intro hv
  apply Aux.M5PartC.row
  · rintro ⟨a,b,c,d⟩ h
    cases h
    rfl
  intro hc
  apply Aux.M5PartC.row
  · rintro ⟨a,b,c,d⟩ h
    cases h
    rfl
  intro hm
  apply Aux.M5PartC.row
  · rintro ⟨a,b,c,d⟩ h
    cases h
    apply Aux.M5PartC.row
    · rintro ⟨u,v,w,z⟩ he
      cases he
      rfl
    · intro hn
      rw [Aux.M5PartC.lastRow]
      cases a <;> cases c <;> first | rfl | exact (hn (_,_,_,_) rfl).elim
  intro ha
  rw [Aux.M5PartC.lastRow]
  cases x <;> cases y <;> first | rfl | exact (hv (_,_,_,_) rfl).elim |
    exact (hc (_,_,_,_) rfl).elim | exact (hm (_,_,_,_) rfl).elim | exact (ha (_,_,_,_) rfl).elim

end ml_pmatch_demo
