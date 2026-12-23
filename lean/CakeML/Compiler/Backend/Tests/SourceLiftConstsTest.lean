import CakeML.Compiler.Backend.SourceLiftConsts
import CakeML.Semantics.Evaluate

noncomputable section
open Classical
namespace Aux.M8PartB
open HOL mlstring source_lift_consts

theorem disjointIff {α : Type} (f : Names) (b : fmap mlstring α) :
    maps_disjoint f b ↔ ∀ x, FDOM b x → ¬ FDOM f x := by
  unfold maps_disjoint
  constructor
  · intro h x hx
    have he := congrArg (fun m : Names => m.look x) h
    simp [str_empty,FEMPTY,DRESTRICT,hx] at he
    simp [FDOM,← he]
  · intro h
    unfold str_empty FEMPTY DRESTRICT
    congr 1
    funext x
    split
    · rename_i hx
      symm
      simpa [FDOM] using h x hx
    · rfl

theorem disjointEmpty {α : Type} (f : Names) :
    maps_disjoint f (FEMPTY : fmap mlstring α) := by
  simp [disjointIff, FDOM,FEMPTY]

theorem disjointUpdate {α : Type} (f : Names) (b : fmap mlstring α) (k : mlstring) (v : α) :
    maps_disjoint f (FUPDATE b (k,v)) ↔ ¬FDOM f k ∧ maps_disjoint f b := by
  simp only [disjointIff,FDOM,FUPDATE]
  constructor
  · intro h
    refine ⟨h k (by simp),fun x hx => h x ?_⟩
    split <;> simp_all
  · rintro ⟨hn,h⟩ x hx
    split at hx
    · subst x
      exact hn
    · exact h x hx

theorem domUnion (a b : Names) (x : mlstring) :
    FDOM (FUNION a b) x ↔ FDOM a x ∨ FDOM b x := by
  unfold FDOM FUNION
  cases h : a.look x <;> simp_all
theorem domUpdate {α : Type} (f : fmap mlstring α) (n x : mlstring) (y : α) :
    FDOM (FUPDATE f (n,y)) x ↔ x = n ∨ FDOM f x := by
  by_cases h : x = n <;> simp [FUPDATE,FDOM,h]

theorem domDelete {α : Type} (f : fmap mlstring α) (n x : mlstring) :
    FDOM (fdomsub f n) x ↔ x ≠ n ∧ FDOM f x := by
  by_cases h : x = n <;> simp [fdomsub,DRESTRICT,FDOM,COMPL,INSERT,EMPTY,h]

theorem domEmpty {α : Type} (x : mlstring) : ¬ FDOM (FEMPTY : fmap mlstring α) x := by
  simp [FDOM,FEMPTY]

theorem lookupDelete {α : Type} (f : fmap mlstring α) (n x : mlstring) :
    FLOOKUP (fdomsub f n) x = if x = n then none else FLOOKUP f x := by
  by_cases h : x = n <;> simp [fdomsub,DRESTRICT,FLOOKUP,COMPL,INSERT,EMPTY,h]

theorem lookupUpdate {α : Type} (f : fmap mlstring α) (n x : mlstring) (y : α) :
    FLOOKUP (FUPDATE f (n,y)) x = if x = n then some y else FLOOKUP f x := rfl

theorem lookupEmpty {α : Type} (x : mlstring) : FLOOKUP (FEMPTY : fmap mlstring α) x = none := rfl

theorem lookupNames (s : Names) (x : mlstring) :
    FLOOKUP s x = none ↔ ¬FDOM s x := by simp [FLOOKUP,FDOM]

theorem literalPrefix (s t : HOL.string) :
    isPREFIX s t ↔ t.take s.length = s := by
  induction s generalizing t with
  | nil => simp [isPREFIX]
  | cons x xs ih =>
    cases t <;> simp [isPREFIX,ih,eq_comm]

theorem disjointDelete {α : Type} (f : Names) (b : fmap mlstring α) (x : mlstring) :
    maps_disjoint f (fdomsub b x) ↔ maps_disjoint (fdomsub f x) b := by
  simp only [disjointIff,domDelete]
  grind

end Aux.M8PartB

namespace source_lift_consts_test

/- HOL4: Overload comp[local] = ``source_lift_consts$compile_dec`` -/
abbrev comp := source_lift_consts.compile_dec

open ast mlstring «namespace» semanticPrimitives evaluate source_lift_consts

/- HOL4: comp
    (Dlet NoLocs (Pvar «cheap»)
      (Fun «n»
        (Fun «m»
          (Con NONE
            [
              (Var (Short «n»));
              (Lit (IntLit 0));
              (Lit (IntLit (-17)));
              (Lit (Char #"x"));
              (Lit (Word8 255w));
              (Con NONE []);
              (Con (SOME (Short «None»)) [])]))))
  =
    (Dlet NoLocs (Pvar «cheap»)
      (Fun «n»
        (Fun «m»
          (Con NONE
            [
              (Var (Short «n»));
              (Lit (IntLit 0));
              (Lit (IntLit (-17)));
              (Lit (Char #"x"));
              (Lit (Word8 255w));
              (Con NONE []);
              (Con (SOME (Short «None»)) [])])))) -/
open HOL Aux.M8PartB
attribute [local simp] comp compile_dec compile_decs source_dce.no_Open source_dce.is_Open
  every_exp EVERY MAP FOLDR Var annotate_exp annotate_exps annotate_funs annotate_pes
  bump bump_all bump_pat bump_pats bind_all delete_all tree_exp tree_fvs tree_value
  str_empty is_Fun is_trivial max_list is_shift_name is_word64_lit
  is_shift_call is_lit_shift allow_lift choose_name choose_names emit_dec emit_value
  rename_var lift_exp lower_exp lift_exps lift_funs lift_pes make_local pat_bindings
  pats_bindings make_name constant_prefix strcat_thm explode_implode
  disjointEmpty disjointUpdate mlit isprefix_thm literalPrefix
  domUpdate domDelete domUnion domEmpty lookupNames lookupUpdate lookupDelete lookupEmpty
  disjointDelete FUPDATE_LIST ZIP

theorem test_cheap_leaves_stay_in_nested_functions :
    comp
        (Dlet NoLocs (Pvar (mlit "cheap"))
          (Fun (mlit "n")
            (Fun (mlit "m")
              (Con none
                [
                  (Var (Short (mlit "n"))),
                  (Lit (IntLit 0)),
                  (Lit (IntLit (-17))),
                  (Lit (ast.Char (HOL.chr 'x'))),
                  (Lit (Word8 255)),
                  (Con none []),
                  (Con (some (Short (mlit "None"))) [])]))))
      =
        (Dlet NoLocs (Pvar (mlit "cheap"))
          (Fun (mlit "n")
            (Fun (mlit "m")
              (Con none
                [
                  (Var (Short (mlit "n"))),
                  (Lit (IntLit 0)),
                  (Lit (IntLit (-17))),
                  (Lit (ast.Char (HOL.chr 'x'))),
                  (Lit (Word8 255)),
                  (Con none []),
                  (Con (some (Short (mlit "None"))) [])])))) := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dlet NoLocs (Pvar «payload»)
      (Fun «n»
        (Fun «m»
          (Con NONE
            [
              (Lit (StrLit «a rather expensive constant»));
              (Con NONE
                [
                  (Lit (IntLit 1208925819614629174706176));
                  (Lit (IntLit (-1208925819614629174706176)));
                  (Con (SOME (Short «None»)) [])])]))))
  =
    (Dlocal
      [
        (Dlet NoLocs (Pvar «constant_»)
          (Con NONE
            [
              (Lit (StrLit «a rather expensive constant»));
              (Con NONE
                [
                  (Lit (IntLit 1208925819614629174706176));
                  (Lit (IntLit (-1208925819614629174706176)));
                  (Con (SOME (Short «None»)) [])])]))]
      [
        (Dlet NoLocs (Pvar «payload»)
          (Fun «n» (Fun «m» (Var (Short «constant_»)))))]) -/
theorem test_maximal_constant_constructor :
    comp
        (Dlet NoLocs (Pvar (mlit "payload"))
          (Fun (mlit "n")
            (Fun (mlit "m")
              (Con none
                [
                  (Lit (StrLit (mlit "a rather expensive constant"))),
                  (Con none
                    [
                      (Lit (IntLit 1208925819614629174706176)),
                      (Lit (IntLit (-1208925819614629174706176))),
                      (Con (some (Short (mlit "None"))) [])])]))))
      =
        (Dlocal
          [
            (Dlet NoLocs (Pvar (mlit "constant_"))
              (Con none
                [
                  (Lit (StrLit (mlit "a rather expensive constant"))),
                  (Con none
                    [
                      (Lit (IntLit 1208925819614629174706176)),
                      (Lit (IntLit (-1208925819614629174706176))),
                      (Con (some (Short (mlit "None"))) [])])]))]
          [
            (Dlet NoLocs (Pvar (mlit "payload"))
              (Fun (mlit "n") (Fun (mlit "m") (Var (Short (mlit "constant_"))))))]) := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dlet NoLocs (Pvar «siblings»)
      (Fun «n»
        (Con NONE
          [
            (Var (Short «n»));
            (Con NONE
              [(Lit (StrLit «positive»)); (Lit (IntLit 1208925819614629174706176))]);
            (Con NONE
              [(Lit (StrLit «negative»)); (Lit (IntLit (-1208925819614629174706176)))])])))
  =
    (Dlocal
      [
        (Dlet NoLocs (Pvar «constant_»)
          (Con NONE
            [(Lit (StrLit «positive»)); (Lit (IntLit 1208925819614629174706176))]));
        (Dlet NoLocs (Pvar «constant__»)
          (Con NONE
            [(Lit (StrLit «negative»)); (Lit (IntLit (-1208925819614629174706176)))]))]
      [
        (Dlet NoLocs (Pvar «siblings»)
          (Fun «n»
            (Con NONE
              [(Var (Short «n»)); (Var (Short «constant_»)); (Var (Short «constant__»))])))]) -/
theorem test_mixed_constructor_siblings :
    comp
        (Dlet NoLocs (Pvar (mlit "siblings"))
          (Fun (mlit "n")
            (Con none
              [
                (Var (Short (mlit "n"))),
                (Con none
                  [(Lit (StrLit (mlit "positive"))), (Lit (IntLit 1208925819614629174706176))]),
                (Con none
                  [(Lit (StrLit (mlit "negative"))), (Lit (IntLit (-1208925819614629174706176)))])])))
      =
        (Dlocal
          [
            (Dlet NoLocs (Pvar (mlit "constant_"))
              (Con none
                [(Lit (StrLit (mlit "positive"))), (Lit (IntLit 1208925819614629174706176))])),
            (Dlet NoLocs (Pvar (mlit "constant__"))
              (Con none
                [(Lit (StrLit (mlit "negative"))), (Lit (IntLit (-1208925819614629174706176)))]))]
          [
            (Dlet NoLocs (Pvar (mlit "siblings"))
              (Fun (mlit "n")
                (Con none
                  [(Var (Short (mlit "n"))), (Var (Short (mlit "constant_"))), (Var (Short (mlit "constant__")))])))]) := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dlet NoLocs (Pvar «choose»)
      (Fun «flag»
        (Fun «unused»
          (If (Var (Short «flag»))
            (Con NONE
              [(Lit (StrLit «yes»)); (Lit (IntLit 1208925819614629174706176))])
            (Con NONE
              [(Lit (StrLit «no»)); (Lit (IntLit (-1208925819614629174706176)))])))))
  =
    (Dlocal
      [
        (Dlet NoLocs (Pvar «constant_»)
          (Con NONE
            [(Lit (StrLit «yes»)); (Lit (IntLit 1208925819614629174706176))]));
        (Dlet NoLocs (Pvar «constant__»)
          (Con NONE
            [(Lit (StrLit «no»)); (Lit (IntLit (-1208925819614629174706176)))]))]
      [
        (Dlet NoLocs (Pvar «choose»)
          (Fun «flag»
            (Fun «unused»
              (If (Var (Short «flag»)) (Var (Short «constant_»)) (Var (Short «constant__»))))))]) -/
theorem test_constants_in_both_nested_branches :
    comp
        (Dlet NoLocs (Pvar (mlit "choose"))
          (Fun (mlit "flag")
            (Fun (mlit "unused")
              (If (Var (Short (mlit "flag")))
                (Con none
                  [(Lit (StrLit (mlit "yes"))), (Lit (IntLit 1208925819614629174706176))])
                (Con none
                  [(Lit (StrLit (mlit "no"))), (Lit (IntLit (-1208925819614629174706176)))])))))
      =
        (Dlocal
          [
            (Dlet NoLocs (Pvar (mlit "constant_"))
              (Con none
                [(Lit (StrLit (mlit "yes"))), (Lit (IntLit 1208925819614629174706176))])),
            (Dlet NoLocs (Pvar (mlit "constant__"))
              (Con none
                [(Lit (StrLit (mlit "no"))), (Lit (IntLit (-1208925819614629174706176)))]))]
          [
            (Dlet NoLocs (Pvar (mlit "choose"))
              (Fun (mlit "flag")
                (Fun (mlit "unused")
                  (If (Var (Short (mlit "flag"))) (Var (Short (mlit "constant_"))) (Var (Short (mlit "constant__")))))))]) := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dlet NoLocs (Pvar «top»)
      (Let (SOME «payload»)
        (Con NONE
          [(Lit (StrLit «top level»)); (Lit (IntLit 1208925819614629174706176))])
        (Con NONE [(Var (Short «payload»)); (Lit (IntLit 1))])))
  =
    (Dlet NoLocs (Pvar «top»)
      (Let (SOME «payload»)
        (Con NONE
          [(Lit (StrLit «top level»)); (Lit (IntLit 1208925819614629174706176))])
        (Con NONE [(Var (Short «payload»)); (Lit (IntLit 1))]))) -/
theorem test_top_level_expensive_data_stays_put :
    comp
        (Dlet NoLocs (Pvar (mlit "top"))
          (Let (some (mlit "payload"))
            (Con none
              [(Lit (StrLit (mlit "top level"))), (Lit (IntLit 1208925819614629174706176))])
            (Con none [(Var (Short (mlit "payload"))), (Lit (IntLit 1))])))
      =
        (Dlet NoLocs (Pvar (mlit "top"))
          (Let (some (mlit "payload"))
            (Con none
              [(Lit (StrLit (mlit "top level"))), (Lit (IntLit 1208925819614629174706176))])
            (Con none [(Var (Short (mlit "payload"))), (Lit (IntLit 1))]))) := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dletrec NoLocs
      [(«foo», «y»,
        Con NONE
          [Var (Short «y»);
           Fun «x»
             (Con (SOME (Short «::»))
               [Fun «y» (Lit (StrLit «hi»));
                Con (SOME (Short «[]»)) []])])])
  =
    (Dlocal
      [
        Dlet NoLocs (Pvar «constant_»)
          (Lit (StrLit «hi»));
        Dlet NoLocs (Pvar «constant__»)
          (Fun «y» (Var (Short «constant_»)));
        Dlet NoLocs (Pvar «constant___»)
          (Con (SOME (Short «::»))
            [Var (Short «constant__»);
             Con (SOME (Short «[]»)) []]);
        Dlet NoLocs (Pvar «constant____»)
          (Fun «x» (Var (Short «constant___»)))
      ]
      [
        Dletrec NoLocs
          [(«foo», «y»,
            Con NONE [Var (Short «y»); Var (Short «constant____»)])]
      ]) -/
theorem test_nested_function_list_dependency_chain :
    comp
        (Dletrec NoLocs
          [((mlit "foo"), (mlit "y"),
            Con none
              [Var (Short (mlit "y")),
               Fun (mlit "x")
                 (Con (some (Short (mlit "::")))
                   [Fun (mlit "y") (Lit (StrLit (mlit "hi"))),
                    Con (some (Short (mlit "[]"))) []])])])
      =
        (Dlocal
          [
            Dlet NoLocs (Pvar (mlit "constant_"))
              (Lit (StrLit (mlit "hi"))),
            Dlet NoLocs (Pvar (mlit "constant__"))
              (Fun (mlit "y") (Var (Short (mlit "constant_")))),
            Dlet NoLocs (Pvar (mlit "constant___"))
              (Con (some (Short (mlit "::")))
                [Var (Short (mlit "constant__")),
                 Con (some (Short (mlit "[]"))) []]),
            Dlet NoLocs (Pvar (mlit "constant____"))
              (Fun (mlit "x") (Var (Short (mlit "constant___"))))
          ]
          [
            Dletrec NoLocs
              [((mlit "foo"), (mlit "y"),
                Con none [Var (Short (mlit "y")), Var (Short (mlit "constant____"))])]
          ]) := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dlet NoLocs (Pvar «invoke»)
      (Fun «n»
        (App Opapp
          [(Fun «x» (Fun «y» (Var (Short «y»)))); (Var (Short «n»))])))
  =
    (Dlocal
      [
        (Dlet NoLocs (Pvar «constant_»)
          (Fun «x» (Fun «y» (Var (Short «y»)))))]
      [
        (Dlet NoLocs (Pvar «invoke»)
          (Fun «n»
            (App Opapp [(Var (Short «constant_»)); (Var (Short «n»))])))]) -/
theorem test_closed_curried_function_stays_whole :
    comp
        (Dlet NoLocs (Pvar (mlit "invoke"))
          (Fun (mlit "n")
            (App Opapp
              [(Fun (mlit "x") (Fun (mlit "y") (Var (Short (mlit "y"))))), (Var (Short (mlit "n")))])))
      =
        (Dlocal
          [
            (Dlet NoLocs (Pvar (mlit "constant_"))
              (Fun (mlit "x") (Fun (mlit "y") (Var (Short (mlit "y"))))))]
          [
            (Dlet NoLocs (Pvar (mlit "invoke"))
              (Fun (mlit "n")
                (App Opapp [(Var (Short (mlit "constant_"))), (Var (Short (mlit "n")))])))]) := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dlet NoLocs (Pvar «invoke»)
      (Fun «n»
        (App Opapp
          [
            (Fun «x»
              (Fun «y»
                (App (Arith Add IntT) [(Var (Short «x»)); (Var (Short «y»))])));
            (Var (Short «n»))])))
  =
    (Dlocal
      [
        (Dlet NoLocs (Pvar «constant_»)
          (Fun «x»
            (Fun «y»
              (App (Arith Add IntT) [(Var (Short «x»)); (Var (Short «y»))]))))]
      [
        (Dlet NoLocs (Pvar «invoke»)
          (Fun «n»
            (App Opapp [(Var (Short «constant_»)); (Var (Short «n»))])))]) -/
theorem test_curried_function_capturing_first_argument :
    comp
        (Dlet NoLocs (Pvar (mlit "invoke"))
          (Fun (mlit "n")
            (App Opapp
              [
                (Fun (mlit "x")
                  (Fun (mlit "y")
                    (App (Arith ast.Add IntT) [(Var (Short (mlit "x"))), (Var (Short (mlit "y")))]))),
                (Var (Short (mlit "n")))])))
      =
        (Dlocal
          [
            (Dlet NoLocs (Pvar (mlit "constant_"))
              (Fun (mlit "x")
                (Fun (mlit "y")
                  (App (Arith ast.Add IntT) [(Var (Short (mlit "x"))), (Var (Short (mlit "y")))]))))]
          [
            (Dlet NoLocs (Pvar (mlit "invoke"))
              (Fun (mlit "n")
                (App Opapp [(Var (Short (mlit "constant_"))), (Var (Short (mlit "n")))])))]) := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dlet NoLocs (Pvar «capture»)
      (Fun «n»
        (App Opapp
          [
            (Fun «x»
              (Fun «y»
                (Con NONE
                  [(Var (Short «n»)); (Var (Short «x»)); (Var (Short «y»))])));
            (Var (Short «n»))])))
  =
    (Dlet NoLocs (Pvar «capture»)
      (Fun «n»
        (App Opapp
          [
            (Fun «x»
              (Fun «y»
                (Con NONE
                  [(Var (Short «n»)); (Var (Short «x»)); (Var (Short «y»))])));
            (Var (Short «n»))]))) -/
theorem test_outer_capture_prevents_whole_closure_lift :
    comp
        (Dlet NoLocs (Pvar (mlit "capture"))
          (Fun (mlit "n")
            (App Opapp
              [
                (Fun (mlit "x")
                  (Fun (mlit "y")
                    (Con none
                      [(Var (Short (mlit "n"))), (Var (Short (mlit "x"))), (Var (Short (mlit "y")))]))),
                (Var (Short (mlit "n")))])))
      =
        (Dlet NoLocs (Pvar (mlit "capture"))
          (Fun (mlit "n")
            (App Opapp
              [
                (Fun (mlit "x")
                  (Fun (mlit "y")
                    (Con none
                      [(Var (Short (mlit "n"))), (Var (Short (mlit "x"))), (Var (Short (mlit "y")))]))),
                (Var (Short (mlit "n")))]))) := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dlet NoLocs (Pvar «capture_data»)
      (Fun «n»
        (App Opapp
          [
            (Fun «x»
              (Con NONE
                [
                  (Var (Short «n»));
                  (Var (Short «x»));
                  (Lit (StrLit «captured function payload»))]));
            (Var (Short «n»))])))
  =
    (Dlocal
      [
        (Dlet NoLocs (Pvar «constant_») (Lit (StrLit «captured function payload»)))]
      [
        (Dlet NoLocs (Pvar «capture_data»)
          (Fun «n»
            (App Opapp
              [
                (Fun «x»
                  (Con NONE
                    [(Var (Short «n»)); (Var (Short «x»)); (Var (Short «constant_»))]));
                (Var (Short «n»))])))]) -/
theorem test_lift_data_inside_capturing_closure :
    comp
        (Dlet NoLocs (Pvar (mlit "capture_data"))
          (Fun (mlit "n")
            (App Opapp
              [
                (Fun (mlit "x")
                  (Con none
                    [
                      (Var (Short (mlit "n"))),
                      (Var (Short (mlit "x"))),
                      (Lit (StrLit (mlit "captured function payload")))])),
                (Var (Short (mlit "n")))])))
      =
        (Dlocal
          [
            (Dlet NoLocs (Pvar (mlit "constant_")) (Lit (StrLit (mlit "captured function payload"))))]
          [
            (Dlet NoLocs (Pvar (mlit "capture_data"))
              (Fun (mlit "n")
                (App Opapp
                  [
                    (Fun (mlit "x")
                      (Con none
                        [(Var (Short (mlit "n"))), (Var (Short (mlit "x"))), (Var (Short (mlit "constant_")))])),
                    (Var (Short (mlit "n")))])))]) := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dlet NoLocs (Pvar «shadow»)
      (Fun «n»
        (App Opapp [(Fun «n» (Var (Short «n»))); (Var (Short «n»))])))
  =
    (Dlocal
      [
        (Dlet NoLocs (Pvar «constant_»)
          (Fun «n» (Var (Short «n»))))]
      [
        (Dlet NoLocs (Pvar «shadow»)
          (Fun «n»
            (App Opapp [(Var (Short «constant_»)); (Var (Short «n»))])))]) -/
theorem test_parameter_shadowing_makes_inner_function_closed :
    comp
        (Dlet NoLocs (Pvar (mlit "shadow"))
          (Fun (mlit "n")
            (App Opapp [(Fun (mlit "n") (Var (Short (mlit "n")))), (Var (Short (mlit "n")))])))
      =
        (Dlocal
          [
            (Dlet NoLocs (Pvar (mlit "constant_"))
              (Fun (mlit "n") (Var (Short (mlit "n")))))]
          [
            (Dlet NoLocs (Pvar (mlit "shadow"))
              (Fun (mlit "n")
                (App Opapp [(Var (Short (mlit "constant_"))), (Var (Short (mlit "n")))])))]) := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dletrec NoLocs
      [
        («foo», «n»,
          (Letrec
            [(«bar»,«m»,(App (Arith Add IntT) [(Var (Short «m»)); (Lit (IntLit 1))]))]
            (App Opapp [(Var (Short «bar»)); (Var (Short «n»))])))])
  =
    (Dlocal
      [
        (Dletrec NoLocs
          [(«bar»,«m»,(App (Arith Add IntT) [(Var (Short «m»)); (Lit (IntLit 1))]))])]
      [
        (Dletrec NoLocs
          [(«foo»,«n»,(App Opapp [(Var (Short «bar»)); (Var (Short «n»))]))])]) -/
theorem test_named_closed_function_from_plan :
    comp
        (Dletrec NoLocs
          [
            ((mlit "foo"), (mlit "n"),
              (Letrec
                [((mlit "bar"),(mlit "m"),(App (Arith ast.Add IntT) [(Var (Short (mlit "m"))), (Lit (IntLit 1))]))]
                (App Opapp [(Var (Short (mlit "bar"))), (Var (Short (mlit "n")))])))])
      =
        (Dlocal
          [
            (Dletrec NoLocs
              [((mlit "bar"),(mlit "m"),(App (Arith ast.Add IntT) [(Var (Short (mlit "m"))), (Lit (IntLit 1))]))])]
          [
            (Dletrec NoLocs
              [((mlit "foo"),(mlit "n"),(App Opapp [(Var (Short (mlit "bar"))), (Var (Short (mlit "n")))]))])]) := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dletrec NoLocs
      [
        («foo», «n»,
          (Let (SOME «bar»)
            (Fun «x» (Fun «y» (Var (Short «y»))))
            (App Opapp
              [(App Opapp [(Var (Short «bar»)); (Var (Short «n»))]); (Lit (IntLit 5))])))])
  =
    (Dlocal
      [
        (Dlet NoLocs (Pvar «bar»)
          (Fun «x» (Fun «y» (Var (Short «y»)))))]
      [
        (Dletrec NoLocs
          [
            («foo», «n»,
              (App Opapp
                [(App Opapp [(Var (Short «bar»)); (Var (Short «n»))]); (Lit (IntLit 5))]))])]) -/
theorem test_named_curried_value_from_plan :
    comp
        (Dletrec NoLocs
          [
            ((mlit "foo"), (mlit "n"),
              (Let (some (mlit "bar"))
                (Fun (mlit "x") (Fun (mlit "y") (Var (Short (mlit "y")))))
                (App Opapp
                  [(App Opapp [(Var (Short (mlit "bar"))), (Var (Short (mlit "n")))]), (Lit (IntLit 5))])))])
      =
        (Dlocal
          [
            (Dlet NoLocs (Pvar (mlit "bar"))
              (Fun (mlit "x") (Fun (mlit "y") (Var (Short (mlit "y"))))))]
          [
            (Dletrec NoLocs
              [
                ((mlit "foo"), (mlit "n"),
                  (App Opapp
                    [(App Opapp [(Var (Short (mlit "bar"))), (Var (Short (mlit "n")))]), (Lit (IntLit 5))]))])]) := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dletrec NoLocs
      [
        («foo», «n»,
          (Letrec
            [(«h1»,«m»,(App (Arith Add IntT) [(Var (Short «m»)); (Lit (IntLit 1))]))]
            (Letrec
              [(«h2»,«k»,(App Opapp [(Var (Short «h1»)); (Var (Short «k»))]))]
              (Letrec
                [(«h3»,«j»,(App Opapp [(Var (Short «h2»)); (Var (Short «j»))]))]
                (App Opapp [(Var (Short «h3»)); (Var (Short «n»))])))))])
  =
    (Dlocal
      [
        (Dletrec NoLocs
          [(«h1»,«m»,(App (Arith Add IntT) [(Var (Short «m»)); (Lit (IntLit 1))]))]);
        (Dletrec NoLocs
          [(«h2»,«k»,(App Opapp [(Var (Short «h1»)); (Var (Short «k»))]))]);
        (Dletrec NoLocs
          [(«h3»,«j»,(App Opapp [(Var (Short «h2»)); (Var (Short «j»))]))])]
      [
        (Dletrec NoLocs
          [(«foo»,«n»,(App Opapp [(Var (Short «h3»)); (Var (Short «n»))]))])]) -/
theorem test_three_stage_closedish_dependency_chain :
    comp
        (Dletrec NoLocs
          [
            ((mlit "foo"), (mlit "n"),
              (Letrec
                [((mlit "h1"),(mlit "m"),(App (Arith ast.Add IntT) [(Var (Short (mlit "m"))), (Lit (IntLit 1))]))]
                (Letrec
                  [((mlit "h2"),(mlit "k"),(App Opapp [(Var (Short (mlit "h1"))), (Var (Short (mlit "k")))]))]
                  (Letrec
                    [((mlit "h3"),(mlit "j"),(App Opapp [(Var (Short (mlit "h2"))), (Var (Short (mlit "j")))]))]
                    (App Opapp [(Var (Short (mlit "h3"))), (Var (Short (mlit "n")))])))))])
      =
        (Dlocal
          [
            (Dletrec NoLocs
              [((mlit "h1"),(mlit "m"),(App (Arith ast.Add IntT) [(Var (Short (mlit "m"))), (Lit (IntLit 1))]))]),
            (Dletrec NoLocs
              [((mlit "h2"),(mlit "k"),(App Opapp [(Var (Short (mlit "h1"))), (Var (Short (mlit "k")))]))]),
            (Dletrec NoLocs
              [((mlit "h3"),(mlit "j"),(App Opapp [(Var (Short (mlit "h2"))), (Var (Short (mlit "j")))]))])]
          [
            (Dletrec NoLocs
              [((mlit "foo"),(mlit "n"),(App Opapp [(Var (Short (mlit "h3"))), (Var (Short (mlit "n")))]))])]) := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dletrec NoLocs
      [
        («foo», «n»,
          (Letrec
            [(«h1»,«m»,(App (Arith Add IntT) [(Var (Short «n»)); (Var (Short «m»))]))]
            (Letrec
              [(«h2»,«k»,(App Opapp [(Var (Short «h1»)); (Var (Short «k»))]))]
              (Letrec
                [(«h3»,«j»,(App Opapp [(Var (Short «h2»)); (Var (Short «j»))]))]
                (App Opapp [(Var (Short «h3»)); (Var (Short «n»))])))))])
  =
    (Dletrec NoLocs
      [
        («foo», «n»,
          (Letrec
            [(«h1»,«m»,(App (Arith Add IntT) [(Var (Short «n»)); (Var (Short «m»))]))]
            (Letrec
              [(«h2»,«k»,(App Opapp [(Var (Short «h1»)); (Var (Short «k»))]))]
              (Letrec
                [(«h3»,«j»,(App Opapp [(Var (Short «h2»)); (Var (Short «j»))]))]
                (App Opapp [(Var (Short «h3»)); (Var (Short «n»))])))))]) -/
theorem test_captured_root_blocks_dependency_chain :
    comp
        (Dletrec NoLocs
          [
            ((mlit "foo"), (mlit "n"),
              (Letrec
                [((mlit "h1"),(mlit "m"),(App (Arith ast.Add IntT) [(Var (Short (mlit "n"))), (Var (Short (mlit "m")))]))]
                (Letrec
                  [((mlit "h2"),(mlit "k"),(App Opapp [(Var (Short (mlit "h1"))), (Var (Short (mlit "k")))]))]
                  (Letrec
                    [((mlit "h3"),(mlit "j"),(App Opapp [(Var (Short (mlit "h2"))), (Var (Short (mlit "j")))]))]
                    (App Opapp [(Var (Short (mlit "h3"))), (Var (Short (mlit "n")))])))))])
      =
        (Dletrec NoLocs
          [
            ((mlit "foo"), (mlit "n"),
              (Letrec
                [((mlit "h1"),(mlit "m"),(App (Arith ast.Add IntT) [(Var (Short (mlit "n"))), (Var (Short (mlit "m")))]))]
                (Letrec
                  [((mlit "h2"),(mlit "k"),(App Opapp [(Var (Short (mlit "h1"))), (Var (Short (mlit "k")))]))]
                  (Letrec
                    [((mlit "h3"),(mlit "j"),(App Opapp [(Var (Short (mlit "h2"))), (Var (Short (mlit "j")))]))]
                    (App Opapp [(Var (Short (mlit "h3"))), (Var (Short (mlit "n")))])))))]) := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dletrec NoLocs
      [
        («parity», «n»,
          (Letrec
            [
              («even», «k»,
                (If
                  (App (Test Equal IntT) [(Var (Short «k»)); (Lit (IntLit 0))])
                  (Con (SOME (Short «True»)) [])
                  (App Opapp
                    [
                      (Var (Short «odd»));
                      (App (Arith Add IntT) [(Var (Short «k»)); (Lit (IntLit (-1)))])])));
              («odd», «k»,
                (If
                  (App (Test Equal IntT) [(Var (Short «k»)); (Lit (IntLit 0))])
                  (Con (SOME (Short «False»)) [])
                  (App Opapp
                    [
                      (Var (Short «even»));
                      (App (Arith Add IntT) [(Var (Short «k»)); (Lit (IntLit (-1)))])])))]
            (App Opapp [(Var (Short «even»)); (Var (Short «n»))])))])
  =
    (Dlocal
      [
        (Dletrec NoLocs
          [
            («even», «k»,
              (If
                (App (Test Equal IntT) [(Var (Short «k»)); (Lit (IntLit 0))])
                (Con (SOME (Short «True»)) [])
                (App Opapp
                  [
                    (Var (Short «odd»));
                    (App (Arith Add IntT) [(Var (Short «k»)); (Lit (IntLit (-1)))])])));
            («odd», «k»,
              (If
                (App (Test Equal IntT) [(Var (Short «k»)); (Lit (IntLit 0))])
                (Con (SOME (Short «False»)) [])
                (App Opapp
                  [
                    (Var (Short «even»));
                    (App (Arith Add IntT) [(Var (Short «k»)); (Lit (IntLit (-1)))])])))])]
      [
        (Dletrec NoLocs
          [(«parity»,«n»,(App Opapp [(Var (Short «even»)); (Var (Short «n»))]))])]) -/
theorem test_closed_mutually_recursive_group :
    comp
        (Dletrec NoLocs
          [
            ((mlit "parity"), (mlit "n"),
              (Letrec
                [
                  ((mlit "even"), (mlit "k"),
                    (If
                      (App (Test ast.Equal IntT) [(Var (Short (mlit "k"))), (Lit (IntLit 0))])
                      (Con (some (Short (mlit "True"))) [])
                      (App Opapp
                        [
                          (Var (Short (mlit "odd"))),
                          (App (Arith ast.Add IntT) [(Var (Short (mlit "k"))), (Lit (IntLit (-1)))])]))),
                  ((mlit "odd"), (mlit "k"),
                    (If
                      (App (Test ast.Equal IntT) [(Var (Short (mlit "k"))), (Lit (IntLit 0))])
                      (Con (some (Short (mlit "False"))) [])
                      (App Opapp
                        [
                          (Var (Short (mlit "even"))),
                          (App (Arith ast.Add IntT) [(Var (Short (mlit "k"))), (Lit (IntLit (-1)))])])))]
                (App Opapp [(Var (Short (mlit "even"))), (Var (Short (mlit "n")))])))])
      =
        (Dlocal
          [
            (Dletrec NoLocs
              [
                ((mlit "even"), (mlit "k"),
                  (If
                    (App (Test ast.Equal IntT) [(Var (Short (mlit "k"))), (Lit (IntLit 0))])
                    (Con (some (Short (mlit "True"))) [])
                    (App Opapp
                      [
                        (Var (Short (mlit "odd"))),
                        (App (Arith ast.Add IntT) [(Var (Short (mlit "k"))), (Lit (IntLit (-1)))])]))),
                ((mlit "odd"), (mlit "k"),
                  (If
                    (App (Test ast.Equal IntT) [(Var (Short (mlit "k"))), (Lit (IntLit 0))])
                    (Con (some (Short (mlit "False"))) [])
                    (App Opapp
                      [
                        (Var (Short (mlit "even"))),
                        (App (Arith ast.Add IntT) [(Var (Short (mlit "k"))), (Lit (IntLit (-1)))])])))])]
          [
            (Dletrec NoLocs
              [((mlit "parity"),(mlit "n"),(App Opapp [(Var (Short (mlit "even"))), (Var (Short (mlit "n")))]))])]) := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dletrec NoLocs
      [
        («run», «n»,
          (Letrec
            [
              («loop», «k»,
                (If
                  (App (Test Equal IntT) [(Var (Short «k»)); (Lit (IntLit 0))])
                  (Var (Short «n»))
                  (App Opapp
                    [
                      (Var (Short «loop»));
                      (App (Arith Add IntT) [(Var (Short «k»)); (Lit (IntLit (-1)))])])))]
            (App Opapp [(Var (Short «loop»)); (Lit (IntLit 3))])))])
  =
    (Dletrec NoLocs
      [
        («run», «n»,
          (Letrec
            [
              («loop», «k»,
                (If
                  (App (Test Equal IntT) [(Var (Short «k»)); (Lit (IntLit 0))])
                  (Var (Short «n»))
                  (App Opapp
                    [
                      (Var (Short «loop»));
                      (App (Arith Add IntT) [(Var (Short «k»)); (Lit (IntLit (-1)))])])))]
            (App Opapp [(Var (Short «loop»)); (Lit (IntLit 3))])))]) -/
theorem test_recursive_self_reference_with_outer_capture :
    comp
        (Dletrec NoLocs
          [
            ((mlit "run"), (mlit "n"),
              (Letrec
                [
                  ((mlit "loop"), (mlit "k"),
                    (If
                      (App (Test ast.Equal IntT) [(Var (Short (mlit "k"))), (Lit (IntLit 0))])
                      (Var (Short (mlit "n")))
                      (App Opapp
                        [
                          (Var (Short (mlit "loop"))),
                          (App (Arith ast.Add IntT) [(Var (Short (mlit "k"))), (Lit (IntLit (-1)))])])))]
                (App Opapp [(Var (Short (mlit "loop"))), (Lit (IntLit 3))])))])
      =
        (Dletrec NoLocs
          [
            ((mlit "run"), (mlit "n"),
              (Letrec
                [
                  ((mlit "loop"), (mlit "k"),
                    (If
                      (App (Test ast.Equal IntT) [(Var (Short (mlit "k"))), (Lit (IntLit 0))])
                      (Var (Short (mlit "n")))
                      (App Opapp
                        [
                          (Var (Short (mlit "loop"))),
                          (App (Arith ast.Add IntT) [(Var (Short (mlit "k"))), (Lit (IntLit (-1)))])])))]
                (App Opapp [(Var (Short (mlit "loop"))), (Lit (IntLit 3))])))]) := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dletrec NoLocs
      [
        («foo», «n»,
          (Letrec
            [(«h1»,«m»,(App (Arith Add IntT) [(Var (Short «m»)); (Lit (IntLit 1))]))]
            (Letrec
              [(«h1»,«m»,(App (Arith Add IntT) [(Var (Short «n»)); (Var (Short «m»))]))]
              (Letrec
                [(«h2»,«k»,(App Opapp [(Var (Short «h1»)); (Var (Short «k»))]))]
                (App Opapp [(Var (Short «h2»)); (Var (Short «n»))])))))])
  =
    (Dlocal
      [
        (Dletrec NoLocs
          [(«h1»,«m»,(App (Arith Add IntT) [(Var (Short «m»)); (Lit (IntLit 1))]))])]
      [
        (Dletrec NoLocs
          [
            («foo», «n»,
              (Letrec
                [
                  («h1», «m»,
                    (App (Arith Add IntT) [(Var (Short «n»)); (Var (Short «m»))]))]
                (Letrec
                  [(«h2»,«k»,(App Opapp [(Var (Short «h1»)); (Var (Short «k»))]))]
                  (App Opapp [(Var (Short «h2»)); (Var (Short «n»))]))))])]) -/
theorem test_shadowed_lifted_dependency_is_not_closedish :
    comp
        (Dletrec NoLocs
          [
            ((mlit "foo"), (mlit "n"),
              (Letrec
                [((mlit "h1"),(mlit "m"),(App (Arith ast.Add IntT) [(Var (Short (mlit "m"))), (Lit (IntLit 1))]))]
                (Letrec
                  [((mlit "h1"),(mlit "m"),(App (Arith ast.Add IntT) [(Var (Short (mlit "n"))), (Var (Short (mlit "m")))]))]
                  (Letrec
                    [((mlit "h2"),(mlit "k"),(App Opapp [(Var (Short (mlit "h1"))), (Var (Short (mlit "k")))]))]
                    (App Opapp [(Var (Short (mlit "h2"))), (Var (Short (mlit "n")))])))))])
      =
        (Dlocal
          [
            (Dletrec NoLocs
              [((mlit "h1"),(mlit "m"),(App (Arith ast.Add IntT) [(Var (Short (mlit "m"))), (Lit (IntLit 1))]))])]
          [
            (Dletrec NoLocs
              [
                ((mlit "foo"), (mlit "n"),
                  (Letrec
                    [
                      ((mlit "h1"), (mlit "m"),
                        (App (Arith ast.Add IntT) [(Var (Short (mlit "n"))), (Var (Short (mlit "m")))]))]
                    (Letrec
                      [((mlit "h2"),(mlit "k"),(App Opapp [(Var (Short (mlit "h1"))), (Var (Short (mlit "k")))]))]
                      (App Opapp [(Var (Short (mlit "h2"))), (Var (Short (mlit "n")))]))))])]) := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dletrec NoLocs
      [
        («foo», «n»,
          (Let (SOME «unused») (Lit (IntLit 1))
            (Letrec
              [
                («bar», «m»,
                  (App Opapp
                    [
                      (Var (Long «Library» (Long «Inner» (Short «helper»))));
                      (Var (Short «m»))]))]
              (App Opapp [(Var (Short «bar»)); (Var (Short «n»))]))))])
  =
    (Dlocal
      [
        (Dletrec NoLocs
          [
            («bar», «m»,
              (App Opapp
                [
                  (Var (Long «Library» (Long «Inner» (Short «helper»))));
                  (Var (Short «m»))]))])]
      [
        (Dletrec NoLocs
          [
            («foo», «n»,
              (Let (SOME «unused») (Lit (IntLit 1))
                (App Opapp [(Var (Short «bar»)); (Var (Short «n»))])))])]) -/
theorem test_closedish_qualified_dependency :
    comp
        (Dletrec NoLocs
          [
            ((mlit "foo"), (mlit "n"),
              (Let (some (mlit "unused")) (Lit (IntLit 1))
                (Letrec
                  [
                    ((mlit "bar"), (mlit "m"),
                      (App Opapp
                        [
                          (Var (Long (mlit "Library") (Long (mlit "Inner") (Short (mlit "helper"))))),
                          (Var (Short (mlit "m")))]))]
                  (App Opapp [(Var (Short (mlit "bar"))), (Var (Short (mlit "n")))]))))])
      =
        (Dlocal
          [
            (Dletrec NoLocs
              [
                ((mlit "bar"), (mlit "m"),
                  (App Opapp
                    [
                      (Var (Long (mlit "Library") (Long (mlit "Inner") (Short (mlit "helper"))))),
                      (Var (Short (mlit "m")))]))])]
          [
            (Dletrec NoLocs
              [
                ((mlit "foo"), (mlit "n"),
                  (Let (some (mlit "unused")) (Lit (IntLit 1))
                    (App Opapp [(Var (Short (mlit "bar"))), (Var (Short (mlit "n")))])))])]) := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dlet NoLocs (Pvar «match_capture»)
      (Fun «n»
        (Mat (Var (Short «n»))
          [
            (
              (Pas
                (Pcon NONE [(Pvar «x»); (Pref (Ptannot (Pvar «y») (Atvar «a»)))])
                «whole»),
              (Let (SOME «f»)
                (Fun «z»
                  (Con NONE
                    [
                      (Var (Short «x»));
                      (Var (Short «y»));
                      (Var (Short «z»));
                      (Lit (StrLit «inside pattern capture»))]))
                (App Opapp [(Var (Short «f»)); (Var (Short «x»))])))])))
  =
    (Dlocal
      [
        (Dlet NoLocs (Pvar «constant_») (Lit (StrLit «inside pattern capture»)))]
      [
        (Dlet NoLocs (Pvar «match_capture»)
          (Fun «n»
            (Mat (Var (Short «n»))
              [
                (
                  (Pas
                    (Pcon NONE [(Pvar «x»); (Pref (Ptannot (Pvar «y») (Atvar «a»)))])
                    «whole»),
                  (Let (SOME «f»)
                    (Fun «z»
                      (Con NONE
                        [
                          (Var (Short «x»));
                          (Var (Short «y»));
                          (Var (Short «z»));
                          (Var (Short «constant_»))]))
                    (App Opapp [(Var (Short «f»)); (Var (Short «x»))])))])))]) -/
theorem test_alias_reference_and_typed_pattern_capture :
    comp
        (Dlet NoLocs (Pvar (mlit "match_capture"))
          (Fun (mlit "n")
            (Mat (Var (Short (mlit "n")))
              [
                (
                  (Pas
                    (Pcon none [(Pvar (mlit "x")), (Pref (Ptannot (Pvar (mlit "y")) (Atvar (mlit "a"))))])
                    (mlit "whole")),
                  (Let (some (mlit "f"))
                    (Fun (mlit "z")
                      (Con none
                        [
                          (Var (Short (mlit "x"))),
                          (Var (Short (mlit "y"))),
                          (Var (Short (mlit "z"))),
                          (Lit (StrLit (mlit "inside pattern capture")))]))
                    (App Opapp [(Var (Short (mlit "f"))), (Var (Short (mlit "x")))])))])))
      =
        (Dlocal
          [
            (Dlet NoLocs (Pvar (mlit "constant_")) (Lit (StrLit (mlit "inside pattern capture"))))]
          [
            (Dlet NoLocs (Pvar (mlit "match_capture"))
              (Fun (mlit "n")
                (Mat (Var (Short (mlit "n")))
                  [
                    (
                      (Pas
                        (Pcon none [(Pvar (mlit "x")), (Pref (Ptannot (Pvar (mlit "y")) (Atvar (mlit "a"))))])
                        (mlit "whole")),
                      (Let (some (mlit "f"))
                        (Fun (mlit "z")
                          (Con none
                            [
                              (Var (Short (mlit "x"))),
                              (Var (Short (mlit "y"))),
                              (Var (Short (mlit "z"))),
                              (Var (Short (mlit "constant_")))]))
                        (App Opapp [(Var (Short (mlit "f"))), (Var (Short (mlit "x")))])))])))]) := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dlet NoLocs (Pvar «catch»)
      (Fun «err»
        (Handle (Raise (Var (Short «err»)))
          [
            ((Pcon (SOME (Short «E»)) [(Pvar «message»)]) ,
              (App Opapp
                [
                  (Fun «x» (Con NONE [(Var (Short «message»)); (Var (Short «x»))]));
                  (Lit (StrLit «handler argument»))]))])))
  =
    (Dlocal
      [
        (Dlet NoLocs (Pvar «constant_») (Lit (StrLit «handler argument»)))]
      [
        (Dlet NoLocs (Pvar «catch»)
          (Fun «err»
            (Handle (Raise (Var (Short «err»)))
              [
                ((Pcon (SOME (Short «E»)) [(Pvar «message»)]) ,
                  (App Opapp
                    [
                      (Fun «x» (Con NONE [(Var (Short «message»)); (Var (Short «x»))]));
                      (Var (Short «constant_»))]))])))]) -/
theorem test_exception_handler_binding_is_a_capture :
    comp
        (Dlet NoLocs (Pvar (mlit "catch"))
          (Fun (mlit "err")
            (Handle (Raise (Var (Short (mlit "err"))))
              [
                ((Pcon (some (Short (mlit "E"))) [(Pvar (mlit "message"))]) ,
                  (App Opapp
                    [
                      (Fun (mlit "x") (Con none [(Var (Short (mlit "message"))), (Var (Short (mlit "x")))])),
                      (Lit (StrLit (mlit "handler argument")))]))])))
      =
        (Dlocal
          [
            (Dlet NoLocs (Pvar (mlit "constant_")) (Lit (StrLit (mlit "handler argument"))))]
          [
            (Dlet NoLocs (Pvar (mlit "catch"))
              (Fun (mlit "err")
                (Handle (Raise (Var (Short (mlit "err"))))
                  [
                    ((Pcon (some (Short (mlit "E"))) [(Pvar (mlit "message"))]) ,
                      (App Opapp
                        [
                          (Fun (mlit "x") (Con none [(Var (Short (mlit "message"))), (Var (Short (mlit "x")))])),
                          (Var (Short (mlit "constant_")))]))])))]) := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dlet NoLocs (Pvar «eq_scope»)
      (Fun «n»
        (Fun «m»
          (Let NONE
            (App Equality
              [
                (Con NONE
                  [
                    (Lit (StrLit «left»));
                    (Con NONE [(Lit (IntLit 1208925819614629174706176))])]);
                (Con NONE
                  [
                    (Lit (StrLit «right»));
                    (Con NONE [(Lit (IntLit 1208925819614629174706176))])])])
            (Lit (StrLit «outside equality»))))))
  =
    (Dlocal
      [
        (Dlet NoLocs (Pvar «constant_») (Lit (StrLit «outside equality»)))]
      [
        (Dlet NoLocs (Pvar «eq_scope»)
          (Fun «n»
            (Fun «m»
              (Let NONE
                (App Equality
                  [
                    (Con NONE
                      [
                        (Lit (StrLit «left»));
                        (Con NONE [(Lit (IntLit 1208925819614629174706176))])]);
                    (Con NONE
                      [
                        (Lit (StrLit «right»));
                        (Con NONE [(Lit (IntLit 1208925819614629174706176))])])])
                (Var (Short «constant_»))))))]) -/
theorem test_equality_barrier_is_local_and_transitive :
    comp
        (Dlet NoLocs (Pvar (mlit "eq_scope"))
          (Fun (mlit "n")
            (Fun (mlit "m")
              (Let none
                (App Equality
                  [
                    (Con none
                      [
                        (Lit (StrLit (mlit "left"))),
                        (Con none [(Lit (IntLit 1208925819614629174706176))])]),
                    (Con none
                      [
                        (Lit (StrLit (mlit "right"))),
                        (Con none [(Lit (IntLit 1208925819614629174706176))])])])
                (Lit (StrLit (mlit "outside equality")))))))
      =
        (Dlocal
          [
            (Dlet NoLocs (Pvar (mlit "constant_")) (Lit (StrLit (mlit "outside equality"))))]
          [
            (Dlet NoLocs (Pvar (mlit "eq_scope"))
              (Fun (mlit "n")
                (Fun (mlit "m")
                  (Let none
                    (App Equality
                      [
                        (Con none
                          [
                            (Lit (StrLit (mlit "left"))),
                            (Con none [(Lit (IntLit 1208925819614629174706176))])]),
                        (Con none
                          [
                            (Lit (StrLit (mlit "right"))),
                            (Con none [(Lit (IntLit 1208925819614629174706176))])])])
                    (Var (Short (mlit "constant_")))))))]) := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dlet NoLocs (Pvar «allocate»)
      (Fun «n»
        (Let (SOME «r»)
          (App Opref
            [
              (Con NONE
                [
                  (Lit (StrLit «reference payload»));
                  (Lit (IntLit 1208925819614629174706176))])])
          (Con NONE [(Var (Short «r»)); (Var (Short «n»))]))))
  =
    (Dlocal
      [
        (Dlet NoLocs (Pvar «constant_»)
          (Con NONE
            [
              (Lit (StrLit «reference payload»));
              (Lit (IntLit 1208925819614629174706176))]))]
      [
        (Dlet NoLocs (Pvar «allocate»)
          (Fun «n»
            (Let (SOME «r»)
              (App Opref [(Var (Short «constant_»))])
              (Con NONE [(Var (Short «r»)); (Var (Short «n»))]))))]) -/
theorem test_reference_allocation_stays_per_call :
    comp
        (Dlet NoLocs (Pvar (mlit "allocate"))
          (Fun (mlit "n")
            (Let (some (mlit "r"))
              (App Opref
                [
                  (Con none
                    [
                      (Lit (StrLit (mlit "reference payload"))),
                      (Lit (IntLit 1208925819614629174706176))])])
              (Con none [(Var (Short (mlit "r"))), (Var (Short (mlit "n")))]))))
      =
        (Dlocal
          [
            (Dlet NoLocs (Pvar (mlit "constant_"))
              (Con none
                [
                  (Lit (StrLit (mlit "reference payload"))),
                  (Lit (IntLit 1208925819614629174706176))]))]
          [
            (Dlet NoLocs (Pvar (mlit "allocate"))
              (Fun (mlit "n")
                (Let (some (mlit "r"))
                  (App Opref [(Var (Short (mlit "constant_")))])
                  (Con none [(Var (Short (mlit "r"))), (Var (Short (mlit "n")))]))))]) := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dlet NoLocs (Pvar «branch_helpers»)
      (Fun «flag»
        (If (Var (Short «flag»))
          (App Opapp
            [
              (Fun «x»
                (App (Arith Add IntT) [(Var (Short «x»)); (Lit (IntLit 1))]));
              (Lit (IntLit 10))])
          (App Opapp
            [
              (Fun «y»
                (App (Arith Add IntT) [(Var (Short «y»)); (Lit (IntLit 2))]));
              (Lit (IntLit 20))]))))
  =
    (Dlocal
      [
        (Dlet NoLocs (Pvar «constant_»)
          (Fun «x»
            (App (Arith Add IntT) [(Var (Short «x»)); (Lit (IntLit 1))])));
        (Dlet NoLocs (Pvar «constant__»)
          (Fun «y»
            (App (Arith Add IntT) [(Var (Short «y»)); (Lit (IntLit 2))])))]
      [
        (Dlet NoLocs (Pvar «branch_helpers»)
          (Fun «flag»
            (If (Var (Short «flag»))
              (App Opapp [(Var (Short «constant_»)); (Lit (IntLit 10))])
              (App Opapp [(Var (Short «constant__»)); (Lit (IntLit 20))]))))]) -/
theorem test_anonymous_helpers_in_alternative_branches :
    comp
        (Dlet NoLocs (Pvar (mlit "branch_helpers"))
          (Fun (mlit "flag")
            (If (Var (Short (mlit "flag")))
              (App Opapp
                [
                  (Fun (mlit "x")
                    (App (Arith ast.Add IntT) [(Var (Short (mlit "x"))), (Lit (IntLit 1))])),
                  (Lit (IntLit 10))])
              (App Opapp
                [
                  (Fun (mlit "y")
                    (App (Arith ast.Add IntT) [(Var (Short (mlit "y"))), (Lit (IntLit 2))])),
                  (Lit (IntLit 20))]))))
      =
        (Dlocal
          [
            (Dlet NoLocs (Pvar (mlit "constant_"))
              (Fun (mlit "x")
                (App (Arith ast.Add IntT) [(Var (Short (mlit "x"))), (Lit (IntLit 1))]))),
            (Dlet NoLocs (Pvar (mlit "constant__"))
              (Fun (mlit "y")
                (App (Arith ast.Add IntT) [(Var (Short (mlit "y"))), (Lit (IntLit 2))])))]
          [
            (Dlet NoLocs (Pvar (mlit "branch_helpers"))
              (Fun (mlit "flag")
                (If (Var (Short (mlit "flag")))
                  (App Opapp [(Var (Short (mlit "constant_"))), (Lit (IntLit 10))])
                  (App Opapp [(Var (Short (mlit "constant__"))), (Lit (IntLit 20))]))))]) := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dlet NoLocs (Pvar «hygiene»)
      (Fun «constant_»
        (Con NONE [(Lit (IntLit 11)); (Lit (IntLit 12))])))
  =
    (Dlocal
      [
        (Dlet NoLocs (Pvar «constant___________»)
          (Con NONE [(Lit (IntLit 11)); (Lit (IntLit 12))]))]
      [
        (Dlet NoLocs (Pvar «hygiene»)
          (Fun «constant_» (Var (Short «constant___________»))))]) -/
theorem test_freshness_against_unused_function_parameter :
    comp
        (Dlet NoLocs (Pvar (mlit "hygiene"))
          (Fun (mlit "constant_")
            (Con none [(Lit (IntLit 11)), (Lit (IntLit 12))])))
      =
        (Dlocal
          [
            (Dlet NoLocs (Pvar (mlit "constant___________"))
              (Con none [(Lit (IntLit 11)), (Lit (IntLit 12))]))]
          [
            (Dlet NoLocs (Pvar (mlit "hygiene"))
              (Fun (mlit "constant_") (Var (Short (mlit "constant___________")))))]) := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dlet NoLocs (Pvar «hygiene_let»)
      (Fun «n»
        (Let (SOME «constant_») (Lit (IntLit 7))
          (Let (SOME «unused») (Lit (IntLit 9))
            (Con NONE
              [(Var (Short «n»)); (Con NONE [(Lit (IntLit 11)); (Lit (IntLit 12))])])))))
  =
    (Dlocal
      [
        (Dlet NoLocs (Pvar «constant___________»)
          (Con NONE [(Lit (IntLit 11)); (Lit (IntLit 12))]))]
      [
        (Dlet NoLocs (Pvar «hygiene_let»)
          (Fun «n»
            (Let (SOME «constant_») (Lit (IntLit 7))
              (Let (SOME «unused») (Lit (IntLit 9))
                (Con NONE
                  [(Var (Short «n»)); (Var (Short «constant___________»))])))))]) -/
theorem test_freshness_against_unused_nested_let_binder :
    comp
        (Dlet NoLocs (Pvar (mlit "hygiene_let"))
          (Fun (mlit "n")
            (Let (some (mlit "constant_")) (Lit (IntLit 7))
              (Let (some (mlit "unused")) (Lit (IntLit 9))
                (Con none
                  [(Var (Short (mlit "n"))), (Con none [(Lit (IntLit 11)), (Lit (IntLit 12))])])))))
      =
        (Dlocal
          [
            (Dlet NoLocs (Pvar (mlit "constant___________"))
              (Con none [(Lit (IntLit 11)), (Lit (IntLit 12))]))]
          [
            (Dlet NoLocs (Pvar (mlit "hygiene_let"))
              (Fun (mlit "n")
                (Let (some (mlit "constant_")) (Lit (IntLit 7))
                  (Let (some (mlit "unused")) (Lit (IntLit 9))
                    (Con none
                      [(Var (Short (mlit "n"))), (Var (Short (mlit "constant___________")))])))))]) := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dlet NoLocs (Pvar «hygiene_match»)
      (Fun «n»
        (Mat (Var (Short «n»))
          [
            (
              (Pas (Pcon NONE [(Pvar «x»); (Pvar «y»)]) «constant_»),
              (Con NONE
                [(Var (Short «x»)); (Con NONE [(Lit (IntLit 11)); (Lit (IntLit 12))])]))])))
  =
    (Dlocal
      [
        (Dlet NoLocs (Pvar «constant___________»)
          (Con NONE [(Lit (IntLit 11)); (Lit (IntLit 12))]))]
      [
        (Dlet NoLocs (Pvar «hygiene_match»)
          (Fun «n»
            (Mat (Var (Short «n»))
              [
                (
                  (Pas (Pcon NONE [(Pvar «x»); (Pvar «y»)]) «constant_»),
                  (Con NONE
                    [(Var (Short «x»)); (Var (Short «constant___________»))]))])))]) -/
theorem test_freshness_against_unused_pattern_alias :
    comp
        (Dlet NoLocs (Pvar (mlit "hygiene_match"))
          (Fun (mlit "n")
            (Mat (Var (Short (mlit "n")))
              [
                (
                  (Pas (Pcon none [(Pvar (mlit "x")), (Pvar (mlit "y"))]) (mlit "constant_")),
                  (Con none
                    [(Var (Short (mlit "x"))), (Con none [(Lit (IntLit 11)), (Lit (IntLit 12))])]))])))
      =
        (Dlocal
          [
            (Dlet NoLocs (Pvar (mlit "constant___________"))
              (Con none [(Lit (IntLit 11)), (Lit (IntLit 12))]))]
          [
            (Dlet NoLocs (Pvar (mlit "hygiene_match"))
              (Fun (mlit "n")
                (Mat (Var (Short (mlit "n")))
                  [
                    (
                      (Pas (Pcon none [(Pvar (mlit "x")), (Pvar (mlit "y"))]) (mlit "constant_")),
                      (Con none
                        [(Var (Short (mlit "x"))), (Var (Short (mlit "constant___________")))]))])))]) := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dlet NoLocs (Pas (Pvar «result») «constant_»)
      (Fun «n» (Con NONE [(Lit (IntLit 11)); (Lit (IntLit 12))])))
  =
    (Dlocal
      [
        (Dlet NoLocs (Pvar «constant___________»)
          (Con NONE [(Lit (IntLit 11)); (Lit (IntLit 12))]))]
      [
        (Dlet NoLocs (Pas (Pvar «result») «constant_»)
          (Fun «n» (Var (Short «constant___________»))))]) -/
theorem test_freshness_against_top_level_pattern_alias :
    comp
        (Dlet NoLocs (Pas (Pvar (mlit "result")) (mlit "constant_"))
          (Fun (mlit "n") (Con none [(Lit (IntLit 11)), (Lit (IntLit 12))])))
      =
        (Dlocal
          [
            (Dlet NoLocs (Pvar (mlit "constant___________"))
              (Con none [(Lit (IntLit 11)), (Lit (IntLit 12))]))]
          [
            (Dlet NoLocs (Pas (Pvar (mlit "result")) (mlit "constant_"))
              (Fun (mlit "n") (Var (Short (mlit "constant___________")))))]) := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dlet NoLocs (Pvar «hygiene_handler»)
      (Fun «err»
        (Handle (Raise (Var (Short «err»)))
          [
            (
              (Pcon (SOME (Short «E»)) [(Pvar «constant_»)]),
              (Con NONE [(Lit (IntLit 11)); (Lit (IntLit 12))]))])))
  =
    (Dlocal
      [
        (Dlet NoLocs (Pvar «constant___________»)
          (Con NONE [(Lit (IntLit 11)); (Lit (IntLit 12))]))]
      [
        (Dlet NoLocs (Pvar «hygiene_handler»)
          (Fun «err»
            (Handle (Raise (Var (Short «err»)))
              [
                (
                  (Pcon (SOME (Short «E»)) [(Pvar «constant_»)]),
                  (Var (Short «constant___________»)))])))]) -/
theorem test_freshness_against_unused_exception_payload :
    comp
        (Dlet NoLocs (Pvar (mlit "hygiene_handler"))
          (Fun (mlit "err")
            (Handle (Raise (Var (Short (mlit "err"))))
              [
                (
                  (Pcon (some (Short (mlit "E"))) [(Pvar (mlit "constant_"))]),
                  (Con none [(Lit (IntLit 11)), (Lit (IntLit 12))]))])))
      =
        (Dlocal
          [
            (Dlet NoLocs (Pvar (mlit "constant___________"))
              (Con none [(Lit (IntLit 11)), (Lit (IntLit 12))]))]
          [
            (Dlet NoLocs (Pvar (mlit "hygiene_handler"))
              (Fun (mlit "err")
                (Handle (Raise (Var (Short (mlit "err"))))
                  [
                    (
                      (Pcon (some (Short (mlit "E"))) [(Pvar (mlit "constant_"))]),
                      (Var (Short (mlit "constant___________"))))])))]) := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dlet NoLocs (Pvar «reserved»)
      (Fun «n»
        (Let (SOME «constant___») (Var (Short «n»))
          (Con NONE
            [
              (Var (Short «constant___»));
              (Con NONE [(Lit (IntLit 11)); (Lit (IntLit 12))])]))))
  =
    (Dlocal
      [
        (Dlet NoLocs (Pvar «constant_____________»)
          (Con NONE [(Lit (IntLit 11)); (Lit (IntLit 12))]))]
      [
        (Dlet NoLocs (Pvar «reserved»)
          (Fun «n»
            (Let (SOME «constant___») (Var (Short «n»))
              (Con NONE
                [(Var (Short «constant___»)); (Var (Short «constant_____________»))]))))]) -/
theorem test_freshness_beyond_existing_prefixed_variable :
    comp
        (Dlet NoLocs (Pvar (mlit "reserved"))
          (Fun (mlit "n")
            (Let (some (mlit "constant___")) (Var (Short (mlit "n")))
              (Con none
                [
                  (Var (Short (mlit "constant___"))),
                  (Con none [(Lit (IntLit 11)), (Lit (IntLit 12))])]))))
      =
        (Dlocal
          [
            (Dlet NoLocs (Pvar (mlit "constant_____________"))
              (Con none [(Lit (IntLit 11)), (Lit (IntLit 12))]))]
          [
            (Dlet NoLocs (Pvar (mlit "reserved"))
              (Fun (mlit "n")
                (Let (some (mlit "constant___")) (Var (Short (mlit "n")))
                  (Con none
                    [(Var (Short (mlit "constant___"))), (Var (Short (mlit "constant_____________")))]))))]) := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dlet NoLocs (Pvar «qualified»)
      (Fun «n»
        (Con NONE
          [
            (Var (Long «M» (Short «constant_»)));
            (Con NONE [(Lit (IntLit 11)); (Lit (IntLit 12))])])))
  =
    (Dlocal
      [
        (Dlet NoLocs (Pvar «constant_»)
          (Con NONE [(Lit (IntLit 11)); (Lit (IntLit 12))]))]
      [
        (Dlet NoLocs (Pvar «qualified»)
          (Fun «n»
            (Con NONE
              [(Var (Long «M» (Short «constant_»))); (Var (Short «constant_»))])))]) -/
theorem test_qualified_name_does_not_capture_generated_short_name :
    comp
        (Dlet NoLocs (Pvar (mlit "qualified"))
          (Fun (mlit "n")
            (Con none
              [
                (Var (Long (mlit "M") (Short (mlit "constant_")))),
                (Con none [(Lit (IntLit 11)), (Lit (IntLit 12))])])))
      =
        (Dlocal
          [
            (Dlet NoLocs (Pvar (mlit "constant_"))
              (Con none [(Lit (IntLit 11)), (Lit (IntLit 12))]))]
          [
            (Dlet NoLocs (Pvar (mlit "qualified"))
              (Fun (mlit "n")
                (Con none
                  [(Var (Long (mlit "M") (Short (mlit "constant_")))), (Var (Short (mlit "constant_")))])))]) := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dletrec NoLocs
      [
        («first»,«x»,(Con NONE [(Var (Short «x»)); (Lit (StrLit «first body»))]));
        («second»,«y»,(Con NONE [(Var (Short «y»)); (Lit (StrLit «second body»))]))])
  =
    (Dlocal
      [
        (Dlet NoLocs (Pvar «constant_») (Lit (StrLit «first body»)));
        (Dlet NoLocs (Pvar «constant__») (Lit (StrLit «second body»)))]
      [
        (Dletrec NoLocs
          [
            («first»,«x»,(Con NONE [(Var (Short «x»)); (Var (Short «constant_»))]));
            («second»,«y»,(Con NONE [(Var (Short «y»)); (Var (Short «constant__»))]))])]) -/
theorem test_one_fresh_supply_across_declaration_recgroup :
    comp
        (Dletrec NoLocs
          [
            ((mlit "first"),(mlit "x"),(Con none [(Var (Short (mlit "x"))), (Lit (StrLit (mlit "first body")))])),
            ((mlit "second"),(mlit "y"),(Con none [(Var (Short (mlit "y"))), (Lit (StrLit (mlit "second body")))]))])
      =
        (Dlocal
          [
            (Dlet NoLocs (Pvar (mlit "constant_")) (Lit (StrLit (mlit "first body")))),
            (Dlet NoLocs (Pvar (mlit "constant__")) (Lit (StrLit (mlit "second body"))))]
          [
            (Dletrec NoLocs
              [
                ((mlit "first"),(mlit "x"),(Con none [(Var (Short (mlit "x"))), (Var (Short (mlit "constant_")))])),
                ((mlit "second"),(mlit "y"),(Con none [(Var (Short (mlit "y"))), (Var (Short (mlit "constant__")))]))])]) := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dmod «M»
      [
        (Dlocal
          [
            (Dlet NoLocs (Pvar «hidden»)
              (Fun «x» (Lit (StrLit «private constant»))))]
          [
            (Dlet NoLocs (Pvar «visible»)
              (Fun «y» (Lit (StrLit «exported constant»))))])])
  =
    (Dmod «M»
      [
        (Dlocal
          [
            (Dlocal
              [
                (Dlet NoLocs (Pvar «constant_») (Lit (StrLit «private constant»)))]
              [
                (Dlet NoLocs (Pvar «hidden»)
                  (Fun «x» (Var (Short «constant_»))))])]
          [
            (Dlocal
              [
                (Dlet NoLocs (Pvar «constant_») (Lit (StrLit «exported constant»)))]
              [
                (Dlet NoLocs (Pvar «visible»)
                  (Fun «y» (Var (Short «constant_»))))])])]) -/
theorem test_module_and_local_declaration_boundaries :
    comp
        (Dmod (mlit "M")
          [
            (Dlocal
              [
                (Dlet NoLocs (Pvar (mlit "hidden"))
                  (Fun (mlit "x") (Lit (StrLit (mlit "private constant")))))]
              [
                (Dlet NoLocs (Pvar (mlit "visible"))
                  (Fun (mlit "y") (Lit (StrLit (mlit "exported constant")))))])])
      =
        (Dmod (mlit "M")
          [
            (Dlocal
              [
                (Dlocal
                  [
                    (Dlet NoLocs (Pvar (mlit "constant_")) (Lit (StrLit (mlit "private constant"))))]
                  [
                    (Dlet NoLocs (Pvar (mlit "hidden"))
                      (Fun (mlit "x") (Var (Short (mlit "constant_")))))])]
              [
                (Dlocal
                  [
                    (Dlet NoLocs (Pvar (mlit "constant_")) (Lit (StrLit (mlit "exported constant"))))]
                  [
                    (Dlet NoLocs (Pvar (mlit "visible"))
                      (Fun (mlit "y") (Var (Short (mlit "constant_")))))])])]) := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dletrec NoLocs
      [(«foo»,«x»,
        Let (SOME «x») (Fun «y» (Var (Short «y»))) (Var (Short «x»)))])
  =
    (Dlocal
      [Dlet NoLocs (Pvar «constant_») (Fun «y» (Var (Short «y»)))]
      [Dletrec NoLocs [(«foo»,«x»,Var (Short «constant_»))]]) -/
theorem test_named_helper_avoids_enclosing_parameter :
    comp
        (Dletrec NoLocs
          [((mlit "foo"),(mlit "x"),
            Let (some (mlit "x")) (Fun (mlit "y") (Var (Short (mlit "y")))) (Var (Short (mlit "x"))))])
      =
        (Dlocal
          [Dlet NoLocs (Pvar (mlit "constant_")) (Fun (mlit "y") (Var (Short (mlit "y"))))]
          [Dletrec NoLocs [((mlit "foo"),(mlit "x"),Var (Short (mlit "constant_")))]]) := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dletrec NoLocs
      [(«foo»,«x»,
        Letrec [(«x»,«y»,Var (Short «y»))] (Var (Short «x»)))])
  =
    (Dlocal
      [Dletrec NoLocs [(«constant_»,«y»,Var (Short «y»))]]
      [Dletrec NoLocs [(«foo»,«x»,Var (Short «constant_»))]]) -/
theorem test_recursive_helper_avoids_enclosing_parameter :
    comp
        (Dletrec NoLocs
          [((mlit "foo"),(mlit "x"),
            Letrec [((mlit "x"),(mlit "y"),Var (Short (mlit "y")))] (Var (Short (mlit "x"))))])
      =
        (Dlocal
          [Dletrec NoLocs [((mlit "constant_"),(mlit "y"),Var (Short (mlit "y")))]]
          [Dletrec NoLocs [((mlit "foo"),(mlit "x"),Var (Short (mlit "constant_")))]]) := by
  simp +decide <;> rfl

/- HOL4: let prog =
    [Dlocal
      [Dletrec NoLocs
        [(«foo»,«x»,
          Let (SOME «x») (Fun «y» (Var (Short «y»))) (Var (Short «x»)))]]
      [Dlet NoLocs (Pvar «answer»)
        (App Opapp
          [App Opapp [Var (Short «foo»); Lit (IntLit 0)]; Lit (IntLit 9)])]] in
  evaluate_decs (s with clock := 5) <|v := nsEmpty; c := nsEmpty|>
    (source_lift_consts$compile_decs prog) =
    (s with clock := 3,
      Rval <|v := nsBind «answer» (Litv (IntLit 9)) nsEmpty; c := nsEmpty|>) ∧
  evaluate_decs (s with clock := 5) <|v := nsEmpty; c := nsEmpty|> prog =
    (s with clock := 3,
      Rval <|v := nsBind «answer» (Litv (IntLit 9)) nsEmpty; c := nsEmpty|>) -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem test_shadowing_helper_application {φ : Type} (s : state φ) :
    let prog :=
        [Dlocal
          [Dletrec NoLocs
            [((mlit "foo"),(mlit "x"),
              Let (some (mlit "x")) (Fun (mlit "y") (Var (Short (mlit "y")))) (Var (Short (mlit "x"))))]]
          [Dlet NoLocs (Pvar (mlit "answer"))
            (App Opapp
              [App Opapp [Var (Short (mlit "foo")), Lit (IntLit 0)], Lit (IntLit 9)])]]
    evaluate_decs { s with clock := 5 } { v := nsEmpty, c := nsEmpty }
        (source_lift_consts.compile_decs prog) =
        ({ s with clock := 3 },
          Rval { v := nsBind (mlit "answer") (Litv (IntLit 9)) nsEmpty, c := nsEmpty }) ∧
    evaluate_decs { s with clock := 5 } { v := nsEmpty, c := nsEmpty } prog =
        ({ s with clock := 3 },
          Rval { v := nsBind (mlit "answer") (Litv (IntLit 9)) nsEmpty, c := nsEmpty }) := by
  simp +decide [evaluate_decs_def,evaluate_def,find_recfun,check_exp_constructors,ALL_DISTINCT,
    REVERSE,HD,do_opapp,nsLookup,nsEmpty,nsBind,nsOptBind,nsAppend,ALOOKUP,
    build_rec_env,extend_dec_env,combine_dec_result,pmatch,alist_to_ns,
    dec_clock] <;> rfl


/- HOL4: comp
    (Dlet NoLocs (Pvar «test»)
      (Fun «z»
        (Let (SOME «foo») (Lit (IntLit 0))
          (Let (SOME «foo») (Fun «y» (Var (Short «y»)))
            (Let (SOME «foo») (Fun «y» (Lit (IntLit 1)))
              (Var (Short «foo»)))))))
  =
    (Dlocal
      [Dlet NoLocs (Pvar «constant_») (Fun «y» (Var (Short «y»)));
       Dlet NoLocs (Pvar «constant__») (Fun «y» (Lit (IntLit 1)))]
      [Dlet NoLocs (Pvar «test»)
        (Fun «z»
          (Let (SOME «foo») (Lit (IntLit 0)) (Var (Short «constant__»))))]) -/
theorem test_repeated_shadowing_reserves_original_name :
    comp
        (Dlet NoLocs (Pvar (mlit "test"))
          (Fun (mlit "z")
            (Let (some (mlit "foo")) (Lit (IntLit 0))
              (Let (some (mlit "foo")) (Fun (mlit "y") (Var (Short (mlit "y"))))
                (Let (some (mlit "foo")) (Fun (mlit "y") (Lit (IntLit 1)))
                  (Var (Short (mlit "foo"))))))))
      =
        (Dlocal
          [Dlet NoLocs (Pvar (mlit "constant_")) (Fun (mlit "y") (Var (Short (mlit "y")))),
           Dlet NoLocs (Pvar (mlit "constant__")) (Fun (mlit "y") (Lit (IntLit 1)))]
          [Dlet NoLocs (Pvar (mlit "test"))
            (Fun (mlit "z")
              (Let (some (mlit "foo")) (Lit (IntLit 0)) (Var (Short (mlit "constant__")))))]) := by
  simp +decide <;> rfl

/- HOL4: let prog =
    [Dlocal
      [Dlet NoLocs (Pvar «test»)
        (Fun «z»
          (Let (SOME «foo») (Lit (IntLit 0))
            (Let (SOME «foo») (Fun «y» (Var (Short «y»)))
              (Let (SOME «foo») (Fun «y» (Lit (IntLit 1)))
                (Var (Short «foo»))))))]
      [Dlet NoLocs (Pvar «answer»)
        (App Opapp
          [App Opapp [Var (Short «test»); Lit (IntLit 0)]; Lit (IntLit 9)])]] in
  evaluate_decs (s with clock := 5) <|v := nsEmpty; c := nsEmpty|>
    (source_lift_consts$compile_decs prog) =
    (s with clock := 3,
      Rval <|v := nsBind «answer» (Litv (IntLit 1)) nsEmpty; c := nsEmpty|>) ∧
  evaluate_decs (s with clock := 5) <|v := nsEmpty; c := nsEmpty|> prog =
    (s with clock := 3,
      Rval <|v := nsBind «answer» (Litv (IntLit 1)) nsEmpty; c := nsEmpty|>) -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem test_repeated_shadowing_helper_application {φ : Type} (s : state φ) :
    let prog :=
        [Dlocal
          [Dlet NoLocs (Pvar (mlit "test"))
            (Fun (mlit "z")
              (Let (some (mlit "foo")) (Lit (IntLit 0))
                (Let (some (mlit "foo")) (Fun (mlit "y") (Var (Short (mlit "y"))))
                  (Let (some (mlit "foo")) (Fun (mlit "y") (Lit (IntLit 1)))
                    (Var (Short (mlit "foo")))))))]
          [Dlet NoLocs (Pvar (mlit "answer"))
            (App Opapp
              [App Opapp [Var (Short (mlit "test")), Lit (IntLit 0)], Lit (IntLit 9)])]]
    evaluate_decs { s with clock := 5 } { v := nsEmpty, c := nsEmpty }
        (source_lift_consts.compile_decs prog) =
        ({ s with clock := 3 },
          Rval { v := nsBind (mlit "answer") (Litv (IntLit 1)) nsEmpty, c := nsEmpty }) ∧
    evaluate_decs { s with clock := 5 } { v := nsEmpty, c := nsEmpty } prog =
        ({ s with clock := 3 },
          Rval { v := nsBind (mlit "answer") (Litv (IntLit 1)) nsEmpty, c := nsEmpty }) := by
  simp +decide [evaluate_decs_def,evaluate_def,find_recfun,check_exp_constructors,ALL_DISTINCT,
    REVERSE,HD,do_opapp,nsLookup,nsEmpty,nsBind,nsOptBind,nsAppend,ALOOKUP,
    build_rec_env,extend_dec_env,combine_dec_result,pmatch,alist_to_ns,
    dec_clock] <;> rfl


/- HOL4: compile_dec (Dlet NoLocs (Pvar «a») (Con NONE [Lit (IntLit 1); Lit (IntLit 2)]))
  =
  Dlet NoLocs (Pvar «a») (Con NONE [Lit (IntLit 1); Lit (IntLit 2)]) -/
theorem test1 :
    compile_dec (Dlet NoLocs (Pvar (mlit "a")) (Con none [Lit (IntLit 1), Lit (IntLit 2)]))
      =
      Dlet NoLocs (Pvar (mlit "a")) (Con none [Lit (IntLit 1), Lit (IntLit 2)]) := by
  simp +decide <;> rfl

/- HOL4: compile_dec (Dlet NoLocs (Pvar «a»)
    (Fun «a» (Con NONE [Lit (IntLit 1); Lit (IntLit 2)])))
  =
  Dlocal
     [Dlet NoLocs (Pvar «constant_») (Con NONE [Lit (IntLit 1); Lit (IntLit 2)])]
     [Dlet NoLocs (Pvar «a») (Fun «a» (Var (Short «constant_»)))] -/
theorem test2 :
    compile_dec (Dlet NoLocs (Pvar (mlit "a"))
        (Fun (mlit "a") (Con none [Lit (IntLit 1), Lit (IntLit 2)])))
      =
      Dlocal
         [Dlet NoLocs (Pvar (mlit "constant_")) (Con none [Lit (IntLit 1), Lit (IntLit 2)])]
         [Dlet NoLocs (Pvar (mlit "a")) (Fun (mlit "a") (Var (Short (mlit "constant_"))))] := by
  simp +decide <;> rfl

/- HOL4: compile_dec
    (Dlet NoLocs (Pvar «a»)
      (Fun «a» (App Equality [Var (Short «a»);
                              Con NONE [Lit (IntLit 1); Lit (IntLit 2)]])))
  =
    (Dlet NoLocs (Pvar «a»)
      (Fun «a» (App Equality [Var (Short «a»);
                              Con NONE [Lit (IntLit 1); Lit (IntLit 2)]]))) -/
theorem test3 :
    compile_dec
        (Dlet NoLocs (Pvar (mlit "a"))
          (Fun (mlit "a") (App Equality [Var (Short (mlit "a")),
                                  Con none [Lit (IntLit 1), Lit (IntLit 2)]])))
      =
        (Dlet NoLocs (Pvar (mlit "a"))
          (Fun (mlit "a") (App Equality [Var (Short (mlit "a")),
                                  Con none [Lit (IntLit 1), Lit (IntLit 2)]]))) := by
  simp +decide <;> rfl

/- HOL4: compile_dec
    (Dlet NoLocs (Pvar «a»)
      (Fun «a» (App ListAppend [Var (Short «a»);
                                Con NONE [Lit (IntLit 1); Lit (IntLit 2)]])))
  =
  Dlocal
     [Dlet NoLocs (Pvar «constant_»)
        (Con NONE [Lit (IntLit 1); Lit (IntLit 2)])]
     [Dlet NoLocs (Pvar «a»)
        (Fun «a» (App ListAppend [Var (Short «a»); Var (Short «constant_»)]))] -/
theorem test4 :
    compile_dec
        (Dlet NoLocs (Pvar (mlit "a"))
          (Fun (mlit "a") (App ListAppend [Var (Short (mlit "a")),
                                    Con none [Lit (IntLit 1), Lit (IntLit 2)]])))
      =
      Dlocal
         [Dlet NoLocs (Pvar (mlit "constant_"))
            (Con none [Lit (IntLit 1), Lit (IntLit 2)])]
         [Dlet NoLocs (Pvar (mlit "a"))
            (Fun (mlit "a") (App ListAppend [Var (Short (mlit "a")), Var (Short (mlit "constant_"))]))] := by
  simp +decide <;> rfl

/- HOL4: compile_dec
    (Dlet NoLocs (Pvar «a») (Fun «a» (Fun «b» (Lit (IntLit 5)))))
  =
  Dlet NoLocs (Pvar «a») (Fun «a» (Fun «b» (Lit (IntLit 5)))) -/
theorem test5 :
    compile_dec
        (Dlet NoLocs (Pvar (mlit "a")) (Fun (mlit "a") (Fun (mlit "b") (Lit (IntLit 5)))))
      =
      Dlet NoLocs (Pvar (mlit "a")) (Fun (mlit "a") (Fun (mlit "b") (Lit (IntLit 5)))) := by
  simp +decide <;> rfl

/- HOL4: compile_dec
    (Dlet NoLocs (Pvar «a») (Fun «a» (Con NONE [Fun «b» (Lit (IntLit 5))])))
  =
  Dlocal
     [Dlet NoLocs (Pvar «constant_») (Fun «b» (Lit (IntLit 5)));
      Dlet NoLocs (Pvar «constant__») (Con NONE [Var (Short «constant_»)])]
     [Dlet NoLocs (Pvar «a») (Fun «a» (Var (Short «constant__»)))] -/
theorem test6 :
    compile_dec
        (Dlet NoLocs (Pvar (mlit "a")) (Fun (mlit "a") (Con none [Fun (mlit "b") (Lit (IntLit 5))])))
      =
      Dlocal
         [Dlet NoLocs (Pvar (mlit "constant_")) (Fun (mlit "b") (Lit (IntLit 5))),
          Dlet NoLocs (Pvar (mlit "constant__")) (Con none [Var (Short (mlit "constant_"))])]
         [Dlet NoLocs (Pvar (mlit "a")) (Fun (mlit "a") (Var (Short (mlit "constant__"))))] := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dlet NoLocs (Pvar «shl»)
      (Fun «w»
        (App (Arith (Shift Lsl) (WordT W64))
          [Var (Short «w»); Lit (Word64 3w)])))
  =
    (Dlet NoLocs (Pvar «shl»)
      (Fun «w»
        (App (Arith (Shift Lsl) (WordT W64))
          [Var (Short «w»); Lit (Word64 3w)]))) -/
theorem test_word64_shift_amount_not_lifted :
    comp
        (Dlet NoLocs (Pvar (mlit "shl"))
          (Fun (mlit "w")
            (App (Arith (Shift Lsl) (WordT W64))
              [Var (Short (mlit "w")), Lit (Word64 3)])))
      =
        (Dlet NoLocs (Pvar (mlit "shl"))
          (Fun (mlit "w")
            (App (Arith (Shift Lsl) (WordT W64))
              [Var (Short (mlit "w")), Lit (Word64 3)]))) := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dlet NoLocs (Pvar «shr»)
      (Fun «w»
        (App Opapp
          [App Opapp [Var (Long «Word64» (Short «>>»)); Var (Short «w»)];
           Lit (Word64 3w)])))
  =
    (Dlet NoLocs (Pvar «shr»)
      (Fun «w»
        (App Opapp
          [App Opapp [Var (Long «Word64» (Short «>>»)); Var (Short «w»)];
           Lit (Word64 3w)]))) -/
theorem test_word64_shift_wrapper_amount_not_lifted :
    comp
        (Dlet NoLocs (Pvar (mlit "shr"))
          (Fun (mlit "w")
            (App Opapp
              [App Opapp [Var (Long (mlit "Word64") (Short (mlit ">>"))), Var (Short (mlit "w"))],
               Lit (Word64 3)])))
      =
        (Dlet NoLocs (Pvar (mlit "shr"))
          (Fun (mlit "w")
            (App Opapp
              [App Opapp [Var (Long (mlit "Word64") (Short (mlit ">>"))), Var (Short (mlit "w"))],
               Lit (Word64 3)]))) := by
  simp +decide <;> rfl

/- HOL4: comp
    (Dlet NoLocs (Pvar «add»)
      (Fun «w»
        (App (Arith Add (WordT W64))
          [Var (Short «w»); Lit (Word64 3w)])))
  =
    (Dlocal
      [Dlet NoLocs (Pvar «constant_») (Lit (Word64 3w))]
      [Dlet NoLocs (Pvar «add»)
        (Fun «w»
          (App (Arith Add (WordT W64))
            [Var (Short «w»); Var (Short «constant_»)]))]) -/
theorem test_word64_non_shift_literal_lifted :
    comp
        (Dlet NoLocs (Pvar (mlit "add"))
          (Fun (mlit "w")
            (App (Arith ast.Add (WordT W64))
              [Var (Short (mlit "w")), Lit (Word64 3)])))
      =
        (Dlocal
          [Dlet NoLocs (Pvar (mlit "constant_")) (Lit (Word64 3))]
          [Dlet NoLocs (Pvar (mlit "add"))
            (Fun (mlit "w")
              (App (Arith ast.Add (WordT W64))
                [Var (Short (mlit "w")), Var (Short (mlit "constant_"))]))]) := by
  simp +decide <;> rfl

end source_lift_consts_test
