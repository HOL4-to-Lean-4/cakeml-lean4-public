-- Translation of CakeML `translator/other-examples/example_regexp_matcherScript.sml` (milestone 7).
import CakeML.Translator.StdPrelude
import CakeML.Aux.M7PartC.Eval
import CakeML.Characteristic.CfLetAuto
import CakeML.Translator.OtherExamples.Auxiliary.RegexpMatch

noncomputable section
open Classical
namespace example_regexp_matcher
open _root_.Aux.M7PartC
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open std_prelude regexpMatch
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β φ : Type}

/- HOL4: (∀t_'a_v. OPTION_v t_'a_v NONE = Conv (SOME (TypeStamp «None» 2 0)) []) ∧
  ∀t_'a_v a. OPTION_v t_'a_v (SOME a) = Conv (SOME (TypeStamp «Some» 2 1)) [t_'a_v a] -/
def OPTION_v (t_'a_v : α → v) : Option α → v
  | none => Conv (some (TypeStamp (mlit "None") 2 0)) []
  | some a => Conv (some (TypeStamp (mlit "Some") 2 1)) [t_'a_v a]
/- HOL4: (∀a v. OPTION_TYPE a NONE v ⇔ v = Conv (SOME (TypeStamp «None» 2 0)) []) ∧
  ∀a x_1_x2_1_ v.
    OPTION_TYPE a (SOME x_1_x2_1_) v ⇔ ∃v1_1. v = Conv (SOME (TypeStamp «Some» 2 1)) [v1_1] ∧ a x_1_x2_1_ v1_1 -/
def OPTION_TYPE (a : α → v → Prop) : Option α → v → Prop
  | none, v => v = (Conv (some (TypeStamp (mlit "None") 2 0)) [])
  | some x_1_x2_1_, v => ∃ v1_1, (v = (Conv (some (TypeStamp (mlit "Some") 2 1)) [v1_1])) ∧ (a x_1_x2_1_ v1_1)
/- HOL4: (∀t_'a_v. REGEXPMATCH_REGEXP_v t_'a_v Epsilon = Conv (SOME (TypeStamp «Epsilon» 3 0)) []) ∧
  (∀t_'a_v l. REGEXPMATCH_REGEXP_v t_'a_v (Charset l) = Conv (SOME (TypeStamp «Charset» 3 1)) [LIST_v t_'a_v l]) ∧
  (∀t_'a_v r r0.
     REGEXPMATCH_REGEXP_v t_'a_v (r + r0) =
     Conv (SOME (TypeStamp «Or» 3 2)) [REGEXPMATCH_REGEXP_v t_'a_v r; REGEXPMATCH_REGEXP_v t_'a_v r0]) ∧
  (∀t_'a_v r r0.
     REGEXPMATCH_REGEXP_v t_'a_v (r # r0) =
     Conv (SOME (TypeStamp «Then» 3 3)) [REGEXPMATCH_REGEXP_v t_'a_v r; REGEXPMATCH_REGEXP_v t_'a_v r0]) ∧
  ∀t_'a_v r.
    REGEXPMATCH_REGEXP_v t_'a_v (Repeat r) = Conv (SOME (TypeStamp «Repeat» 3 4)) [REGEXPMATCH_REGEXP_v t_'a_v r] -/
def REGEXPMATCH_REGEXP_v (t_'a_v : α → v) : regexp α → v
  | .Epsilon => Conv (some (TypeStamp (mlit "Epsilon") 3 0)) []
  | .Charset l => Conv (some (TypeStamp (mlit "Charset") 3 1)) [LIST_v t_'a_v l]
  | .Or r r0 => Conv (some (TypeStamp (mlit "Or") 3 2)) [REGEXPMATCH_REGEXP_v t_'a_v r, REGEXPMATCH_REGEXP_v t_'a_v r0]
  | .Then r r0 => Conv (some (TypeStamp (mlit "Then") 3 3)) [REGEXPMATCH_REGEXP_v t_'a_v r, REGEXPMATCH_REGEXP_v t_'a_v r0]
  | .Repeat r => Conv (some (TypeStamp (mlit "Repeat") 3 4)) [REGEXPMATCH_REGEXP_v t_'a_v r]
/- HOL4: (∀a v. REGEXPMATCH_REGEXP_TYPE a Epsilon v ⇔ v = Conv (SOME (TypeStamp «Epsilon» 3 0)) []) ∧
  (∀a x_1_x2_1_ v.
     REGEXPMATCH_REGEXP_TYPE a (Charset x_1_x2_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Charset» 3 1)) [v4_1] ∧ LIST_TYPE a x_1_x2_1_ v4_1) ∧
  (∀a x_3_x3_1_ x_2_x3_2_ v.
     REGEXPMATCH_REGEXP_TYPE a (x_3_x3_1_ + x_2_x3_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Or» 3 2)) [v3_1; v3_2] ∧ REGEXPMATCH_REGEXP_TYPE a x_3_x3_1_ v3_1 ∧
       REGEXPMATCH_REGEXP_TYPE a x_2_x3_2_ v3_2) ∧
  (∀a x_5_x4_1_ x_4_x4_2_ v.
     REGEXPMATCH_REGEXP_TYPE a (x_5_x4_1_ # x_4_x4_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Then» 3 3)) [v2_1; v2_2] ∧ REGEXPMATCH_REGEXP_TYPE a x_5_x4_1_ v2_1 ∧
       REGEXPMATCH_REGEXP_TYPE a x_4_x4_2_ v2_2) ∧
  ∀a x_6_x5_1_ v.
    REGEXPMATCH_REGEXP_TYPE a (Repeat x_6_x5_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Repeat» 3 4)) [v1_1] ∧ REGEXPMATCH_REGEXP_TYPE a x_6_x5_1_ v1_1 -/
def REGEXPMATCH_REGEXP_TYPE (a : α → v → Prop) : regexp α → v → Prop
  | .Epsilon, v => v = (Conv (some (TypeStamp (mlit "Epsilon") 3 0)) [])
  | .Charset x_1_x2_1_, v => ∃ v4_1, (v = (Conv (some (TypeStamp (mlit "Charset") 3 1)) [v4_1])) ∧ (LIST_TYPE a x_1_x2_1_ v4_1)
  | .Or x_3_x3_1_ x_2_x3_2_, v => ∃ v3_1 v3_2, (v = (Conv (some (TypeStamp (mlit "Or") 3 2)) [v3_1, v3_2])) ∧ ((REGEXPMATCH_REGEXP_TYPE a x_3_x3_1_ v3_1) ∧ (REGEXPMATCH_REGEXP_TYPE a x_2_x3_2_ v3_2))
  | .Then x_5_x4_1_ x_4_x4_2_, v => ∃ v2_1 v2_2, (v = (Conv (some (TypeStamp (mlit "Then") 3 3)) [v2_1, v2_2])) ∧ ((REGEXPMATCH_REGEXP_TYPE a x_5_x4_1_ v2_1) ∧ (REGEXPMATCH_REGEXP_TYPE a x_4_x4_2_ v2_2))
  | .Repeat x_6_x5_1_, v => ∃ v1_1, (v = (Conv (some (TypeStamp (mlit "Repeat") 3 4)) [v1_1])) ∧ (REGEXPMATCH_REGEXP_TYPE a x_6_x5_1_ v1_1)
/- HOL4: example_regexp_matcher_env =
  write_cons «Some» (1,TypeStamp «Some» 2 1) (write_cons «None» (0,TypeStamp «None» 2 0) empty_env) -/
def example_regexp_matcher_env : sem_env v :=
  write_cons (mlit "Some") (1, TypeStamp (mlit "Some") 2 1) (write_cons (mlit "None") (0, TypeStamp (mlit "None") 2 0) empty_env)
/- HOL4: member_v =
  Recclosure (merge_env example_regexp_matcher_env init_env)
    [(«member»,«v4»,
      Fun «v3»
        (Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Log Orelse (App Equality [Var (Short «v4»); Var (Short «v2»)])
               (App Opapp [App Opapp [Var (Short «member»); Var (Short «v4»)]; Var (Short «v1»)]))]))] «member» -/
def member_v : v :=
  Recclosure (merge_env example_regexp_matcher_env init_env) [((mlit "member"), (mlit "v4"), ast.Fun (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Log ast.Orelse (ast.App ast.Equality [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v2"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "member")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v1"))]))]))] (mlit "member")
/- HOL4: example_regexp_matcher_env_0 = write «member» member_v example_regexp_matcher_env -/
def example_regexp_matcher_env_0 : sem_env v :=
  write (mlit "member") member_v example_regexp_matcher_env
/- HOL4: example_regexp_matcher_env_1 =
  write_cons «Repeat» (1,TypeStamp «Repeat» 3 4)
    (write_cons «Then» (2,TypeStamp «Then» 3 3)
       (write_cons «Or» (2,TypeStamp «Or» 3 2)
          (write_cons «Charset» (1,TypeStamp «Charset» 3 1)
             (write_cons «Epsilon» (0,TypeStamp «Epsilon» 3 0) example_regexp_matcher_env_0)))) -/
def example_regexp_matcher_env_1 : sem_env v :=
  write_cons (mlit "Repeat") (1, TypeStamp (mlit "Repeat") 3 4) (write_cons (mlit "Then") (2, TypeStamp (mlit "Then") 3 3) (write_cons (mlit "Or") (2, TypeStamp (mlit "Or") 3 2) (write_cons (mlit "Charset") (1, TypeStamp (mlit "Charset") 3 1) (write_cons (mlit "Epsilon") (0, TypeStamp (mlit "Epsilon") 3 0) example_regexp_matcher_env_0))))
/- HOL4: match_v =
  Recclosure (merge_env example_regexp_matcher_env_1 init_env)
    [(«match»,«v15»,
      Fun «v16»
        (Fun «v17»
           (Mat (Con NONE [Var (Short «v16»); Var (Short «v17»)])
              [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                Mat (Var (Short «v15»))
                  [(Pcon (SOME (Short «[]»)) [],
                    Mat (Var (Short «v14»))
                      [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                       (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                        App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
                   (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
                    Mat (Var (Short «v12»))
                      [(Pcon (SOME (Short «Epsilon»)) [],
                        App Opapp
                          [App Opapp [App Opapp [Var (Short «match»); Var (Short «v11»)]; Var (Short «v14»)];
                           Var (Short «v13»)]);
                       (Pcon (SOME (Short «Charset»)) [Pvar «v5»],
                        Mat (Var (Short «v14»))
                          [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                           (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                            Log Andalso
                              (App Opapp [App Opapp [Var (Short «member»); Var (Short «v4»)]; Var (Short «v5»)])
                              (App Opapp
                                 [App Opapp [App Opapp [Var (Short «match»); Var (Short «v11»)]; Var (Short «v3»)];
                                  Con (SOME (Short «None»)) []]))]);
                       (Pcon (SOME (Short «Or»)) [Pvar «v7»; Pvar «v6»],
                        Log Orelse
                          (App Opapp
                             [App Opapp
                                [App Opapp
                                   [Var (Short «match»); Con (SOME (Short «::»)) [Var (Short «v7»); Var (Short «v11»)]];
                                 Var (Short «v14»)]; Var (Short «v13»)])
                          (App Opapp
                             [App Opapp
                                [App Opapp
                                   [Var (Short «match»); Con (SOME (Short «::»)) [Var (Short «v6»); Var (Short «v11»)]];
                                 Var (Short «v14»)]; Var (Short «v13»)]));
                       (Pcon (SOME (Short «Then»)) [Pvar «v9»; Pvar «v8»],
                        App Opapp
                          [App Opapp
                             [App Opapp
                                [Var (Short «match»);
                                 Con (SOME (Short «::»))
                                   [Var (Short «v9»); Con (SOME (Short «::»)) [Var (Short «v8»); Var (Short «v11»)]]];
                              Var (Short «v14»)]; Var (Short «v13»)]);
                       (Pcon (SOME (Short «Repeat»)) [Pvar «v10»],
                        If
                          (App Equality
                             [Var (Short «v13»);
                              Con (SOME (Short «Some»))
                                [Con (SOME (Short «::»))
                                   [Con (SOME (Short «Repeat»)) [Var (Short «v10»)]; Var (Short «v11»)]]])
                          (App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
                          (Log Orelse
                             (App Opapp
                                [App Opapp [App Opapp [Var (Short «match»); Var (Short «v11»)]; Var (Short «v14»)];
                                 Var (Short «v13»)])
                             (App Opapp
                                [App Opapp
                                   [App Opapp
                                      [Var (Short «match»);
                                       Con (SOME (Short «::»))
                                         [Var (Short «v10»);
                                          Con (SOME (Short «::»))
                                            [Con (SOME (Short «Repeat»)) [Var (Short «v10»)]; Var (Short «v11»)]]];
                                    Var (Short «v14»)];
                                 Con (SOME (Short «Some»))
                                   [Con (SOME (Short «::»))
                                      [Con (SOME (Short «Repeat»)) [Var (Short «v10»)]; Var (Short «v11»)]]])))])])])))]
    «match» -/
def match_v : v :=
  Recclosure (merge_env example_regexp_matcher_env_1 init_env) [((mlit "match"), (mlit "v15"), ast.Fun (mlit "v16") (ast.Fun (mlit "v17") (ast.Mat (ast.Con none [ast.Var (Short (mlit "v16")), ast.Var (Short (mlit "v17"))]) [(ast.Pcon none [ast.Pvar (mlit "v14"), ast.Pvar (mlit "v13")], ast.Mat (ast.Var (Short (mlit "v15"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Mat (ast.Var (Short (mlit "v14"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.App (ast.Test (ast.Compare ast.Leq) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v12"), ast.Pvar (mlit "v11")], ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon (some (Short (mlit "Epsilon"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "match")), ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v14"))], ast.Var (Short (mlit "v13"))]), (ast.Pcon (some (Short (mlit "Charset"))) [ast.Pvar (mlit "v5")], ast.Mat (ast.Var (Short (mlit "v14"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Log ast.Andalso (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "member")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v5"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "match")), ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v3"))], ast.Con (some (Short (mlit "None"))) []]))]), (ast.Pcon (some (Short (mlit "Or"))) [ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.Log ast.Orelse (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "match")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v11"))]], ast.Var (Short (mlit "v14"))], ast.Var (Short (mlit "v13"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "match")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v11"))]], ast.Var (Short (mlit "v14"))], ast.Var (Short (mlit "v13"))])), (ast.Pcon (some (Short (mlit "Then"))) [ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8")], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "match")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v9")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v11"))]]], ast.Var (Short (mlit "v14"))], ast.Var (Short (mlit "v13"))]), (ast.Pcon (some (Short (mlit "Repeat"))) [ast.Pvar (mlit "v10")], ast.If (ast.App ast.Equality [ast.Var (Short (mlit "v13")), ast.Con (some (Short (mlit "Some"))) [ast.Con (some (Short (mlit "::"))) [ast.Con (some (Short (mlit "Repeat"))) [ast.Var (Short (mlit "v10"))], ast.Var (Short (mlit "v11"))]]]) (ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]) (ast.Log ast.Orelse (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "match")), ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v14"))], ast.Var (Short (mlit "v13"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "match")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v10")), ast.Con (some (Short (mlit "::"))) [ast.Con (some (Short (mlit "Repeat"))) [ast.Var (Short (mlit "v10"))], ast.Var (Short (mlit "v11"))]]], ast.Var (Short (mlit "v14"))], ast.Con (some (Short (mlit "Some"))) [ast.Con (some (Short (mlit "::"))) [ast.Con (some (Short (mlit "Repeat"))) [ast.Var (Short (mlit "v10"))], ast.Var (Short (mlit "v11"))]]])))])])])))] (mlit "match")
/- HOL4: example_regexp_matcher_env_2 = write «match» match_v example_regexp_matcher_env_1 -/
def example_regexp_matcher_env_2 : sem_env v :=
  write (mlit "match") match_v example_regexp_matcher_env_1
/- HOL4: ∀ffi po.
    example_regexp_matcher_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def example_regexp_matcher_st (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 3, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    example_regexp_matcher_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 4; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def example_regexp_matcher_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 4, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

end example_regexp_matcher

namespace Aux.M7PartC
open HOL mlstring ast «namespace» semanticPrimitives ml_prog regexpMatch example_regexp_matcher
open ml_translator hiding Eq And
set_option maxHeartbeats 3000000
variable {α : Type}

theorem regexEq (a : α → v → Prop) (ha : EqualityType a) :
    EqualityType (REGEXPMATCH_REGEXP_TYPE a) := by
  have hl := cfLetAuto.EqualityType_LIST_TYPE a ha
  have nc : ∀ x u, REGEXPMATCH_REGEXP_TYPE a x u → no_closures u := by
    intro x
    induction x with
    | Epsilon => intro u hu; rw [REGEXPMATCH_REGEXP_TYPE] at hu; subst u; simp [no_closures]
    | Charset s => rintro _ ⟨z,rfl,hz⟩; simp [no_closures,hl.1 s z hz]
    | Or x y ix iy | Then x y ix iy =>
      rintro _ ⟨u,w,rfl,hu,hw⟩
      simp [no_closures,ix u hu,iy w hw]
    | Repeat x ix => rintro _ ⟨u,rfl,hu⟩; simp [no_closures,ix u hu]
  have both : ∀ x u y w, REGEXPMATCH_REGEXP_TYPE a x u → REGEXPMATCH_REGEXP_TYPE a y w →
      (u = w ↔ x = y) ∧ types_match u w := by
    intro x
    induction x <;> intro u y w h g <;> cases y <;>
      simp only [REGEXPMATCH_REGEXP_TYPE] at h g <;>
      (first | subst u | obtain ⟨_,rfl,hu⟩ := h | obtain ⟨_,_,rfl,hu,hv⟩ := h) <;>
      (first | subst w | obtain ⟨_,rfl,hw⟩ := g | obtain ⟨_,_,rfl,hw,hz⟩ := g) <;>
      simp [types_match,types_match_list,ctor_same_type,same_type]
    · exact ⟨hl.2.1 _ _ _ _ ⟨hu,hw⟩,hl.2.2 _ _ _ _ ⟨hu,hw⟩⟩
    all_goals
      first
      | rename_i ix iy _ _ _ _ _ _
        have h1 := ix _ _ _ hu hw
        have h2 := iy _ _ _ hv hz
        simp [h1.1,h2.1,h1.2,h2.2]
      | apply_rules
  exact ⟨nc,fun x u y w h => (both x u y w h.1 h.2).1,fun x u y w h => (both x u y w h.1 h.2).2⟩

theorem regexOptEq (a : α → v → Prop) (ha : EqualityType a) :
    EqualityType (OPTION_TYPE (LIST_TYPE (REGEXPMATCH_REGEXP_TYPE a))) := by
  have hl := cfLetAuto.EqualityType_LIST_TYPE _ (regexEq a ha)
  refine ⟨?_,?_,?_⟩
  · rintro (_|x) u h
    · rw [OPTION_TYPE] at h; subst u; simp [no_closures]
    · obtain ⟨z,rfl,hz⟩ := h; simp [no_closures,hl.1 _ _ hz]
  · rintro (_|x) u (_|y) w ⟨h,g⟩ <;> simp only [OPTION_TYPE] at h g
    · subst u; subst w; simp
    · obtain ⟨_,rfl,_⟩ := g; subst u; simp
    · obtain ⟨_,rfl,_⟩ := h; subst w; simp
    · obtain ⟨z,rfl,hz⟩ := h; obtain ⟨t,rfl,ht⟩ := g; simp [hl.2.1 _ _ _ _ ⟨hz,ht⟩]
  · rintro (_|x) u (_|y) w ⟨h,g⟩ <;> simp only [OPTION_TYPE] at h g
    all_goals
      first | subst u | obtain ⟨z,rfl,hz⟩ := h
      first | subst w | obtain ⟨t,rfl,ht⟩ := g
      simp [types_match,types_match_list,ctor_same_type,same_type]
    exact hl.2.2 _ _ _ _ ⟨hz,ht⟩

theorem regPair {env : sem_env v} {n m a b : mlstring} {x y : v} {d : exp} {P : v → Prop}
    (hx : getName env.v a = some x) (hy : getName env.v b = some y) (hne : n ≠ m)
    (h : Eval (push env [(m,y),(n,x)]) d P) :
    Eval env (Mat (Con none [Var (Short a),Var (Short b)]) [(Pcon none [Pvar n,Pvar m],d)]) P := by
  refine Aux.M5PartA.matEval (pairEval (A := fun (_ : Unit) w => w = x)
    (B := fun (_ : Unit) w => w = y) (x := ()) (y := ())
    (variableEval rfl hx) (variableEval rfl hy)) ?_
  rintro _ ⟨_,_,rfl,rfl,rfl⟩ s
  refine ⟨ready_sound _ _ _ ?_,_,_,h,fun j => selected _ _ _ ?_⟩
  · simp [ready,checkPat,pmatch_list,pmatch]
  · simp [selectCase,checkPat,valid,pat_bindings,pats_bindings,pmatch_list,pmatch,Ne.symm hne]

theorem regUnary {env : sem_env v} {n : mlstring} {e : exp} {P U : v → Prop} {s : stamp}
    (h : getName env.c n = some (1,s)) (he : Eval env e U)
    (hv : ∀ w, U w → P (Conv (some s) [w])) :
    Eval env (Con (some (Short n)) [e]) P := by
  refine Eval_Con env _ _ [(U,e)] s ⟨(lookup _ _).trans h,⟨he,trivial⟩,?_⟩
  rintro (_|⟨w,_|_⟩) hw <;> simp [LIST_REL] at hw
  exact hv _ hw
end Aux.M7PartC

namespace example_regexp_matcher
open _root_.Aux.M7PartC
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open std_prelude regexpMatch
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β φ : Type}

section SpecificationTheorems
set_option autoImplicit false

/- HOL4: hypotheses: EqualityType a
   conclusion: (a ⟶ LIST_TYPE a ⟶ BOOL) MEMBER member_v -/
theorem member_v_thm (a : α → v → Prop) :
    EqualityType a →
    Arrow a (Arrow (LIST_TYPE a) BOOL) ml_translator.MEMBER member_v := by
  intro he x
  apply allArgs (W := fun xs => Arr (LIST_TYPE a xs) (BOOL (ml_translator.MEMBER x xs)))
  intro xs
  induction xs with
  | nil =>
    apply recur
    intro y hy
    apply funStep
    intro u hu
    rw [LIST_TYPE] at hu
    subst u
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    simp only [ml_translator.MEMBER, List.not_mem_nil]
    exact Eval_Val_BOOL_F _
  | cons z xs ih =>
    apply recur
    intro y hy
    apply funStep
    intro u hu
    obtain ⟨w,t,rfl,hw,ht⟩ := hu
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [ml_translator.MEMBER, List.mem_cons]
    exact Eval_Or _ _ _ True True _ _
      ⟨fun _ => Eval_Equality _ _ _ a x z ⟨variableEval hy rfl, variableEval hw rfl⟩ he,
       fun _ => appStep (call ih rfl (variableEval hy rfl)) (variableEval ht rfl)⟩
      ⟨trivial, fun _ => trivial⟩

/- HOL4: hypotheses: EqualityType a
   conclusion: (LIST_TYPE (REGEXPMATCH_REGEXP_TYPE a) ⟶ LIST_TYPE a ⟶ OPTION_TYPE (LIST_TYPE (REGEXPMATCH_REGEXP_TYPE a)) ⟶ BOOL) match match_v -/
theorem match_v_thm (a : α → v → Prop) :
    EqualityType a →
    Arrow (LIST_TYPE (REGEXPMATCH_REGEXP_TYPE a)) (Arrow (LIST_TYPE a)
      (Arrow (example_regexp_matcher.OPTION_TYPE (LIST_TYPE (REGEXPMATCH_REGEXP_TYPE a))) BOOL))
      regexpMatch.«match» match_v := by
  intro he
  apply arrow3
  intro l w s
  induction l, w, s using regexpMatch.«match».induct
  all_goals
    apply recur
    intro u hu
    apply funStep
    intro v hv
    apply funStep
    intro z hz
    refine regPair rfl rfl (by intro h; cases h) ?_
    rw [regexpMatch.«match»]
  case h.case1.h.h.h =>
    rw [LIST_TYPE] at hu hv
    subst u; subst v
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact Eval_Val_BOOL_T _
  case h.case2.h.h.h =>
    rw [LIST_TYPE] at hu
    subst u
    obtain ⟨_,_,rfl,_,_⟩ := hv
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact Eval_Val_BOOL_F _
  all_goals
    obtain ⟨b,tv,rfl,hb,ht⟩ := hu
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
  case h.case3.h.h.h t w s ih =>
    rw [REGEXPMATCH_REGEXP_TYPE] at hb
    subst b
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact appStep (appStep (call ih rfl (variableEval ht rfl)) (variableEval hv rfl)) (variableEval hz rfl)
  case h.case4.h.h.h =>
    obtain ⟨_,rfl,_⟩ := hb
    rw [LIST_TYPE] at hv
    subst v
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact Eval_Val_BOOL_F _
  case h.case5.h.h.h C t d w s ih =>
    obtain ⟨_,rfl,hc⟩ := hb
    obtain ⟨_,_,rfl,hd,hw⟩ := hv
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    refine Eval_And _ _ _ True True _ _ ⟨fun _ => ?_,fun _ => ?_⟩ ⟨trivial,fun _ => trivial⟩
    · exact applyArg (call (member_v_thm a he d) rfl (variableEval hd rfl)) (variableEval hc rfl)
    · exact appStep (appStep (call ih rfl (variableEval ht rfl)) (variableEval hw rfl))
        (conZero rfl rfl)
  case h.case6.h.h.h x y t w s il ir =>
    obtain ⟨_,_,rfl,hx,hy⟩ := hb
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact Eval_Or _ _ _ True True _ _
      ⟨fun _ => appStep (appStep (call il rfl (consEval rfl (variableEval hx rfl) (variableEval ht rfl)))
        (variableEval hv rfl)) (variableEval hz rfl),
       fun _ => appStep (appStep (call ir rfl (consEval rfl (variableEval hy rfl) (variableEval ht rfl)))
        (variableEval hv rfl)) (variableEval hz rfl)⟩ ⟨trivial,fun _ => trivial⟩
  case h.case7.h.h.h x y t w s ih =>
    obtain ⟨_,_,rfl,hx,hy⟩ := hb
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact appStep (appStep (call ih rfl (consEval rfl (variableEval hx rfl)
      (consEval rfl (variableEval hy rfl) (variableEval ht rfl)))) (variableEval hv rfl)) (variableEval hz rfl)
  all_goals
    obtain ⟨_,rfl,hx⟩ := hb
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [dite_eq_ite]
    refine branch (Eval_Equality _ _ _ _ _ _ ⟨variableEval hz rfl,?_⟩ (regexOptEq a he)) (fun _ => Eval_Val_BOOL_F _) ?_
    · exact regUnary rfl (consEval rfl (regUnary rfl (variableEval hx rfl)
        (fun v h => ⟨v,rfl,h⟩)) (variableEval ht rfl)) (fun v h => ⟨v,rfl,h⟩)
  case h.case8.h.h.h => exact fun h => (h rfl).elim
  case h.case9.h.h.h x t w s _ il ir _ =>
    intro _
    refine Eval_Or _ _ _ True True _ _ ⟨fun _ => ?_,fun _ => ?_⟩ ⟨trivial,fun _ => trivial⟩
    · exact appStep (appStep (call il rfl (variableEval ht rfl)) (variableEval hv rfl)) (variableEval hz rfl)
    · exact appStep (appStep (call ir rfl (consEval rfl (variableEval hx rfl)
        (consEval rfl (regUnary rfl (variableEval hx rfl) (fun v h => ⟨v,rfl,h⟩)) (variableEval ht rfl))))
        (variableEval hv rfl)) (regUnary rfl (consEval rfl (regUnary rfl (variableEval hx rfl)
          (fun v h => ⟨v,rfl,h⟩)) (variableEval ht rfl)) (fun v h => ⟨v,rfl,h⟩))

end SpecificationTheorems

end example_regexp_matcher

