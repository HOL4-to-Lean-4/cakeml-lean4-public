import CakeML.Prelude.M25Library
import CakeML.Compiler.Repl.EvaluateSkipDefs
import CakeML.Semantics.Evaluate
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Proofs.EvaluateProps
import CakeML.Semantics.Proofs.NamespaceProps
import CakeML.Translator.MlProg
import CakeML.Translator.MlTranslator
import CakeML.Semantics.Ast
import CakeML.Semantics.Ffi.Ffi
import CakeML.Basis.Pure.Mlstring

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace evaluate_skip
set_option autoImplicit false
open HOL
open ast (Eval Opapp Pany Pcon arith dec exp lop op pat prim_type shape_assert test)
open evaluate (evaluate evaluate_decs evaluate_match list_result)
open ffi (ffi_state)
open ml_translator (no_closures)
open mlstring (mlstring)
open semanticPrimitives (Boolv Closure Conv Env Litv Loc Match Match_type_error Rabort Recclosure Rerr Val Vectorv abort bool_type_num can_pmatch_all check_exp_constructors check_shape check_shapes check_type cmp_result declare_env dest_Litv dest_thunk dest_thunk_ret do_app do_arith do_compare do_compare_list do_con_check do_eq do_eq_list do_log do_opapp do_test eq_result error_result exp_or_val extend_dec_env index_witness_length list_to_v list_type_num match_result one_con_check open_dec_env pmatch pmatch_list result sem_env source_eval_state stamp state store_assign store_lookup store_v unsafe_index_bound update_thunk v v_to_char_list v_to_list vs_to_string)
open sum (SUM_REL)

/- HOL4 saves the next four theorems with `Inductive v_rel`; the script has no line for them. -/
theorem v_rel_rules :
    (∀ (fr ft fe : fmap Nat Nat) (l : ast.lit), v_rel fr ft fe (Litv l) (Litv l)) ∧
      (∀ (fr ft fe : fmap Nat Nat) (t1 t2 : Option stamp) (xs ys : List v),
          LIST_REL (v_rel fr ft fe) xs ys ∧ OPTREL (stamp_rel ft fe) t1 t2 → v_rel fr ft fe (Conv t1 xs) (Conv t2 ys)) ∧
        (∀ (fr ft fe : fmap Nat Nat) (xs ys : List v), LIST_REL (v_rel fr ft fe) xs ys → v_rel fr ft fe (Vectorv xs) (Vectorv ys)) ∧
          (∀ (fr ft fe : fmap Nat Nat) (l1 l2 : Nat) (b : Prop), FLOOKUP fr l1 = some l2 → v_rel fr ft fe (Loc b l1) (Loc b l2)) ∧
            (∀ (fr ft fe : fmap Nat Nat) (env1 env2 : sem_env v) (n : mlstring.mlstring) (e : ast.exp),
                env_rel fr ft fe env1 env2 → v_rel fr ft fe (Closure env1 n e) (Closure env2 n e)) ∧
              (∀ (fr ft fe : fmap Nat Nat) (env1 env2 : sem_env v) (fns : List (mlstring.mlstring × mlstring.mlstring × ast.exp)) (n : mlstring.mlstring),
                  env_rel fr ft fe env1 env2 → v_rel fr ft fe (Recclosure env1 fns n) (Recclosure env2 fns n)) ∧
                (∀ (fr ft fe : fmap Nat Nat) (env1 env2 : sem_env v) (ns : Nat × Nat),
                    env_rel fr ft fe env1 env2 → v_rel fr ft fe (Env env1 ns) (Env env2 ns)) ∧
                  ∀ (fr ft fe : fmap Nat Nat) (env1 env2 : sem_env v),
                    ctor_rel ft fe env1.c env2.c ∧
                        «namespace».nsAll2 (fun (id : «namespace».id mlstring.mlstring mlstring.mlstring) => v_rel fr ft fe) env1.v env2.v →
                      env_rel fr ft fe env1 env2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intros; first | (exact evaluate_skip.v_rel.rule1 _ _ _ _) | (rename_i h; first | (exact evaluate_skip.v_rel.rule1 _ _ _ _) | (exact evaluate_skip.v_rel.rule1 _ _ _ _ (HOL.LIST_REL_forall.1 h).1 (HOL.LIST_REL_forall.1 h).2) | (exact evaluate_skip.v_rel.rule1 _ _ _ _ (HOL.LIST_REL_forall.1 h.1).1 (HOL.LIST_REL_forall.1 h.1).2 h.2) | (exact evaluate_skip.v_rel.rule1 _ _ _ _ h) | (exact evaluate_skip.v_rel.rule1 _ _ _ _ h.1 h.2) | (exact evaluate_skip.v_rel.rule1 _ _ _ _ h.1 h.2.1 h.2.2) | (exact evaluate_skip.v_rel.rule1 _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2) | (exact evaluate_skip.v_rel.rule1 _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2) | (exact evaluate_skip.v_rel.rule1 _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2) | (exact evaluate_skip.v_rel.rule1 _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2))
  · intros; first | (exact evaluate_skip.v_rel.rule2 _ _ _ _ _ _ _) | (rename_i h; first | (exact evaluate_skip.v_rel.rule2 _ _ _ _ _ _ _) | (exact evaluate_skip.v_rel.rule2 _ _ _ _ _ _ _ (HOL.LIST_REL_forall.1 h).1 (HOL.LIST_REL_forall.1 h).2) | (exact evaluate_skip.v_rel.rule2 _ _ _ _ _ _ _ (HOL.LIST_REL_forall.1 h.1).1 (HOL.LIST_REL_forall.1 h.1).2 h.2) | (exact evaluate_skip.v_rel.rule2 _ _ _ _ _ _ _ h) | (exact evaluate_skip.v_rel.rule2 _ _ _ _ _ _ _ h.1 h.2) | (exact evaluate_skip.v_rel.rule2 _ _ _ _ _ _ _ h.1 h.2.1 h.2.2) | (exact evaluate_skip.v_rel.rule2 _ _ _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2) | (exact evaluate_skip.v_rel.rule2 _ _ _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2) | (exact evaluate_skip.v_rel.rule2 _ _ _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2) | (exact evaluate_skip.v_rel.rule2 _ _ _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2))
  · intros; first | (exact evaluate_skip.v_rel.rule3 _ _ _ _ _) | (rename_i h; first | (exact evaluate_skip.v_rel.rule3 _ _ _ _ _) | (exact evaluate_skip.v_rel.rule3 _ _ _ _ _ (HOL.LIST_REL_forall.1 h).1 (HOL.LIST_REL_forall.1 h).2) | (exact evaluate_skip.v_rel.rule3 _ _ _ _ _ (HOL.LIST_REL_forall.1 h.1).1 (HOL.LIST_REL_forall.1 h.1).2 h.2) | (exact evaluate_skip.v_rel.rule3 _ _ _ _ _ h) | (exact evaluate_skip.v_rel.rule3 _ _ _ _ _ h.1 h.2) | (exact evaluate_skip.v_rel.rule3 _ _ _ _ _ h.1 h.2.1 h.2.2) | (exact evaluate_skip.v_rel.rule3 _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2) | (exact evaluate_skip.v_rel.rule3 _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2) | (exact evaluate_skip.v_rel.rule3 _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2) | (exact evaluate_skip.v_rel.rule3 _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2))
  · intros; first | (exact evaluate_skip.v_rel.rule4 _ _ _ _ _ _) | (rename_i h; first | (exact evaluate_skip.v_rel.rule4 _ _ _ _ _ _) | (exact evaluate_skip.v_rel.rule4 _ _ _ _ _ _ (HOL.LIST_REL_forall.1 h).1 (HOL.LIST_REL_forall.1 h).2) | (exact evaluate_skip.v_rel.rule4 _ _ _ _ _ _ (HOL.LIST_REL_forall.1 h.1).1 (HOL.LIST_REL_forall.1 h.1).2 h.2) | (exact evaluate_skip.v_rel.rule4 _ _ _ _ _ _ h) | (exact evaluate_skip.v_rel.rule4 _ _ _ _ _ _ h.1 h.2) | (exact evaluate_skip.v_rel.rule4 _ _ _ _ _ _ h.1 h.2.1 h.2.2) | (exact evaluate_skip.v_rel.rule4 _ _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2) | (exact evaluate_skip.v_rel.rule4 _ _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2) | (exact evaluate_skip.v_rel.rule4 _ _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2) | (exact evaluate_skip.v_rel.rule4 _ _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2))
  · intros; first | (exact evaluate_skip.v_rel.rule5 _ _ _ _ _ _ _) | (rename_i h; first | (exact evaluate_skip.v_rel.rule5 _ _ _ _ _ _ _) | (exact evaluate_skip.v_rel.rule5 _ _ _ _ _ _ _ (HOL.LIST_REL_forall.1 h).1 (HOL.LIST_REL_forall.1 h).2) | (exact evaluate_skip.v_rel.rule5 _ _ _ _ _ _ _ (HOL.LIST_REL_forall.1 h.1).1 (HOL.LIST_REL_forall.1 h.1).2 h.2) | (exact evaluate_skip.v_rel.rule5 _ _ _ _ _ _ _ h) | (exact evaluate_skip.v_rel.rule5 _ _ _ _ _ _ _ h.1 h.2) | (exact evaluate_skip.v_rel.rule5 _ _ _ _ _ _ _ h.1 h.2.1 h.2.2) | (exact evaluate_skip.v_rel.rule5 _ _ _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2) | (exact evaluate_skip.v_rel.rule5 _ _ _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2) | (exact evaluate_skip.v_rel.rule5 _ _ _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2) | (exact evaluate_skip.v_rel.rule5 _ _ _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2))
  · intros; first | (exact evaluate_skip.v_rel.rule6 _ _ _ _ _ _ _) | (rename_i h; first | (exact evaluate_skip.v_rel.rule6 _ _ _ _ _ _ _) | (exact evaluate_skip.v_rel.rule6 _ _ _ _ _ _ _ (HOL.LIST_REL_forall.1 h).1 (HOL.LIST_REL_forall.1 h).2) | (exact evaluate_skip.v_rel.rule6 _ _ _ _ _ _ _ (HOL.LIST_REL_forall.1 h.1).1 (HOL.LIST_REL_forall.1 h.1).2 h.2) | (exact evaluate_skip.v_rel.rule6 _ _ _ _ _ _ _ h) | (exact evaluate_skip.v_rel.rule6 _ _ _ _ _ _ _ h.1 h.2) | (exact evaluate_skip.v_rel.rule6 _ _ _ _ _ _ _ h.1 h.2.1 h.2.2) | (exact evaluate_skip.v_rel.rule6 _ _ _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2) | (exact evaluate_skip.v_rel.rule6 _ _ _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2) | (exact evaluate_skip.v_rel.rule6 _ _ _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2) | (exact evaluate_skip.v_rel.rule6 _ _ _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2))
  · intros; first | (exact evaluate_skip.v_rel.rule7 _ _ _ _ _ _) | (rename_i h; first | (exact evaluate_skip.v_rel.rule7 _ _ _ _ _ _) | (exact evaluate_skip.v_rel.rule7 _ _ _ _ _ _ (HOL.LIST_REL_forall.1 h).1 (HOL.LIST_REL_forall.1 h).2) | (exact evaluate_skip.v_rel.rule7 _ _ _ _ _ _ (HOL.LIST_REL_forall.1 h.1).1 (HOL.LIST_REL_forall.1 h.1).2 h.2) | (exact evaluate_skip.v_rel.rule7 _ _ _ _ _ _ h) | (exact evaluate_skip.v_rel.rule7 _ _ _ _ _ _ h.1 h.2) | (exact evaluate_skip.v_rel.rule7 _ _ _ _ _ _ h.1 h.2.1 h.2.2) | (exact evaluate_skip.v_rel.rule7 _ _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2) | (exact evaluate_skip.v_rel.rule7 _ _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2) | (exact evaluate_skip.v_rel.rule7 _ _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2) | (exact evaluate_skip.v_rel.rule7 _ _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2))
  · intro fr ft fe env1 env2 h; have k := (evaluate_skip.Aux.nsAll2_iff _ _ _).1 h.2; exact evaluate_skip.env_rel.rule8 _ _ _ _ _ h.1 k.1 k.2.1 k.2.2

theorem v_rel_ind :
    ∀ (v_rel' : fmap Nat Nat → fmap Nat Nat → fmap Nat Nat → v → v → Prop)
      (env_rel' : fmap Nat Nat → fmap Nat Nat → fmap Nat Nat → sem_env v → sem_env v → Prop),
      ((∀ (fr ft fe : fmap Nat Nat) (l : ast.lit), v_rel' fr ft fe (Litv l) (Litv l)) ∧
          (∀ (fr ft fe : fmap Nat Nat) (t1 t2 : Option stamp) (xs ys : List v),
              LIST_REL (v_rel' fr ft fe) xs ys ∧ OPTREL (stamp_rel ft fe) t1 t2 → v_rel' fr ft fe (Conv t1 xs) (Conv t2 ys)) ∧
            (∀ (fr ft fe : fmap Nat Nat) (xs ys : List v), LIST_REL (v_rel' fr ft fe) xs ys → v_rel' fr ft fe (Vectorv xs) (Vectorv ys)) ∧
              (∀ (fr ft fe : fmap Nat Nat) (l1 l2 : Nat) (b : Prop), FLOOKUP fr l1 = some l2 → v_rel' fr ft fe (Loc b l1) (Loc b l2)) ∧
                (∀ (fr ft fe : fmap Nat Nat) (env1 env2 : sem_env v) (n : mlstring.mlstring) (e : ast.exp),
                    env_rel' fr ft fe env1 env2 → v_rel' fr ft fe (Closure env1 n e) (Closure env2 n e)) ∧
                  (∀ (fr ft fe : fmap Nat Nat) (env1 env2 : sem_env v) (fns : List (mlstring.mlstring × mlstring.mlstring × ast.exp))
                      (n : mlstring.mlstring), env_rel' fr ft fe env1 env2 → v_rel' fr ft fe (Recclosure env1 fns n) (Recclosure env2 fns n)) ∧
                    (∀ (fr ft fe : fmap Nat Nat) (env1 env2 : sem_env v) (ns : Nat × Nat),
                        env_rel' fr ft fe env1 env2 → v_rel' fr ft fe (Env env1 ns) (Env env2 ns)) ∧
                      ∀ (a5 a6 a7 : fmap Nat Nat) (a8 a9 : sem_env v),
                        ctor_rel a6 a7 a8.c a9.c ∧
                            «namespace».nsAll2 (fun (id : «namespace».id mlstring.mlstring mlstring.mlstring) => v_rel' a5 a6 a7) a8.v a9.v →
                          env_rel' a5 a6 a7 a8 a9) →
        (∀ (a0 a1 a2 : fmap Nat Nat) (a3 a4 : v), v_rel a0 a1 a2 a3 a4 → v_rel' a0 a1 a2 a3 a4) ∧
          ∀ (a5 a6 a7 : fmap Nat Nat) (a8 a9 : sem_env v), env_rel a5 a6 a7 a8 a9 → env_rel' a5 a6 a7 a8 a9 := by
  intro P Q ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have key : ∀ {fr ft fe d e}, evaluate_skip.v_rel fr ft fe d e → P fr ft fe d e := by
    intro fr ft fe d e h
    refine evaluate_skip.v_rel.rec (motive_1 := fun d e _ => P fr ft fe d e) (motive_2 := fun d e _ => Q fr ft fe d e)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    · intro l; exact h1 fr ft fe l
    · intro t1 t2 xs ys hl _ ho ih; exact h2 fr ft fe t1 t2 xs ys ⟨HOL.LIST_REL_forall.2 ⟨hl, ih⟩, ho⟩
    · intro xs ys hl _ ih; exact h3 fr ft fe xs ys (HOL.LIST_REL_forall.2 ⟨hl, ih⟩)
    · intro l1 l2 b h; exact h4 fr ft fe l1 l2 b h
    · intro env1 env2 n e _ ih; exact h5 fr ft fe env1 env2 n e ih
    · intro env1 env2 fns n _ ih; exact h6 fr ft fe env1 env2 fns n ih
    · intro env1 env2 ns _ ih; exact h7 fr ft fe env1 env2 ns ih
    · intro env1 env2 hc _ hd hm ih; exact h8 fr ft fe env1 env2 ⟨hc, (evaluate_skip.Aux.nsAll2_iff _ _ _).2 ⟨ih, hd, hm⟩⟩
  refine ⟨fun a b c d e h => key h, fun a b c d e h => ?_⟩
  cases h with
  | rule8 _ _ hc hv hd hm => exact h8 _ _ _ _ _ ⟨hc, (evaluate_skip.Aux.nsAll2_iff _ _ _).2 ⟨fun id x y hx hy => key (hv id x y hx hy), hd, hm⟩⟩

theorem v_rel_cases :
    (∀ (a0 a1 a2 : fmap Nat Nat) (a3 a4 : v),
        v_rel a0 a1 a2 a3 a4 =
          ((∃ (l : ast.lit), a3 = Litv l ∧ a4 = Litv l) ∨
            (∃ (t1 : Option stamp),
                ∃ (t2 : Option stamp),
                  ∃ (xs : List v),
                    ∃ (ys : List v), a3 = Conv t1 xs ∧ a4 = Conv t2 ys ∧ LIST_REL (v_rel a0 a1 a2) xs ys ∧ OPTREL (stamp_rel a1 a2) t1 t2) ∨
              (∃ (xs : List v), ∃ (ys : List v), a3 = Vectorv xs ∧ a4 = Vectorv ys ∧ LIST_REL (v_rel a0 a1 a2) xs ys) ∨
                (∃ (l1 : Nat), ∃ (l2 : Nat), ∃ (b : Prop), a3 = Loc b l1 ∧ a4 = Loc b l2 ∧ FLOOKUP a0 l1 = some l2) ∨
                  (∃ (env1 : sem_env v),
                      ∃ (env2 : sem_env v),
                        ∃ (n : mlstring.mlstring), ∃ (e : ast.exp), a3 = Closure env1 n e ∧ a4 = Closure env2 n e ∧ env_rel a0 a1 a2 env1 env2) ∨
                    (∃ (env1 : sem_env v),
                        ∃ (env2 : sem_env v),
                          ∃ (fns : List (mlstring.mlstring × mlstring.mlstring × ast.exp)),
                            ∃ (n : mlstring.mlstring), a3 = Recclosure env1 fns n ∧ a4 = Recclosure env2 fns n ∧ env_rel a0 a1 a2 env1 env2) ∨
                      ∃ (env1 : sem_env v), ∃ (env2 : sem_env v), ∃ (ns : Nat × Nat), a3 = Env env1 ns ∧ a4 = Env env2 ns ∧ env_rel a0 a1 a2 env1 env2)) ∧
      ∀ (a5 a6 a7 : fmap Nat Nat) (a8 a9 : sem_env v),
        env_rel a5 a6 a7 a8 a9 =
          (ctor_rel a6 a7 a8.c a9.c ∧ «namespace».nsAll2 (fun (id : «namespace».id mlstring.mlstring mlstring.mlstring) => v_rel a5 a6 a7) a8.v a9.v) := by
  constructor
  · intro a0 a1 a2 a3 a4
    apply propext; constructor
    · intro h
      cases h with
      | rule1 l => exact Or.inl ⟨l, rfl, rfl⟩
      | rule2 t1 t2 xs ys hl hr ho => exact Or.inr (Or.inl ⟨t1, t2, xs, ys, rfl, rfl, LIST_REL_forall.2 ⟨hl, hr⟩, ho⟩)
      | rule3 xs ys hl hr => exact Or.inr (Or.inr (Or.inl ⟨xs, ys, rfl, rfl, LIST_REL_forall.2 ⟨hl, hr⟩⟩))
      | rule4 l1 l2 b h => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨l1, l2, b, rfl, rfl, h⟩)))
      | rule5 e1 e2 n e h => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e1, e2, n, e, rfl, rfl, h⟩))))
      | rule6 e1 e2 f n h => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e1, e2, f, n, rfl, rfl, h⟩)))))
      | rule7 e1 e2 ns h => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e1, e2, ns, rfl, rfl, h⟩)))))
    · obtain ⟨r1, r2, r3, r4, r5, r6, r7, _⟩ := v_rel_rules
      rintro (⟨l, rfl, rfl⟩ | ⟨t1, t2, xs, ys, rfl, rfl, h⟩ | ⟨xs, ys, rfl, rfl, h⟩ | ⟨l1, l2, b, rfl, rfl, h⟩ |
        ⟨e1, e2, n, e, rfl, rfl, h⟩ | ⟨e1, e2, f, n, rfl, rfl, h⟩ | ⟨e1, e2, ns, rfl, rfl, h⟩)
      · exact r1 _ _ _ _
      · exact r2 _ _ _ _ _ _ _ h
      · exact r3 _ _ _ _ _ h
      · exact r4 _ _ _ _ _ _ h
      · exact r5 _ _ _ _ _ _ _ h
      · exact r6 _ _ _ _ _ _ _ h
      · exact r7 _ _ _ _ _ _ h
  · intro a5 a6 a7 a8 a9
    apply propext; constructor
    · intro h
      cases h with
      | rule8 _ _ hc hv hd hm => exact ⟨hc, (Aux.nsAll2_iff _ _ _).2 ⟨hv, hd, hm⟩⟩
    · exact v_rel_rules.2.2.2.2.2.2.2 _ _ _ _ _

theorem v_rel_strongind :
    ∀ (v_rel' : fmap Nat Nat → fmap Nat Nat → fmap Nat Nat → v → v → Prop)
      (env_rel' : fmap Nat Nat → fmap Nat Nat → fmap Nat Nat → sem_env v → sem_env v → Prop),
      ((∀ (fr ft fe : fmap Nat Nat) (l : ast.lit), v_rel' fr ft fe (Litv l) (Litv l)) ∧
          (∀ (fr ft fe : fmap Nat Nat) (t1 t2 : Option stamp) (xs ys : List v),
              LIST_REL (fun (a3 a4 : v) => v_rel fr ft fe a3 a4 ∧ v_rel' fr ft fe a3 a4) xs ys ∧ OPTREL (stamp_rel ft fe) t1 t2 →
                v_rel' fr ft fe (Conv t1 xs) (Conv t2 ys)) ∧
            (∀ (fr ft fe : fmap Nat Nat) (xs ys : List v),
                LIST_REL (fun (a3 a4 : v) => v_rel fr ft fe a3 a4 ∧ v_rel' fr ft fe a3 a4) xs ys → v_rel' fr ft fe (Vectorv xs) (Vectorv ys)) ∧
              (∀ (fr ft fe : fmap Nat Nat) (l1 l2 : Nat) (b : Prop), FLOOKUP fr l1 = some l2 → v_rel' fr ft fe (Loc b l1) (Loc b l2)) ∧
                (∀ (fr ft fe : fmap Nat Nat) (env1 env2 : sem_env v) (n : mlstring.mlstring) (e : ast.exp),
                    env_rel fr ft fe env1 env2 ∧ env_rel' fr ft fe env1 env2 → v_rel' fr ft fe (Closure env1 n e) (Closure env2 n e)) ∧
                  (∀ (fr ft fe : fmap Nat Nat) (env1 env2 : sem_env v) (fns : List (mlstring.mlstring × mlstring.mlstring × ast.exp))
                      (n : mlstring.mlstring),
                      env_rel fr ft fe env1 env2 ∧ env_rel' fr ft fe env1 env2 → v_rel' fr ft fe (Recclosure env1 fns n) (Recclosure env2 fns n)) ∧
                    (∀ (fr ft fe : fmap Nat Nat) (env1 env2 : sem_env v) (ns : Nat × Nat),
                        env_rel fr ft fe env1 env2 ∧ env_rel' fr ft fe env1 env2 → v_rel' fr ft fe (Env env1 ns) (Env env2 ns)) ∧
                      ∀ (fr ft fe : fmap Nat Nat) (env1 env2 : sem_env v),
                        ctor_rel ft fe env1.c env2.c ∧
                            «namespace».nsAll2
                              (fun (id : «namespace».id mlstring.mlstring mlstring.mlstring) (a3 a4 : v) => v_rel fr ft fe a3 a4 ∧ v_rel' fr ft fe a3 a4)
                              env1.v env2.v →
                          env_rel' fr ft fe env1 env2) →
        (∀ (a0 a1 a2 : fmap Nat Nat) (a3 a4 : v), v_rel a0 a1 a2 a3 a4 → v_rel' a0 a1 a2 a3 a4) ∧
          ∀ (a5 a6 a7 : fmap Nat Nat) (a8 a9 : sem_env v), env_rel a5 a6 a7 a8 a9 → env_rel' a5 a6 a7 a8 a9 := by
  have Fst : ∀ {R S : v → v → Prop} {xs ys}, LIST_REL (fun a b => R a b ∧ S a b) xs ys → LIST_REL R xs ys :=
    fun h => LIST_REL_forall.2 ⟨(LIST_REL_forall.1 h).1, fun x y m => ((LIST_REL_forall.1 h).2 x y m).1⟩
  rintro P Q ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := v_rel_rules
  have key := v_rel_ind (fun a b c d e => v_rel a b c d e ∧ P a b c d e) (fun a b c d e => env_rel a b c d e ∧ Q a b c d e)
    ⟨fun a b c l => ⟨r1 _ _ _ _, h1 _ _ _ _⟩,
     fun a b c t1 t2 xs ys h => ⟨r2 _ _ _ _ _ _ _ ⟨Fst h.1, h.2⟩, h2 _ _ _ _ _ _ _ h⟩,
     fun a b c xs ys h => ⟨r3 _ _ _ _ _ (Fst h), h3 _ _ _ _ _ h⟩,
     fun a b c l1 l2 b' h => ⟨r4 _ _ _ _ _ _ h, h4 _ _ _ _ _ _ h⟩,
     fun a b c e1 e2 n e h => ⟨r5 _ _ _ _ _ _ _ h.1, h5 _ _ _ _ _ _ _ h⟩,
     fun a b c e1 e2 f n h => ⟨r6 _ _ _ _ _ _ _ h.1, h6 _ _ _ _ _ _ _ h⟩,
     fun a b c e1 e2 ns h => ⟨r7 _ _ _ _ _ _ h.1, h7 _ _ _ _ _ _ h⟩,
     fun a b c e1 e2 h => ⟨r8 _ _ _ _ _ ⟨h.1, namespaceProps.nsAll2_mono _ _ _ _ (fun _ _ _ h => h.1) h.2⟩, h8 _ _ _ _ _ h⟩⟩
  exact ⟨fun a b c d e h => (key.1 a b c d e h).2, fun a b c d e h => (key.2 a b c d e h).2⟩


theorem Aux.ctor_check {ft fe : fmap Nat Nat} {c c1 : «namespace».namespace mlstring mlstring (Nat × stamp)} (h : ctor_rel ft fe c c1) (cn : Option («namespace».id mlstring mlstring)) (n : Nat) :
    do_con_check c cn n = do_con_check c1 cn n := by
  cases cn with
  | none => rfl
  | some i =>
    obtain ⟨h1, h2, _⟩ := (Aux.nsAll2_iff _ _ _).1 h
    simp only [do_con_check]
    cases e : «namespace».nsLookup c i with
    | none => rw [(h2 i).1 e]
    | some x =>
      cases e1 : «namespace».nsLookup c1 i with
      | none => rw [(h2 i).2 e1] at e; cases e
      | some y => have := (h1 i x y e e1).1; simp only [this]

theorem Aux.EVERY_congr {α : Type} {P Q : α → Prop} : ∀ (l : List α), (∀ x, x ∈ l → P x = Q x) → EVERY P l = EVERY Q l
  | [], _ => rfl
  | a :: l, h => by
    simp only [EVERY]
    rw [h a (List.mem_cons_self ..), Aux.EVERY_congr l (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem Aux.nsOpen_rel {α β : Type} {R : α → β → Prop} (path : List mlstring) (e1 : «namespace».namespace mlstring mlstring α) (e2 : «namespace».namespace mlstring mlstring β)
    (h : «namespace».nsAll2 (fun _ => R) e1 e2) : OPTREL («namespace».nsAll2 (fun _ => R)) («namespace».nsOpen path e1) («namespace».nsOpen path e2) := by
  cases h1 : «namespace».nsOpen path e1 with
  | some o1 =>
    obtain ⟨o2, h2, h3⟩ := namespaceProps.nsAll2_after_nsOpen _ _ _ _ _ ⟨h, h1⟩
    rw [h2]; exact h3
  | none =>
    cases h2 : «namespace».nsOpen path e2 with
    | none => trivial
    | some o2 =>
      obtain ⟨o1, h3⟩ := namespaceProps.nsOpen_some_from_same_mod_domain path e2 o2 e1 ⟨h2, fun p => (((Aux.nsAll2_iff _ _ _).1 h).2.2 p).symm⟩
      rw [h1] at h3; cases h3

theorem Aux.check_exp' (n : Nat) (e : exp) (hn : sizeOf e = n) : ∀ {ft fe : fmap Nat Nat} {c c1 : «namespace».namespace mlstring mlstring (Nat × stamp)}, ctor_rel ft fe c c1 →
    check_exp_constructors c e = check_exp_constructors c1 e := by
  induction n using Nat.strongRecOn generalizing e with
  | ind n ih =>
    subst hn
    intro ft fe c c1 h
    have E : ∀ {β : Type} (l : List β) (f : β → exp), (∀ x ∈ l, sizeOf (f x) < sizeOf e) →
        EVERY (fun x => check_exp_constructors c (f x)) l = EVERY (fun x => check_exp_constructors c1 (f x)) l :=
      fun l f hl => Aux.EVERY_congr l fun x hx => ih _ (hl x hx) _ rfl h
    have E1 : ∀ (l : List exp), (∀ x ∈ l, sizeOf x < sizeOf e) → EVERY (check_exp_constructors c) l = EVERY (check_exp_constructors c1) l := fun l hl => E l id hl
    have I : ∀ x : exp, sizeOf x < sizeOf e → check_exp_constructors c x = check_exp_constructors c1 x := fun x hx => ih _ hx _ rfl h
    have M : ∀ {α : Type} [SizeOf α] {x : α} {l : List α}, x ∈ l → sizeOf x < sizeOf l := fun h => List.sizeOf_lt_of_mem h
    have C := fun cn k => Aux.ctor_check h cn k
    cases e with
    | Open path e =>
      simp only [check_exp_constructors]
      have ho := Aux.nsOpen_rel path _ _ h
      cases h1 : «namespace».nsOpen path c <;> cases h2 : «namespace».nsOpen path c1 <;> rw [h1, h2] at ho <;> first
        | rfl
        | exact ho.elim
        | exact ih _ (by simp; omega) _ rfl (namespaceProps.nsAll2_nsAppend _ _ _ _ _ ⟨ho, h⟩)
    | Con cn es => simp only [check_exp_constructors]; rw [C, E1 es (fun x hx => by have := M hx; simp; omega)]
    | App o es => simp only [check_exp_constructors]; rw [E1 es (fun x hx => by have := M hx; simp; omega)]
    | Handle a pes => simp only [check_exp_constructors]; rw [I a (by simp; omega), E pes Prod.snd (fun x hx => by have := M hx; cases x; simp at *; omega)]
    | Mat a pes => simp only [check_exp_constructors]; rw [I a (by simp; omega), E pes Prod.snd (fun x hx => by have := M hx; cases x; simp at *; omega)]
    | Letrec fs a => simp only [check_exp_constructors]; rw [I a (by simp; omega), E fs (fun f => f.2.2) (fun x hx => by have := M hx; rcases x with ⟨_, _, _⟩; simp at *; omega)]
    | Lit _ => simp only [check_exp_constructors]
    | Ident _ => simp only [check_exp_constructors]
    | Raise a => simp only [check_exp_constructors]; rw [I a (by simp)]
    | Fun _ a => simp only [check_exp_constructors]; rw [I a (by simp; try omega)]
    | Tannot a _ => simp only [check_exp_constructors]; rw [I a (by simp; try omega)]
    | Lannot a _ => simp only [check_exp_constructors]; rw [I a (by simp; try omega)]
    | Assert a _ => simp only [check_exp_constructors]; rw [I a (by simp; try omega)]
    | Log _ a b => simp only [check_exp_constructors]; rw [I a (by simp; omega), I b (by simp; try omega)]
    | Let _ a b => simp only [check_exp_constructors]; rw [I a (by simp; omega), I b (by simp; try omega)]
    | If a b d => simp only [check_exp_constructors]; rw [I a (by simp; omega), I b (by simp; omega), I d (by simp; try omega)]

theorem Aux.check_exp (e : exp) : ∀ {ft fe : fmap Nat Nat} {c c1 : «namespace».namespace mlstring mlstring (Nat × stamp)}, ctor_rel ft fe c c1 →
    check_exp_constructors c e = check_exp_constructors c1 e := by
  exact fun h => Aux.check_exp' _ e rfl h

/- HOL4: (v_rel fr ft fe (Conv opt vs) v ⇔
   ∃t2 ys. v = Conv t2 ys ∧ LIST_REL (v_rel fr ft fe) vs ys ∧ OPTREL (stamp_rel ft fe) opt t2) ∧
  (v_rel fr ft fe (Closure env n x) v ⇔ ∃env2. v = Closure env2 n x ∧ env_rel fr ft fe env env2) ∧
  (v_rel fr ft fe (Recclosure env f n) v ⇔ ∃env2. v = Recclosure env2 f n ∧ env_rel fr ft fe env env2) ∧
  (v_rel fr ft fe (Vectorv vs) v ⇔ ∃ys. v = Vectorv ys ∧ LIST_REL (v_rel fr ft fe) vs ys) ∧
  (v_rel fr ft fe (Litv lit) v ⇔ v = Litv lit) ∧
  (v_rel fr ft fe (Loc b loc) v ⇔ ∃l2. v = Loc b l2 ∧ FLOOKUP fr loc = SOME l2) ∧
  (v_rel fr ft fe (Env env ns) v ⇔ ∃env2. v = Env env2 ns ∧ env_rel fr ft fe env env2) ∧
  (v_rel fr ft fe v (Conv opt vs) ⇔
   ∃t1 xs. v = Conv t1 xs ∧ LIST_REL (v_rel fr ft fe) xs vs ∧ OPTREL (stamp_rel ft fe) t1 opt) ∧
  (v_rel fr ft fe v (Closure env n x) ⇔ ∃env1. v = Closure env1 n x ∧ env_rel fr ft fe env1 env) ∧
  (v_rel fr ft fe v (Recclosure env f n) ⇔ ∃env1. v = Recclosure env1 f n ∧ env_rel fr ft fe env1 env) ∧
  (v_rel fr ft fe v (Vectorv vs) ⇔ ∃xs. v = Vectorv xs ∧ LIST_REL (v_rel fr ft fe) xs vs) ∧
  (v_rel fr ft fe v (Litv lit) ⇔ v = Litv lit) ∧
  (v_rel fr ft fe v (Loc b loc) ⇔ ∃l1. v = Loc b l1 ∧ FLOOKUP fr l1 = SOME loc) ∧
  (v_rel fr ft fe v (Env env ns) ⇔ ∃env1. v = Env env1 ns ∧ env_rel fr ft fe env1 env) -/
theorem v_rel_def (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (opt : Option stamp) (vs : List v) (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (n : mlstring) (x : exp) (f : List (mlstring × mlstring × exp)) (lit : ast.lit) (b : Prop) (loc : Nat) (ns : Nat × Nat) :
    (v_rel fr ft fe (Conv opt vs) v =
        ∃ t2 ys, v = Conv t2 ys ∧ LIST_REL (v_rel fr ft fe) vs ys ∧ OPTREL (stamp_rel ft fe) opt t2) ∧
      (v_rel fr ft fe (Closure env n x) v = ∃ env2, v = Closure env2 n x ∧ env_rel fr ft fe env env2) ∧
        (v_rel fr ft fe (Recclosure env f n) v = ∃ env2, v = Recclosure env2 f n ∧ env_rel fr ft fe env env2) ∧
          (v_rel fr ft fe (Vectorv vs) v = ∃ ys, v = Vectorv ys ∧ LIST_REL (v_rel fr ft fe) vs ys) ∧
            v_rel fr ft fe (Litv lit) v = (v = Litv lit) ∧
              (v_rel fr ft fe (Loc b loc) v = ∃ l2, v = Loc b l2 ∧ FLOOKUP fr loc = some l2) ∧
                (v_rel fr ft fe (Env env ns) v = ∃ env2, v = Env env2 ns ∧ env_rel fr ft fe env env2) ∧
                  (v_rel fr ft fe v (Conv opt vs) =
                      ∃ t1 xs, v = Conv t1 xs ∧ LIST_REL (v_rel fr ft fe) xs vs ∧ OPTREL (stamp_rel ft fe) t1 opt) ∧
                    (v_rel fr ft fe v (Closure env n x) = ∃ env1, v = Closure env1 n x ∧ env_rel fr ft fe env1 env) ∧
                      (v_rel fr ft fe v (Recclosure env f n) =
                          ∃ env1, v = Recclosure env1 f n ∧ env_rel fr ft fe env1 env) ∧
                        (v_rel fr ft fe v (Vectorv vs) = ∃ xs, v = Vectorv xs ∧ LIST_REL (v_rel fr ft fe) xs vs) ∧
                          v_rel fr ft fe v (Litv lit) = (v = Litv lit) ∧
                            (v_rel fr ft fe v (Loc b loc) = ∃ l1, v = Loc b l1 ∧ FLOOKUP fr l1 = some loc) ∧
                              v_rel fr ft fe v (Env env ns) = ∃ env1, v = Env env1 ns ∧ env_rel fr ft fe env1 env := by
  have c := v_rel_cases.1 fr ft fe
  have r := v_rel_rules
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply propext <;> constructor
  · intro h; cases h with | rule2 _ _ _ ys hl hr ho => exact ⟨_, _, rfl, LIST_REL_forall.2 ⟨hl, hr⟩, ho⟩
  · rintro ⟨_, _, rfl, q⟩; exact r.2.1 _ _ _ _ _ _ _ q
  · intro h; cases h with | rule5 _ _ _ _ h => exact ⟨_, rfl, h⟩
  · rintro ⟨_, rfl, q⟩; exact v_rel.rule5 _ _ _ _ _ _ _ q
  · intro h; cases h with | rule6 _ _ _ _ h => exact ⟨_, rfl, h⟩
  · rintro ⟨_, rfl, q⟩; exact v_rel.rule6 _ _ _ _ _ _ _ q
  · intro h; cases h with | rule3 _ ys hl hr => exact ⟨_, rfl, LIST_REL_forall.2 ⟨hl, hr⟩⟩
  · rintro ⟨_, rfl, q⟩; exact r.2.2.1 _ _ _ _ _ q
  · intro h; cases h; rfl
  · rintro rfl; exact v_rel.rule1 _ _ _ _
  · intro h; cases h with | rule4 _ _ _ h => exact ⟨_, rfl, h⟩
  · rintro ⟨_, rfl, q⟩; exact v_rel.rule4 _ _ _ _ _ _ q
  · intro h; cases h with | rule7 _ _ _ h => exact ⟨_, rfl, h⟩
  · rintro ⟨_, rfl, q⟩; exact v_rel.rule7 _ _ _ _ _ _ q
  · intro h; cases h with | rule2 _ _ xs _ hl hr ho => exact ⟨_, _, rfl, LIST_REL_forall.2 ⟨hl, hr⟩, ho⟩
  · rintro ⟨_, _, rfl, q⟩; exact r.2.1 _ _ _ _ _ _ _ q
  · intro h; cases h with | rule5 _ _ _ _ h => exact ⟨_, rfl, h⟩
  · rintro ⟨_, rfl, q⟩; exact v_rel.rule5 _ _ _ _ _ _ _ q
  · intro h; cases h with | rule6 _ _ _ _ h => exact ⟨_, rfl, h⟩
  · rintro ⟨_, rfl, q⟩; exact v_rel.rule6 _ _ _ _ _ _ _ q
  · intro h; cases h with | rule3 xs _ hl hr => exact ⟨_, rfl, LIST_REL_forall.2 ⟨hl, hr⟩⟩
  · rintro ⟨_, rfl, q⟩; exact r.2.2.1 _ _ _ _ _ q
  · intro h; cases h; rfl
  · rintro rfl; exact v_rel.rule1 _ _ _ _
  · intro h; cases h with | rule4 _ _ _ h => exact ⟨_, rfl, h⟩
  · rintro ⟨_, rfl, q⟩; exact v_rel.rule4 _ _ _ _ _ _ q
  · intro h; cases h with | rule7 _ _ _ h => exact ⟨_, rfl, h⟩
  · rintro ⟨_, rfl, q⟩; exact v_rel.rule7 _ _ _ _ _ _ q

/- HOL4: env_rel fr ft fe env1 env2 ⇔ ctor_rel ft fe env1.c env2.c ∧ nsAll2 (λid. v_rel fr ft fe) env1.v env2.v -/
theorem env_rel_def (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (env1 : sem_env v) (env2 : sem_env v) :
    env_rel fr ft fe env1 env2 =
      (ctor_rel ft fe (sem_env.c env1) (sem_env.c env2) ∧
        «namespace».nsAll2 (fun id => v_rel fr ft fe) (sem_env.v env1) (sem_env.v env2)) := by
  exact v_rel_cases.2 _ _ _ _ _

theorem Aux.flookup_mono {f g : fmap Nat Nat} (h : SUBMAP f g) {k x : Nat} (e : FLOOKUP f k = some x) : FLOOKUP g k = some x := by
  have := h k; simp only [FDOM, FAPPLY, FLOOKUP] at *; grind

theorem Aux.stamp_rel_mono {ft fe ft1 fe1 : fmap Nat Nat} (ht : SUBMAP ft ft1) (he : SUBMAP fe fe1) {a b : stamp} (h : stamp_rel ft fe a b) :
    stamp_rel ft1 fe1 a b := by
  cases h with
  | rule1 n m1 m2 pos h => exact stamp_rel.rule1 _ _ _ _ _ _ (Aux.flookup_mono ht h)
  | rule2 m1 m2 h => exact stamp_rel.rule2 _ _ _ _ (Aux.flookup_mono he h)

theorem Aux.OPTREL_stamp_mono {ft fe ft1 fe1 : fmap Nat Nat} (ht : SUBMAP ft ft1) (he : SUBMAP fe fe1) {a b : Option stamp}
    (h : OPTREL (stamp_rel ft fe) a b) : OPTREL (stamp_rel ft1 fe1) a b := by
  cases a <;> cases b <;> first
    | exact h
    | exact Aux.stamp_rel_mono ht he h

theorem Aux.ctor_rel_mono {ft fe ft1 fe1 : fmap Nat Nat} (ht : SUBMAP ft ft1) (he : SUBMAP fe fe1)
    {c c1 : «namespace».namespace mlstring mlstring (Nat × stamp)} (h : ctor_rel ft fe c c1) : ctor_rel ft1 fe1 c c1 :=
  namespaceProps.nsAll2_mono _ _ _ _ (fun _ _ _ h => ⟨h.1, Aux.stamp_rel_mono ht he h.2⟩) h

/- HOL4: (∀fr ft fe v w. v_rel fr ft fe v w ⇒ ∀fr1 ft1 fe1. fr ⊑ fr1 ∧ ft ⊑ ft1 ∧ fe ⊑ fe1 ⇒ v_rel fr1 ft1 fe1 v w) ∧
  ∀fr ft fe env1 env2.
    env_rel fr ft fe env1 env2 ⇒ ∀fr1 ft1 fe1. fr ⊑ fr1 ∧ ft ⊑ ft1 ∧ fe ⊑ fe1 ⇒ env_rel fr1 ft1 fe1 env1 env2 -/
theorem v_rel_update_lemma :
    (∀ (fr ft fe : fmap Nat Nat) (v w : semanticPrimitives.v),
        v_rel fr ft fe v w →
          ∀ (fr1 ft1 fe1 : fmap Nat Nat), SUBMAP fr fr1 ∧ SUBMAP ft ft1 ∧ SUBMAP fe fe1 → v_rel fr1 ft1 fe1 v w) ∧
      ∀ (fr ft fe : fmap Nat Nat) (env1 env2 : sem_env v),
        env_rel fr ft fe env1 env2 →
          ∀ (fr1 ft1 fe1 : fmap Nat Nat), SUBMAP fr fr1 ∧ SUBMAP ft ft1 ∧ SUBMAP fe fe1 → env_rel fr1 ft1 fe1 env1 env2 := by
  have key := v_rel_ind
    (fun fr ft fe v w => ∀ (fr1 ft1 fe1 : fmap Nat Nat), SUBMAP fr fr1 ∧ SUBMAP ft ft1 ∧ SUBMAP fe fe1 → v_rel fr1 ft1 fe1 v w)
    (fun fr ft fe a b => ∀ (fr1 ft1 fe1 : fmap Nat Nat), SUBMAP fr fr1 ∧ SUBMAP ft ft1 ∧ SUBMAP fe fe1 → env_rel fr1 ft1 fe1 a b)
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := v_rel_rules
  have L : ∀ {fr1 ft1 fe1 : fmap Nat Nat} {P : fmap Nat Nat → fmap Nat Nat → fmap Nat Nat → Prop} {R : v → v → Prop} {xs ys : List v},
      (∀ a b, R a b → v_rel fr1 ft1 fe1 a b) → LIST_REL R xs ys → LIST_REL (v_rel fr1 ft1 fe1) xs ys :=
    fun f h => LIST_REL_forall.2 ⟨(LIST_REL_forall.1 h).1, fun x y m => f _ _ ((LIST_REL_forall.1 h).2 x y m)⟩
  refine key ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ l _ _ _ _; exact r1 _ _ _ _
  · intro fr ft fe t1 t2 xs ys h fr1 ft1 fe1 s
    exact r2 _ _ _ _ _ _ _ ⟨L (P := fun _ _ _ => True) (fun a b k => k _ _ _ s) h.1, Aux.OPTREL_stamp_mono s.2.1 s.2.2 h.2⟩
  · intro fr ft fe xs ys h fr1 ft1 fe1 s
    exact r3 _ _ _ _ _ (L (P := fun _ _ _ => True) (fun a b k => k _ _ _ s) h)
  · intro fr ft fe l1 l2 b h fr1 ft1 fe1 s
    exact r4 _ _ _ _ _ _ (Aux.flookup_mono s.1 h)
  · intro fr ft fe e1 e2 n e h fr1 ft1 fe1 s; exact r5 _ _ _ _ _ _ _ (h _ _ _ s)
  · intro fr ft fe e1 e2 f n h fr1 ft1 fe1 s; exact r6 _ _ _ _ _ _ _ (h _ _ _ s)
  · intro fr ft fe e1 e2 ns h fr1 ft1 fe1 s; exact r7 _ _ _ _ _ _ (h _ _ _ s)
  · intro fr ft fe e1 e2 h fr1 ft1 fe1 s
    exact r8 _ _ _ _ _ ⟨Aux.ctor_rel_mono s.2.1 s.2.2 h.1, namespaceProps.nsAll2_mono _ _ _ _ (fun _ _ _ k => k _ _ _ s) h.2⟩

/- HOL4: env_rel fr ft fe x1 x2 ∧ env_rel fr ft fe y1 y2 ⇒
  env_rel fr ft fe <|v := nsAppend x1.v y1.v; c := nsAppend x1.c y1.c|>
    <|v := nsAppend x2.v y2.v; c := nsAppend x2.c y2.c|> -/
theorem env_rel_nsAppend (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (x1 : sem_env v) (x2 : sem_env v) (y1 : sem_env v) (y2 : sem_env v) :
    env_rel fr ft fe x1 x2 ∧ env_rel fr ft fe y1 y2 →
      env_rel fr ft fe
        {
          v := «namespace».nsAppend (sem_env.v x1) (sem_env.v y1),
          c := «namespace».nsAppend (sem_env.c x1) (sem_env.c y1) : sem_env v }
        {
          v := «namespace».nsAppend (sem_env.v x2) (sem_env.v y2),
          c := «namespace».nsAppend (sem_env.c x2) (sem_env.c y2) : sem_env v } := by
  rintro ⟨hx, hy⟩
  rw [env_rel_def] at hx hy ⊢
  exact ⟨namespaceProps.nsAll2_nsAppend _ _ _ _ _ ⟨hx.1, hy.1⟩, namespaceProps.nsAll2_nsAppend _ _ _ _ _ ⟨hx.2, hy.2⟩⟩

/- HOL4: env_rel fr ft fe env1 env2 ∧ v_rel fr ft fe v w ⇒
  env_rel fr ft fe (env1 with v := nsBind n v env1.v) (env2 with v := nsBind n w env2.v) -/
theorem env_rel_nsBind (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (env1 : sem_env v) (env2 : sem_env v) (v : semanticPrimitives.v) (w : semanticPrimitives.v) (n : mlstring) :
    env_rel fr ft fe env1 env2 ∧ v_rel fr ft fe v w →
      env_rel fr ft fe { env1 with v := «namespace».nsBind n v (sem_env.v env1) }
        { env2 with v := «namespace».nsBind n w (sem_env.v env2) } := by
  rintro ⟨h, hv⟩
  rw [env_rel_def] at h ⊢
  exact ⟨h.1, namespaceProps.nsAll2_nsBind _ _ _ _ _ _ ⟨hv, h.2⟩⟩

/- HOL4: env_rel fr ft fe env env1 ⇒ one_con_check env1.c = one_con_check env.c -/
theorem env_rel_one_con_check (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (env : sem_env v) (env1 : sem_env v) :
    env_rel fr ft fe env env1 → one_con_check (sem_env.c env1) = one_con_check (sem_env.c env) := by
  intro h
  rw [env_rel_def] at h
  funext e
  cases e <;> simp only [one_con_check]
  exact (Aux.ctor_check h.1 _ _).symm

/- HOL4: env_rel fr ft fe env env1 ⇒ check_exp_constructors env1.c = check_exp_constructors env.c -/
theorem env_rel_check_exp_constructors (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (env : sem_env v) (env1 : sem_env v) :
    env_rel fr ft fe env env1 → check_exp_constructors (sem_env.c env1) = check_exp_constructors (sem_env.c env) := by
  intro h
  rw [env_rel_def] at h
  funext e
  exact (Aux.check_exp e h.1).symm

/- HOL4: ∀path fr ft fe env env1.
    env_rel fr ft fe env env1 ⇒ OPTREL (env_rel fr ft fe) (open_dec_env path env) (open_dec_env path env1) -/
theorem env_rel_open_dec_env (path : List mlstring) (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (env : sem_env v) (env1 : sem_env v) :
    env_rel fr ft fe env env1 → OPTREL (env_rel fr ft fe) (open_dec_env path env) (open_dec_env path env1) := by
  intro h
  rw [env_rel_def] at h
  have h1 := Aux.nsOpen_rel path _ _ h.1
  have h2 := Aux.nsOpen_rel path _ _ h.2
  simp only [open_dec_env]
  revert h1 h2
  cases «namespace».nsOpen path env.v <;> cases «namespace».nsOpen path env1.v <;> cases «namespace».nsOpen path env.c <;> cases «namespace».nsOpen path env1.c <;>
    simp only [OPTREL, env_rel_def] <;>
    first | exact fun a b => ⟨a, b⟩ | exact fun _ _ => trivial | exact fun a => a.elim | exact fun _ a => a.elim

/- HOL4: env_rel fr ft fe env env1 ⇒ (do_con_check env.c cn n ⇔ do_con_check env1.c cn n) -/
theorem do_con_check_update (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (env : sem_env v) (env1 : sem_env v) (cn : Option («namespace».id mlstring mlstring)) (n : Nat) :
    env_rel fr ft fe env env1 → do_con_check (sem_env.c env) cn n = do_con_check (sem_env.c env1) cn n := by
  intro h
  rw [env_rel_def] at h
  exact Aux.ctor_check h.1 _ _

end evaluate_skip

