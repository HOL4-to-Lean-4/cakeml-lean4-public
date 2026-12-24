import CakeML.Compiler.Backend.PatternMatching.PatternExh

/-! Translation of CakeML `compiler/backend/pattern_matching/pattern_exh_testsScript.sml`: tests of the
exhaustiveness checker. The script defines no constants or types.
The rows of the statements are written out with the constructors of `pattern_semantics.pat`, as in
`hol4/export/pattern_exh_tests.txt`. -/

namespace Aux.M9PartC
open pattern_semantics pattern_exh Classical

theorem check_matrix (r : List pat) (rows : List (List pat)) :
    exh_matrix (r :: rows) ↔
      if _ : HOL.NULL r then True else
      (col_ctors (r :: rows)).elim (exh_matrix (default_mat (r :: rows)))
        (fun cs => exh_mats (spec_mats cs (r :: rows))) := by
  rw [exh_matrix]
  split
  · simp
  · split <;> simp_all

end Aux.M9PartC

namespace pattern_exh_tests
open pattern_semantics pattern_exh

attribute [local simp] exh_rows or_rows mk_rows expand expand_list mk_prods add_head mk_conses
  mk_refs Aux.M9PartC.check_matrix exh_matrix.eq_1 exh_mats HOL.NULL col_ctors ctors_of
  ctor_inter ctor_nub ctor_keep tag_ctors HOL.MEM Option.elim spec_mats spec_mat spec_row
  ctor_arity anys default_mat default_row

/- HOL4: exh_rows ^(rows [any]) -/
theorem test_any : exh_rows ([(Any, 0)] : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [“Cons NONE []”]) -/
theorem test_unit : exh_rows ([(Cons none [], 0)] : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [pair_p any any]) -/
theorem test_tuple_wild : exh_rows ([(Cons none [Any, Any], 0)] : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [tt, ff]) -/
theorem test_bool :
    exh_rows ([(Cons (some (0, some [(0, 0), (1, 0)])) [], 0),
      (Cons (some (1, some [(0, 0), (1, 0)])) [], 1)] : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [blue, red, blue, green]) -/
theorem test_colour_unordered :
    exh_rows ([(Cons (some (2, some [(0, 0), (1, 0), (2, 0)])) [], 0),
      (Cons (some (0, some [(0, 0), (1, 0), (2, 0)])) [], 1),
      (Cons (some (2, some [(0, 0), (1, 0), (2, 0)])) [], 2),
      (Cons (some (1, some [(0, 0), (1, 0), (2, 0)])) [], 3)] : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [one, any]) -/
theorem test_lit_then_any :
    exh_rows ([(Lit (.IntLit 1), 0), (Any, 1)] : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [or_p one any]) -/
theorem test_or_with_any :
    exh_rows ([(.Or (Lit (.IntLit 1)) Any, 0)] : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [“Cons (SOME (0,(SOME [(0,0);(0,1)]):(num#num) list option)) []”,
                   “Cons (SOME (0,(SOME [(0,0);(0,1)]):(num#num) list option)) [Any]”]) -/
theorem test_same_tag_two_arities :
    exh_rows ([(Cons (some (0, some [(0, 0), (0, 1)])) [], 0),
      (Cons (some (0, some [(0, 0), (0, 1)])) [Any], 1)] : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [“Cons (SOME (0,(SOME [(0,2)]):(num#num) list option)) [Any;Any]”]) -/
theorem test_single_ctor :
    exh_rows ([(Cons (some (0, some [(0, 2)])) [Any, Any], 0)] : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [“Cons (SOME (0,NONE)) []”, ff]) -/
theorem test_sibs_on_later_row :
    exh_rows ([(Cons (some (0, none)) [], 0),
      (Cons (some (1, some [(0, 0), (1, 0)])) [], 1)] : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [“Cons NONE [Cons (SOME (0,NONE)) []]”, “Cons NONE [^ff]”]) -/
theorem test_sibs_below_tuple :
    exh_rows ([(Cons none [Cons (some (0, none)) []], 0),
      (Cons none [Cons (some (1, some [(0, 0), (1, 0)])) []], 1)] : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [“Cons (SOME (0,(SOME []):(num#num) list option)) []”]) -/
theorem test_empty_sibs :
    exh_rows ([(Cons (some (0, some [])) [], 0)] : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [wrap_p any, “Cons (SOME (0,^wsib)) [Any;Any]”]) -/
theorem test_wrong_arity_row :
    exh_rows ([(Cons (some (0, some [(0, 1)])) [Any], 0),
      (Cons (some (0, some [(0, 1)])) [Any, Any], 1)] : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [nil_p,
                   cons_p any nil_p,
                   cons_p any (cons_p any any)]) -/
theorem test_list_three_cases :
    exh_rows ([(Cons (some (0, some [(0, 0), (1, 2)])) [], 0),
      (Cons (some (1, some [(0, 0), (1, 2)]))
        [Any, Cons (some (0, some [(0, 0), (1, 2)])) []], 1),
      (Cons (some (1, some [(0, 0), (1, 2)]))
        [Any, Cons (some (1, some [(0, 0), (1, 2)])) [Any, Any]], 2)]
      : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [none_p,
                   some_p nil_p,
                   some_p (cons_p any any)]) -/
theorem test_option_of_list :
    exh_rows ([(Cons (some (0, some [(0, 0), (1, 1)])) [], 0),
      (Cons (some (1, some [(0, 0), (1, 1)]))
        [Cons (some (0, some [(0, 0), (1, 2)])) []], 1),
      (Cons (some (1, some [(0, 0), (1, 1)]))
        [Cons (some (1, some [(0, 0), (1, 2)])) [Any, Any]], 2)]
      : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [none_p,
                   some_p none_p,
                   some_p (some_p none_p),
                   some_p (some_p (some_p any))]) -/
theorem test_option_cubed :
    exh_rows ([(Cons (some (0, some [(0, 0), (1, 1)])) [], 0),
      (Cons (some (1, some [(0, 0), (1, 1)]))
        [Cons (some (0, some [(0, 0), (1, 1)])) []], 1),
      (Cons (some (1, some [(0, 0), (1, 1)]))
        [Cons (some (1, some [(0, 0), (1, 1)]))
          [Cons (some (0, some [(0, 0), (1, 1)])) []]], 2),
      (Cons (some (1, some [(0, 0), (1, 1)]))
        [Cons (some (1, some [(0, 0), (1, 1)]))
          [Cons (some (1, some [(0, 0), (1, 1)])) [Any]]], 3)]
      : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [leaf_p,
                   node_p leaf_p any any,
                   node_p (node_p any any any) any leaf_p,
                   node_p (node_p any any any) any (node_p any any any)]) -/
theorem test_tree :
    exh_rows ([(Cons (some (0, some [(0, 0), (1, 3)])) [], 0),
      (Cons (some (1, some [(0, 0), (1, 3)]))
        [Cons (some (0, some [(0, 0), (1, 3)])) [], Any, Any], 1),
      (Cons (some (1, some [(0, 0), (1, 3)]))
        [Cons (some (1, some [(0, 0), (1, 3)])) [Any, Any, Any], Any,
         Cons (some (0, some [(0, 0), (1, 3)])) []], 2),
      (Cons (some (1, some [(0, 0), (1, 3)]))
        [Cons (some (1, some [(0, 0), (1, 3)])) [Any, Any, Any], Any,
         Cons (some (1, some [(0, 0), (1, 3)])) [Any, Any, Any]], 3)]
      : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [nil_p,
                   cons_p tt any,
                   cons_p ff nil_p,
                   cons_p ff (cons_p any any)]) -/
theorem test_list_of_bool :
    exh_rows ([(Cons (some (0, some [(0, 0), (1, 2)])) [], 0),
      (Cons (some (1, some [(0, 0), (1, 2)]))
        [Cons (some (0, some [(0, 0), (1, 0)])) [], Any], 1),
      (Cons (some (1, some [(0, 0), (1, 2)]))
        [Cons (some (1, some [(0, 0), (1, 0)])) [],
         Cons (some (0, some [(0, 0), (1, 2)])) []], 2),
      (Cons (some (1, some [(0, 0), (1, 2)]))
        [Cons (some (1, some [(0, 0), (1, 0)])) [],
         Cons (some (1, some [(0, 0), (1, 2)])) [Any, Any]], 3)]
      : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [pair_p (pair_p tt any) any,
                   pair_p (pair_p ff tt) any,
                   pair_p (pair_p ff ff) any]) -/
theorem test_nested_tuples :
    exh_rows ([(Cons none [Cons none [Cons (some (0, some [(0, 0), (1, 0)])) [], Any], Any], 0),
      (Cons none [Cons none [Cons (some (1, some [(0, 0), (1, 0)])) [],
        Cons (some (0, some [(0, 0), (1, 0)])) []], Any], 1),
      (Cons none [Cons none [Cons (some (1, some [(0, 0), (1, 0)])) [],
        Cons (some (1, some [(0, 0), (1, 0)])) []], Any], 2)] : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [wrap_p (wrap_p any)]) -/
theorem test_single_ctor_nested :
    exh_rows ([(Cons (some (0, some [(0, 1)])) [Cons (some (0, some [(0, 1)])) [Any]], 0)]
      : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [pair_p tt any,
                   pair_p any tt,
                   pair_p ff ff]) -/
theorem test_bool_pair_diag :
    exh_rows ([(Cons none [Cons (some (0, some [(0, 0), (1, 0)])) [], Any], 0),
      (Cons none [Any, Cons (some (0, some [(0, 0), (1, 0)])) []], 1),
      (Cons none [Cons (some (1, some [(0, 0), (1, 0)])) [],
        Cons (some (1, some [(0, 0), (1, 0)])) []], 2)] : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [pair_p tt tt,
                   pair_p tt ff,
                   pair_p ff any]) -/
theorem test_bool_pair_split :
    exh_rows ([(Cons none [Cons (some (0, some [(0, 0), (1, 0)])) [],
        Cons (some (0, some [(0, 0), (1, 0)])) []], 0),
      (Cons none [Cons (some (0, some [(0, 0), (1, 0)])) [],
        Cons (some (1, some [(0, 0), (1, 0)])) []], 1),
      (Cons none [Cons (some (1, some [(0, 0), (1, 0)])) [], Any], 2)]
      : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [pair_p nil_p any,
                   pair_p any nil_p,
                   pair_p (cons_p any any) (cons_p any any)]) -/
theorem test_list_pair :
    exh_rows ([(Cons none [Cons (some (0, some [(0, 0), (1, 2)])) [], Any], 0),
      (Cons none [Any, Cons (some (0, some [(0, 0), (1, 2)])) []], 1),
      (Cons none [Cons (some (1, some [(0, 0), (1, 2)])) [Any, Any],
        Cons (some (1, some [(0, 0), (1, 2)])) [Any, Any]], 2)] : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [pair_p green blue,
                   pair_p blue red,
                   pair_p red red,
                   pair_p blue blue,
                   pair_p green red,
                   pair_p red blue,
                   pair_p blue green,
                   pair_p green green,
                   pair_p red green]) -/
theorem test_colour_pair_full :
    exh_rows ([(Cons none [Cons (some (1, some [(0, 0), (1, 0), (2, 0)])) [],
        Cons (some (2, some [(0, 0), (1, 0), (2, 0)])) []], 0),
      (Cons none [Cons (some (2, some [(0, 0), (1, 0), (2, 0)])) [],
        Cons (some (0, some [(0, 0), (1, 0), (2, 0)])) []], 1),
      (Cons none [Cons (some (0, some [(0, 0), (1, 0), (2, 0)])) [],
        Cons (some (0, some [(0, 0), (1, 0), (2, 0)])) []], 2),
      (Cons none [Cons (some (2, some [(0, 0), (1, 0), (2, 0)])) [],
        Cons (some (2, some [(0, 0), (1, 0), (2, 0)])) []], 3),
      (Cons none [Cons (some (1, some [(0, 0), (1, 0), (2, 0)])) [],
        Cons (some (0, some [(0, 0), (1, 0), (2, 0)])) []], 4),
      (Cons none [Cons (some (0, some [(0, 0), (1, 0), (2, 0)])) [],
        Cons (some (2, some [(0, 0), (1, 0), (2, 0)])) []], 5),
      (Cons none [Cons (some (2, some [(0, 0), (1, 0), (2, 0)])) [],
        Cons (some (1, some [(0, 0), (1, 0), (2, 0)])) []], 6),
      (Cons none [Cons (some (1, some [(0, 0), (1, 0), (2, 0)])) [],
        Cons (some (1, some [(0, 0), (1, 0), (2, 0)])) []], 7),
      (Cons none [Cons (some (0, some [(0, 0), (1, 0), (2, 0)])) [],
        Cons (some (1, some [(0, 0), (1, 0), (2, 0)])) []], 8)] : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [triple_p tt any any,
                   triple_p ff tt any,
                   triple_p ff ff tt,
                   triple_p ff ff ff]) -/
theorem test_bool_triple :
    exh_rows ([(Cons none [Cons (some (0, some [(0, 0), (1, 0)])) [], Any, Any], 0),
      (Cons none [Cons (some (1, some [(0, 0), (1, 0)])) [],
        Cons (some (0, some [(0, 0), (1, 0)])) [], Any], 1),
      (Cons none [Cons (some (1, some [(0, 0), (1, 0)])) [],
        Cons (some (1, some [(0, 0), (1, 0)])) [],
        Cons (some (0, some [(0, 0), (1, 0)])) []], 2),
      (Cons none [Cons (some (1, some [(0, 0), (1, 0)])) [],
        Cons (some (1, some [(0, 0), (1, 0)])) [],
        Cons (some (1, some [(0, 0), (1, 0)])) []], 3)] : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [“Cons NONE [Any; ^tt; Any; Any]”,
                   “Cons NONE [Any; ^ff; Any; Any]”]) -/
theorem test_wide_tuple_one_column :
    exh_rows ([(Cons none [Any, Cons (some (0, some [(0, 0), (1, 0)])) [], Any, Any], 0),
      (Cons none [Any, Cons (some (1, some [(0, 0), (1, 0)])) [], Any, Any], 1)]
      : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [pair_p one any,
                   pair_p any tt,
                   pair_p any ff]) -/
theorem test_lit_column_ignored :
    exh_rows ([(Cons none [Lit (.IntLit 1), Any], 0),
      (Cons none [Any, Cons (some (0, some [(0, 0), (1, 0)])) []], 1),
      (Cons none [Any, Cons (some (1, some [(0, 0), (1, 0)])) []], 2)]
      : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [pair_p any “Cons (SOME (0,NONE)) []”,
                   pair_p tt any,
                   pair_p ff any]) -/
theorem test_coverage_from_other_rows :
    exh_rows ([(Cons none [Any, Cons (some (0, none)) []], 0),
      (Cons none [Cons (some (0, some [(0, 0), (1, 0)])) [], Any], 1),
      (Cons none [Cons (some (1, some [(0, 0), (1, 0)])) [], Any], 2)]
      : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [or_p tt ff]) -/
theorem test_or_bool :
    exh_rows ([(.Or (Cons (some (0, some [(0, 0), (1, 0)])) [])
      (Cons (some (1, some [(0, 0), (1, 0)])) []), 0)] : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [or_p red green, blue]) -/
theorem test_or_colour :
    exh_rows ([(.Or (Cons (some (0, some [(0, 0), (1, 0), (2, 0)])) [])
        (Cons (some (1, some [(0, 0), (1, 0), (2, 0)])) []), 0),
      (Cons (some (2, some [(0, 0), (1, 0), (2, 0)])) [], 1)] : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [wrap_p (or_p red green), wrap_p blue]) -/
theorem test_or_in_argument :
    exh_rows ([(Cons (some (0, some [(0, 1)]))
        [.Or (Cons (some (0, some [(0, 0), (1, 0), (2, 0)])) [])
          (Cons (some (1, some [(0, 0), (1, 0), (2, 0)])) [])], 0),
      (Cons (some (0, some [(0, 1)]))
        [Cons (some (2, some [(0, 0), (1, 0), (2, 0)])) []], 1)] : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [or_p nil_p (cons_p any any)]) -/
theorem test_or_list :
    exh_rows ([(.Or (Cons (some (0, some [(0, 0), (1, 2)])) [])
      (Cons (some (1, some [(0, 0), (1, 2)])) [Any, Any]), 0)] : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [or_p (pair_p tt any)
                        (or_p (pair_p any tt) (pair_p ff ff))]) -/
theorem test_or_whole_matrix :
    exh_rows ([(.Or (Cons none [Cons (some (0, some [(0, 0), (1, 0)])) [], Any])
      (.Or (Cons none [Any, Cons (some (0, some [(0, 0), (1, 0)])) []])
        (Cons none [Cons (some (1, some [(0, 0), (1, 0)])) [],
          Cons (some (1, some [(0, 0), (1, 0)])) []])), 0)] : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [pair_p (or_p red green) any,
                   pair_p blue tt,
                   pair_p blue ff]) -/
theorem test_or_column :
    exh_rows ([(Cons none [.Or (Cons (some (0, some [(0, 0), (1, 0), (2, 0)])) [])
          (Cons (some (1, some [(0, 0), (1, 0), (2, 0)])) []), Any], 0),
      (Cons none [Cons (some (2, some [(0, 0), (1, 0), (2, 0)])) [],
        Cons (some (0, some [(0, 0), (1, 0)])) []], 1),
      (Cons none [Cons (some (2, some [(0, 0), (1, 0), (2, 0)])) [],
        Cons (some (1, some [(0, 0), (1, 0)])) []], 2)] : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [ref_p any]) -/
theorem test_ref_any : exh_rows ([(Ref Any, 0)] : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [ref_p tt, ref_p ff]) -/
theorem test_ref_bool :
    exh_rows ([(Ref (Cons (some (0, some [(0, 0), (1, 0)])) []), 0),
      (Ref (Cons (some (1, some [(0, 0), (1, 0)])) []), 1)] : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [pair_p (ref_p any) any]) -/
theorem test_ref_in_tuple :
    exh_rows ([(Cons none [Ref Any, Any], 0)] : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [ref_p (pair_p any (ref_p any))]) -/
theorem test_ref_nested :
    exh_rows ([(Ref (Cons none [Any, Ref Any]), 0)] : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [tt, tt, ff, tt]) -/
theorem test_duplicate_rows :
    exh_rows ([(Cons (some (0, some [(0, 0), (1, 0)])) [], 0),
      (Cons (some (0, some [(0, 0), (1, 0)])) [], 1),
      (Cons (some (1, some [(0, 0), (1, 0)])) [], 2),
      (Cons (some (0, some [(0, 0), (1, 0)])) [], 3)] : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [any, tt]) -/
theorem test_rows_after_any :
    exh_rows ([(Any, 0), (Cons (some (0, some [(0, 0), (1, 0)])) [], 1)]
      : List (pat × Nat)) := by simp

/- HOL4: exh_rows ^(rows [nil_p,
                   cons_p any any,
                   cons_p nil_p nil_p]) -/
theorem test_redundant_last_row :
    exh_rows ([(Cons (some (0, some [(0, 0), (1, 2)])) [], 0),
      (Cons (some (1, some [(0, 0), (1, 2)])) [Any, Any], 1),
      (Cons (some (1, some [(0, 0), (1, 2)]))
        [Cons (some (0, some [(0, 0), (1, 2)])) [],
         Cons (some (0, some [(0, 0), (1, 2)])) []], 2)] : List (pat × Nat)) := by simp

/- HOL4: ~exh_rows ^(rows []) -/
theorem test_not_empty : ¬ exh_rows ([] : List (pat × Nat)) := by simp

/- HOL4: ~exh_rows ^(rows [tt]) -/
theorem test_not_missing_ctor :
    ¬ exh_rows ([(Cons (some (0, some [(0, 0), (1, 0)])) [], 0)] : List (pat × Nat)) := by simp

/- HOL4: ~exh_rows ^(rows [zero, one]) -/
theorem test_not_literals :
    ¬ exh_rows ([(Lit (.IntLit 0), 0), (Lit (.IntLit 1), 1)] : List (pat × Nat)) := by simp

/- HOL4: ~exh_rows ^(rows [“Cons (SOME (0,NONE)) []”, “Cons (SOME (1,NONE)) []”]) -/
theorem test_not_no_sibs :
    ¬ exh_rows ([(Cons (some (0, none)) [], 0), (Cons (some (1, none)) [], 1)]
      : List (pat × Nat)) := by simp

/- HOL4: ~exh_rows ^(rows [“Cons (SOME (5,^bsib)) []”]) -/
theorem test_not_bogus_tag :
    ¬ exh_rows ([(Cons (some (5, some [(0, 0), (1, 0)])) [], 0)] : List (pat × Nat)) := by simp

/- HOL4: ~exh_rows ^(rows [pair_p tt tt, pair_p ff ff]) -/
theorem test_not_bool_pair :
    ¬ exh_rows ([(Cons none [Cons (some (0, some [(0, 0), (1, 0)])) [],
        Cons (some (0, some [(0, 0), (1, 0)])) []], 0),
      (Cons none [Cons (some (1, some [(0, 0), (1, 0)])) [],
        Cons (some (1, some [(0, 0), (1, 0)])) []], 1)] : List (pat × Nat)) := by simp

/- HOL4: ~exh_rows ^(rows [pair_p tt any, pair_p any tt]) -/
theorem test_not_bool_pair_diag :
    ¬ exh_rows ([(Cons none [Cons (some (0, some [(0, 0), (1, 0)])) [], Any], 0),
      (Cons none [Any, Cons (some (0, some [(0, 0), (1, 0)])) []], 1)]
      : List (pat × Nat)) := by simp

/- HOL4: ~exh_rows ^(rows [pair_p tt any,
                    pair_p any tt,
                    pair_p ff tt]) -/
theorem test_not_bool_pair_almost :
    ¬ exh_rows ([(Cons none [Cons (some (0, some [(0, 0), (1, 0)])) [], Any], 0),
      (Cons none [Any, Cons (some (0, some [(0, 0), (1, 0)])) []], 1),
      (Cons none [Cons (some (1, some [(0, 0), (1, 0)])) [],
        Cons (some (0, some [(0, 0), (1, 0)])) []], 2)] : List (pat × Nat)) := by simp

/- HOL4: ~exh_rows ^(rows [nil_p, cons_p any nil_p]) -/
theorem test_not_list :
    ¬ exh_rows ([(Cons (some (0, some [(0, 0), (1, 2)])) [], 0),
      (Cons (some (1, some [(0, 0), (1, 2)]))
        [Any, Cons (some (0, some [(0, 0), (1, 2)])) []], 1)] : List (pat × Nat)) := by simp

/- HOL4: ~exh_rows ^(rows [pair_p nil_p any,
                    pair_p (cons_p any any) nil_p]) -/
theorem test_not_list_pair :
    ¬ exh_rows ([(Cons none [Cons (some (0, some [(0, 0), (1, 2)])) [], Any], 0),
      (Cons none [Cons (some (1, some [(0, 0), (1, 2)])) [Any, Any],
        Cons (some (0, some [(0, 0), (1, 2)])) []], 1)] : List (pat × Nat)) := by simp

/- HOL4: ~exh_rows ^(rows [none_p, some_p nil_p]) -/
theorem test_not_option_of_list :
    ¬ exh_rows ([(Cons (some (0, some [(0, 0), (1, 1)])) [], 0),
      (Cons (some (1, some [(0, 0), (1, 1)]))
        [Cons (some (0, some [(0, 0), (1, 2)])) []], 1)] : List (pat × Nat)) := by simp

/- HOL4: ~exh_rows ^(rows [ref_p tt]) -/
theorem test_not_ref :
    ¬ exh_rows ([(Ref (Cons (some (0, some [(0, 0), (1, 0)])) []), 0)]
      : List (pat × Nat)) := by simp

/- HOL4: ~exh_rows ^(rows [or_p red green]) -/
theorem test_not_or :
    ¬ exh_rows ([(.Or (Cons (some (0, some [(0, 0), (1, 0), (2, 0)])) [])
      (Cons (some (1, some [(0, 0), (1, 0), (2, 0)])) []), 0)] : List (pat × Nat)) := by simp

/- HOL4: ~exh_rows ^(rows [leaf_p,
                    node_p leaf_p any any,
                    node_p (node_p any any any) any leaf_p]) -/
theorem test_not_tree :
    ¬ exh_rows ([(Cons (some (0, some [(0, 0), (1, 3)])) [], 0),
      (Cons (some (1, some [(0, 0), (1, 3)]))
        [Cons (some (0, some [(0, 0), (1, 3)])) [], Any, Any], 1),
      (Cons (some (1, some [(0, 0), (1, 3)]))
        [Cons (some (1, some [(0, 0), (1, 3)])) [Any, Any, Any], Any,
         Cons (some (0, some [(0, 0), (1, 3)])) []], 2)] : List (pat × Nat)) := by simp

end pattern_exh_tests
