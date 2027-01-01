import CakeML.Translator.CodeProofTac
import CakeML.Compiler.Dafny.Translation.Generated.DafnyCompilerProg
import CakeML.Basis.BasisProg
import CakeML.Compiler.Dafny.SexpToDafny
import CakeML.Compiler.Scheme.Translation.Proofs.SchemeSides
import CakeML.Aux.M7PartE.SexpCerts
import CakeML.Basis.CharProgSaved
import CakeML.Basis.DoubleProgSaved
import CakeML.Basis.IntProgSaved
import CakeML.Basis.ListProgSaved
import CakeML.Basis.MapProgSaved
import CakeML.Basis.MlbasicsProgSaved
import CakeML.Basis.OptionProgSaved
import CakeML.Basis.PrettyPrinterProgSaved
import CakeML.Basis.RatProgSaved
import CakeML.Basis.RuntimeProgSaved
import CakeML.Basis.SetProgSaved
import CakeML.Basis.StringProgSaved
import CakeML.Basis.VectorProgSaved
import CakeML.Basis.Word64ProgSaved
import CakeML.Basis.Word8ProgSaved
import CakeML.Translator.StdPreludeSaved
/-! What the proofs about the code of the Dafny and Scheme front ends start from: the relation of each type and the tactics for side conditions. -/
set_option linter.all false
code_rel mlstring.mlstring ml_translator.STRING_TYPE
code_rel List ml_translator.LIST_TYPE
code_rel Prod ml_translator.PAIR_TYPE
code_rel Sum std_prelude.SUM_TYPE
code_rel Option std_prelude.OPTION_TYPE
code_rel Nat ml_translator.NUM
code_rel HOL.char ml_translator.CHAR
code_eq Aux.M7PartE.sexp_list
code_eq Aux.M7PartE.ast_t_list
code_eq Aux.M7PartE.pat_list
code_eq Aux.M7PartE.shape_list
code_eq Aux.M7PartE.exp_list
code_eq Aux.M7PartE.exp_pes
code_eq Aux.M7PartE.dec_list
/-- types whose values can be compared -/
macro "eq_side" : tactic => `(tactic| first
  | exact Aux.M16PartZ.equality Aux.M16PartZ.goodSTRING | exact Aux.M16PartZ.equality Aux.M16PartZ.goodCHAR | exact Aux.M16PartZ.equality Aux.M16PartZ.goodNUM | exact Aux.M16PartZ.equality Aux.M16PartZ.goodINT
  | exact Aux.M16PartZ.equality (Aux.M16PartZ.goodList Aux.M16PartZ.goodSTRING) | exact Aux.M16PartZ.equality (Aux.M16PartZ.goodList Aux.M16PartZ.goodCHAR)
  | exact scheme_compilerProg.equality_VAL | exact Aux.M16PartZ.equality (Aux.M16PartZ.goodList scheme_compilerProg.goodVAL))
/-- the side conditions that `code_proof` leaves -/
syntax "front_side" : tactic
macro_rules | `(tactic| front_side) => `(tactic| all_goals first
  | infer_instance | assumption | omega | exact ⟨[]⟩ | exact ⟨default⟩ | eq_side
  | ((try subst_vars); (try simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec] at *); omega) | ((try subst_vars); simp at *; omega)
  | ((try have h1 := scheme_compilerProg.size_unzip (by assumption)); (try subst_vars); simp at *; omega) | skip)
/-- the readers of S-expressions: what a reader returns is smaller than what it reads -/
macro "sexp_side" : tactic => `(tactic| all_goals (
  (try have h1 := sexp_to_dafny.Aux.split_lt (by assumption))
  (try have h2 := sexp_to_dafny.Aux.dest1_lt (by assumption))
  (try have h3 := sexp_to_dafny.Aux.dest2_lt (by assumption))
  (try have h4 := sexp_to_dafny.Aux.dest3_lt (by assumption))
  (try have h5 := sexp_to_dafny.Aux.dest5_lt (by assumption))
  (try have h6 := sexp_to_dafny.Aux.dest_expr_lt (by assumption))
  (try simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec] at *)
  first | omega | skip))
/-- what a Scheme function needs of its arguments, and when a row of a `match` can't be reached -/
macro "scheme_pre" : tactic => `(tactic| first
  | exact scheme_compilerProg.read_word_side_step (by assumption) | exact scheme_compilerProg.read_num_side_step (by assumption) (by assumption) (by assumption)
  | exact scheme_compilerProg.read_num_side_le (by assumption) (by assumption) | exact scheme_compilerProg.read_num_side_digits _ _ | exact scheme_compilerProg.read_word_side_cons _ _
  | exact scheme_compilerProg.lex_side_ok _ _ | exact scheme_compilerProg.lexer_side_ok _
  | exact scheme_compilerProg.cons_ast_side_ok _ | exact scheme_compilerProg.cons_ast_list_side_ok _ | exact scheme_compilerProg.cons_ast_bindings_side_ok _
  | exact scheme_compilerProg.parse_1_side_open (by assumption) | exact scheme_compilerProg.parse_1_side_close (by assumption) | exact scheme_compilerProg.parse_1_side_dot (by assumption)
  | exact scheme_compilerProg.parse_1_side_num (by assumption) | exact scheme_compilerProg.parse_1_side_plus (by assumption) | exact scheme_compilerProg.parse_1_side_minus (by assumption)
  | exact scheme_compilerProg.parse_1_side_times (by assumption) | exact scheme_compilerProg.parse_1_side_bool (by assumption) | exact scheme_compilerProg.parse_1_side_word (by assumption)
  | exact scheme_compilerProg.read_word_side_nil (by assumption) | exact scheme_compilerProg.read_num_side_nil (by assumption) | exact scheme_compilerProg.parse_1_side_quote (by assumption)
  | exact ((‹ml_translator.PRECONDITION (scheme_compilerProg.parse_to_ast_side _)› _).2 (by assumption) scheme_values.v.Nil).1
  | exact (‹ml_translator.PRECONDITION (scheme_compilerProg.compile_side _)› default).1
  | exact (‹ml_translator.PRECONDITION (scheme_compilerProg.compile_side _)› _).2 (by assumption) _ (by assumption)
  | exact ⟨scheme_compilerProg.nonnil (by assumption), scheme_compilerProg.equality_VAL⟩
  | exact ⟨by simp [ml_translator.PRECONDITION], scheme_compilerProg.equality_VAL⟩ | contradiction)
/-- sizes: a recursive call has a smaller argument than the call before -/
macro "scheme_size" : tactic => `(tactic| (
  have hm := ‹_ < _ + 1›
  first
  | (refine Nat.lt_of_le_of_lt (scheme_compilerProg.size_snd _) ?_; simp at hm ⊢; omega)
  | (refine Nat.lt_of_le_of_lt (scheme_compilerProg.cpsW_le _) ?_; simp [scheme_compilerProg.cpsW] at hm ⊢; omega)
  | (simp [scheme_compilerProg.cpsW, scheme_compilerProg.size_sets] at hm ⊢; omega)
  | (refine Nat.lt_of_lt_of_le ?_ (Nat.le_of_lt_succ hm); clear hm
     first
     | exact Nat.lt_succ_self _ | exact Nat.lt_succ_of_le (scheme_parsing.Aux.end_line_le _) | exact scheme_parsing.Aux.read_bool_lt (by assumption)
     | exact scheme_parsing.Aux.read_num_lt _ _ _ _ _ _ _ _ _ (by assumption) | exact scheme_parsing.Aux.read_word_lt _ _ _ _ (by assumption) | cons_size)))
/-- the Scheme front end -/
macro "scheme_side" : tactic => `(tactic| all_goals first
  | infer_instance | assumption | omega | exact ⟨[]⟩ | exact ⟨default⟩ | eq_side | scheme_pre | scheme_size
  | ((try subst_vars); simp at *; omega) | skip)
