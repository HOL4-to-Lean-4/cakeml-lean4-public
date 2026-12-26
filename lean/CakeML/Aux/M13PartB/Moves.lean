import CakeML.Compiler.Backend.WordToWord
import CakeML.Compiler.Backend.Semantics.WordConvs

open Classical HOL wordLang word_alloc wordConvs
noncomputable section
namespace Aux.M13PartB

inductive MovesOnly : wordLang.prog → Prop
  | skip : MovesOnly .Skip
  | move (n xs) : MovesOnly (.Move n xs)
  | const (r w) : MovesOnly (.Inst (.Const r w))
  | seq {p q} : MovesOnly p → MovesOnly q → MovesOnly (.Seq p q)

theorem moves_properties {p : wordLang.prog} (hp : MovesOnly p) (P : wordLang.prog → Prop) (n : Nat) :
    extract_labels p = [] ∧ word_get_code_labels p = HOL.EMPTY ∧
    word_good_handlers n p ∧ flat_exp_conventions p ∧ wf_cutsets p ∧ not_created_subprogs P p := by
  induction hp <;> simp_all [extract_labels, word_get_code_labels, get_code_labels,
    word_good_handlers, good_handlers, flat_exp_conventions, wf_cutsets, not_created_subprogs,
    HOL.UNION, HOL.EMPTY]
  funext x
  exact propext ⟨fun h => h.elim id id, fun h => Or.inl h⟩

theorem fake_seq_moves (ls : List Nat) : MovesOnly (HOL.FOLDR Seq .Skip (MAP fake_move ls)) := by
  induction ls with
  | nil => exact .skip
  | cons x xs ih => exact .seq (.const x 0) ih

theorem fake_moves_moves (prio) (ls : List Nat) (a b : HOL.num_map Nat) (c : Nat) :
    MovesOnly (fake_moves prio ls a b c).1 ∧ MovesOnly (fake_moves prio ls a b c).2.1 := by
  induction ls with
  | nil => exact ⟨.skip, .skip⟩
  | cons x xs ih =>
    simp only [fake_moves]
    rcases h : fake_moves prio xs a b c with ⟨l,r,n,s,t⟩
    simp only [h] at ih
    simp only at *
    split <;> rename_i hl
    all_goals try (split)
    all_goals simp only
    all_goals first
      | exact ih
      | exact ⟨.seq ih.1 (.const _ 0), .seq ih.2 (.move _ _)⟩
      | exact ⟨.seq ih.1 (.move _ _), .seq ih.2 (.const _ 0)⟩

theorem reconcile_moves {α : Type} (a b : HOL.num_map Nat) (ns : HOL.num_map α) :
    MovesOnly (ssa_reconcile a b ns) := by
  unfold ssa_reconcile
  dsimp only
  split
  · exact .skip
  · exact .move _ _

theorem setup_ssa_moves (bits n v : Nat) (p : wordLang.prog) :
    MovesOnly (setup_ssa bits n v p).1 := by
  unfold setup_ssa
  dsimp only
  rcases list_next_var_rename (even_list n) LN v with ⟨xs,s,k⟩
  exact .move _ _

theorem rename_move_moves (ssa : HOL.num_map Nat) (n : Nat) (ls : List Nat) :
    MovesOnly (list_next_var_rename_move ssa n ls).1 := by
  unfold list_next_var_rename_move
  dsimp only
  rcases list_next_var_rename ls ssa n with ⟨xs,s,k⟩
  exact .move _ _

theorem loop_setup_moves (names exits : HOL.num_map Unit) (ssa : HOL.num_map Nat) (n : Nat) :
    MovesOnly (loop_setup names exits ssa n).1 := by
  unfold loop_setup
  dsimp only
  generalize list_next_var_rename _ ssa n = t
  rcases t with ⟨xs,s,k⟩
  dsimp only
  generalize hr : list_next_var_rename_move s k _ = t
  rcases t with ⟨p,s',k'⟩
  have hp := rename_move_moves s k ((sptree.toAList (sptree.union names exits)).map Prod.fst |>.filter (fun v => (sptree.lookup v ssa).isSome))
  rw [hr] at hp
  exact .seq (fake_seq_moves xs) hp

end Aux.M13PartB
