import CakeML.Aux.M13PartB.Ssa
import CakeML.Aux.M3PartA.Unification

open Classical HOL wordLang word_alloc wordConvs
noncomputable section
namespace Aux.M13PartB

theorem union_empty_right {α : Type} (s : HOL.set α) : HOL.UNION s HOL.EMPTY = s := by
  funext x; simp [HOL.UNION, HOL.EMPTY]

theorem union_empty_left {α : Type} (s : HOL.set α) : HOL.UNION HOL.EMPTY s = s := by
  funext x; simp [HOL.UNION, HOL.EMPTY]

theorem wf_fromAList {α : Type} (l : List (Nat × α)) : sptree.wf (sptree.fromAList l) := by
  induction l with
  | nil => exact trivial
  | cons p l ih => exact Aux.M3PartA.wf_insert p.2 p.1 _ ih

theorem wf_apply_key {α : Type} (f : Nat → Nat) (t : HOL.num_map α) : sptree.wf (apply_nummap_key f t) :=
  wf_fromAList _

theorem wf_apply_keys {α β : Type} (f : Nat → Nat) (t : HOL.num_map α × HOL.num_map β) :
    wf_names (apply_nummaps_key f t) := ⟨wf_fromAList _, wf_fromAList _⟩

/-- `q` keeps all the syntactic conventions of `p`, and its cutsets are well-formed. -/
def Good (p q : wordLang.prog) : Prop :=
  extract_labels q = extract_labels p ∧ get_code_labels q = get_code_labels p ∧
  (∀ n, good_handlers n q ↔ good_handlers n p) ∧
  (flat_exp_conventions p → flat_exp_conventions q) ∧ wf_cutsets q ∧
  ∀ P, not_created_subprogs P p → not_created_subprogs P q

theorem Good.pre {p q m : wordLang.prog} (hm : MovesOnly m) (h : Good p q) : Good p (.Seq m q) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have a := moves_properties hm (fun _ => True) 0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [extract_labels, a.1, h1]
  · have e : get_code_labels m = HOL.EMPTY := a.2.1
    simp only [get_code_labels, e, h2, union_empty_left]
  · intro n
    have e : good_handlers n m := (moves_properties hm (fun _ => True) n).2.2.1
    simp only [good_handlers, e, h3, true_and]
  · intro h; exact ⟨a.2.2.2.1, h4 h⟩
  · exact ⟨a.2.2.2.2.1, h5⟩
  · intro P h; exact ⟨(moves_properties hm P 0).2.2.2.2.2, h6 P h⟩

theorem Good.post {p q m : wordLang.prog} (hm : MovesOnly m) (h : Good p q) : Good p (.Seq q m) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have a := moves_properties hm (fun _ => True) 0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [extract_labels, a.1, h1]
  · have e : get_code_labels m = HOL.EMPTY := a.2.1
    simp only [get_code_labels, e, h2, union_empty_right]
  · intro n
    have e : good_handlers n m := (moves_properties hm (fun _ => True) n).2.2.1
    simp only [good_handlers, e, h3, and_true]
  · intro h; exact ⟨h4 h, a.2.2.2.1⟩
  · exact ⟨h5, a.2.2.2.2.1⟩
  · intro P h; exact ⟨h6 P h, (moves_properties hm P 0).2.2.2.2.2⟩

theorem Good.seq {p q p' q' : wordLang.prog} (h : Good p p') (g : Good q q') :
    Good (.Seq p q) (.Seq p' q') := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := g
  refine ⟨?_, ?_, ?_, ?_, ⟨h5, g5⟩, ?_⟩
  · simp only [extract_labels, h1, g1]
  · simp only [get_code_labels, h2, g2]
  · intro n; simp only [good_handlers, h3, g3]
  · intro h; exact ⟨h4 h.1, g4 h.2⟩
  · intro P h; exact ⟨h6 P h.1, g6 P h.2⟩

theorem Good.ifs {p q p' q' : wordLang.prog} (c r i r' i') (h : Good p p') (g : Good q q') :
    Good (.If c r i p q) (.If c r' i' p' q') := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := g
  refine ⟨?_, ?_, ?_, ?_, ⟨h5, g5⟩, ?_⟩
  · simp only [extract_labels, h1, g1]
  · simp only [get_code_labels, h2, g2]
  · intro n; simp only [good_handlers, h3, g3]
  · intro h; exact ⟨h4 h.1, g4 h.2⟩
  · intro P h; exact ⟨h6 P h.1, g6 P h.2⟩

theorem Good.mt {p p' : wordLang.prog} (h : Good p p') : Good (.MustTerminate p) (.MustTerminate p') := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  intro P h; exact ⟨h.1, h6 P h.2⟩

theorem Good.loop {p p' : wordLang.prog} (n e n' e') (hn : sptree.wf n') (he : sptree.wf e')
    (h : Good p p') : Good (.Loop n p e) (.Loop n' p' e') := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3, h4, ⟨hn, he, h5⟩, h6⟩

theorem Good.callN {p p' : wordLang.prog} (v s v' s' l1 l2 d a a') (hs : wf_names s') (h : Good p p') :
    Good (.Call (some (v, s, p, l1, l2)) d a none) (.Call (some (v', s', p', l1, l2)) d a' none) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [extract_labels, h1]
  · simp only [get_code_labels, h2]
  · intro n; simp only [good_handlers, h3]
  · simp only [flat_exp_conventions]; exact fun h => ⟨h4 h.1, h.2⟩
  · simp only [wf_cutsets]; exact ⟨hs, h5, trivial⟩
  · intro P; simp only [not_created_subprogs]; exact fun h => ⟨h.1, h6 P h.2.1, trivial⟩

theorem Good.callS {p p' q q' : wordLang.prog} (v s v' s' l1 l2 d a a' w w' m1 m2) (hs : wf_names s')
    (h : Good p p') (g : Good q q') :
    Good (.Call (some (v, s, p, l1, l2)) d a (some (w, q, m1, m2)))
      (.Call (some (v', s', p', l1, l2)) d a' (some (w', q', m1, m2))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := g
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [extract_labels, h1, g1]
  · simp only [get_code_labels, h2, g2]
  · intro n; simp only [good_handlers, h3, g3]
  · simp only [flat_exp_conventions]; exact fun h => ⟨h4 h.1, g4 h.2⟩
  · simp only [wf_cutsets]; exact ⟨hs, h5, g5⟩
  · intro P; simp only [not_created_subprogs]; exact fun h => ⟨h.1, h6 P h.2.1, h.2.2.1, g6 P h.2.2.2⟩

theorem fix_moves (prio) (a b : HOL.num_map Nat) (n : Nat) :
    MovesOnly (fix_inconsistencies prio a b n).1 ∧ MovesOnly (fix_inconsistencies prio a b n).2.1 := by
  unfold fix_inconsistencies
  dsimp only
  generalize merge_moves _ a b n = t
  rcases t with ⟨l, r, m, s, t⟩
  have h := fake_moves_moves prio ((sptree.toAList (sptree.union a b)).map Prod.fst) s t m
  exact ⟨.seq (.move _ _) h.1, .seq (.move _ _) h.2⟩

theorem ssa_inst_good (bits : Nat) (i : asm.inst) (ssa : HOL.num_map Nat) (na : Nat) :
    Good (.Inst i) (ssa_cc_trans_inst bits i ssa na).1 := by
  fun_cases ssa_cc_trans_inst bits i ssa na <;>
    simp_all [next_var_rename, Good, not_created_subprogs, extract_labels,
      get_code_labels, good_handlers, flat_exp_conventions, wf_cutsets, union_empty_left]

theorem flat_share (op op' : asm.memop) (v v' : Nat) (e : wordLang.exp) (t : HOL.num_map Nat) :
    flat_exp_conventions (.ShareInst op v e) →
      flat_exp_conventions (.ShareInst op' v' (ssa_cc_trans_exp t e)) := by
  intro h
  unfold flat_exp_conventions at h
  split at h <;> simp_all [ssa_cc_trans_exp, flat_exp_conventions]

theorem flat_set (s : stackLang.store_name) (e : wordLang.exp) (t : HOL.num_map Nat) :
    flat_exp_conventions (.Set s e) → flat_exp_conventions (.Set s (ssa_cc_trans_exp t e)) := by
  intro h
  cases e <;> simp_all [ssa_cc_trans_exp, flat_exp_conventions]

syntax "good_leaf" : tactic
macro_rules
  | `(tactic| good_leaf) => `(tactic| simp_all [Good, not_created_subprogs, extract_labels,
      get_code_labels, good_handlers, flat_exp_conventions, wf_cutsets, wf_apply_keys])

theorem ssa_good (bits : Nat) : ∀ (p : wordLang.prog) (ssa : HOL.num_map Nat) (na : Nat)
    (lt : List (HOL.num_map Nat × HOL.num_map Unit × HOL.num_map Unit)),
    Good p (ssa_cc_trans bits p ssa na lt).1
  | .Skip, ssa, na, lt => by rw [ssa_cc_trans]; good_leaf
  | .Move _ _, ssa, na, lt => by rw [ssa_cc_trans]; good_leaf
  | .StoreConsts a b c d ws, ssa, na, lt => by
      rw [ssa_cc_trans]
      exact .pre (.move _ _) (.post (.move _ _) (by good_leaf))
  | .Inst i, ssa, na, lt => by rw [ssa_cc_trans]; exact ssa_inst_good bits i ssa na
  | .Assign _ _, ssa, na, lt => by rw [ssa_cc_trans]; good_leaf
  | .Get _ _, ssa, na, lt => by rw [ssa_cc_trans]; good_leaf
  | .Store _ _, ssa, na, lt => by rw [ssa_cc_trans]; good_leaf
  | .Seq p q, ssa, na, lt => by
      rw [ssa_cc_trans]
      exact .seq (ssa_good bits p ssa na lt) (ssa_good bits q _ _ lt)
  | .MustTerminate p, ssa, na, lt => by
      rw [ssa_cc_trans]
      exact .mt (ssa_good bits p ssa na lt)
  | .If c r i p q, ssa, na, lt => by
      cases i <;> rw [ssa_cc_trans] <;>
      exact .ifs _ _ _ _ _ (.post (fix_moves _ _ _ _).1 (ssa_good bits p ssa na lt))
        (.post (fix_moves _ _ _ _).2 (ssa_good bits q ssa _ lt))
  | .Alloc n s, ssa, na, lt => by
      rw [ssa_cc_trans]
      exact .pre (rename_move_moves _ _ _) (.pre (.move _ _) (.post (rename_move_moves _ _ _) (by good_leaf)))
  | .Raise _, ssa, na, lt => by rw [ssa_cc_trans]; exact .pre (.move _ _) (by good_leaf)
  | .OpCurrHeap _ _ _, ssa, na, lt => by rw [ssa_cc_trans]; good_leaf
  | .Return _ _, ssa, na, lt => by rw [ssa_cc_trans]; exact .pre (.move _ _) (by good_leaf)
  | .Tick, ssa, na, lt => by rw [ssa_cc_trans]; good_leaf
  | .Set s e, ssa, na, lt => by
      rw [ssa_cc_trans]
      have h := flat_set s e ssa
      refine ⟨rfl, rfl, fun _ => Iff.rfl, h, trivial, fun _ h => h⟩
  | .LocValue _ _, ssa, na, lt => by rw [ssa_cc_trans]; good_leaf
  | .Install _ _ _ _ _ s, ssa, na, lt => by
      rw [ssa_cc_trans]
      exact .pre (rename_move_moves _ _ _) (.pre (.move _ _)
        (.post (.seq (.move _ _) (rename_move_moves _ _ _)) (by good_leaf)))
  | .DataBufferWrite _ _, ssa, na, lt => by rw [ssa_cc_trans]; good_leaf
  | .FFI _ _ _ _ _ s, ssa, na, lt => by
      rw [ssa_cc_trans]
      exact .pre (rename_move_moves _ _ _) (.pre (.move _ _) (.post (rename_move_moves _ _ _) (by good_leaf)))
  | .Call none d a h, ssa, na, lt => by
      rw [ssa_cc_trans]
      refine .pre (.move _ _) ?_
      rcases h with _ | ⟨w, q, m1, m2⟩ <;>
        exact ⟨rfl, rfl, fun _ => Iff.rfl, id, trivial, fun _ => id⟩
  | .Call (some (v, s, p, l1, l2)) d a none, ssa, na, lt => by
      rw [ssa_cc_trans]
      exact .pre (rename_move_moves _ _ _) (.pre (.move _ _) (.callN _ _ _ _ _ _ _ _ _ (wf_apply_keys _ _)
        (.pre (rename_move_moves _ _ _) (.pre (.move _ _) (ssa_good bits p _ _ lt)))))
  | .Call (some (v, s, p, l1, l2)) d a (some (w, q, m1, m2)), ssa, na, lt => by
      rw [ssa_cc_trans]
      exact .pre (rename_move_moves _ _ _) (.pre (.move _ _) (.callS _ _ _ _ _ _ _ _ _ _ _ _ _ (wf_apply_keys _ _)
        (.post (fix_moves _ _ _ _).1 (.pre (rename_move_moves _ _ _) (.pre (.move _ _) (ssa_good bits p _ _ lt))))
        (.post (fix_moves _ _ _ _).2 (.pre (rename_move_moves _ _ _) (.pre (.move _ _) (ssa_good bits q _ _ lt))))))
  | .ShareInst op v e, ssa, na, lt => by
      rw [ssa_cc_trans]
      dsimp only
      split
      · exact ⟨rfl, rfl, fun _ => Iff.rfl, flat_share _ _ _ _ _ _, trivial, fun _ h => h⟩
      · exact ⟨rfl, rfl, fun _ => Iff.rfl, flat_share _ _ _ _ _ _, trivial, fun _ h => h⟩
  | .Loop n p e, ssa, na, lt => by
      rw [ssa_cc_trans]
      refine .pre (loop_setup_moves n e ssa na) (.loop _ _ _ _ (wf_apply_key _ _) (wf_apply_key _ _) ?_)
      split
      · exact ssa_good bits p _ _ _
      · exact .post (reconcile_moves _ _ _) (ssa_good bits p _ _ _)
  | .Break n, ssa, na, lt => by
      rw [ssa_cc_trans]
      cases oEL n lt with
      | none => good_leaf
      | some t =>
        dsimp only
        split
        · good_leaf
        · exact .pre (reconcile_moves _ _ _) (by good_leaf)
  | .Continue n, ssa, na, lt => by
      rw [ssa_cc_trans]
      cases oEL n lt with
      | none => good_leaf
      | some t =>
        dsimp only
        split
        · good_leaf
        · exact .pre (reconcile_moves _ _ _) (by good_leaf)
  | .PtrEq _ _ _ _ _, ssa, na, lt => by rw [ssa_cc_trans]; good_leaf

end Aux.M13PartB
