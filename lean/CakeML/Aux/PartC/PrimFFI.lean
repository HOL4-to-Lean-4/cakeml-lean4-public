import CakeML.Aux.PartC.DoApp

namespace evaluateProps
open HOL mlstring ast «namespace» ffi semanticPrimitives
noncomputable section
open Classical

set_option maxHeartbeats 5000000 in
theorem Aux.nonffi_copy {α β : Type} {refs refs' : List (store_v v)} {f f' : ffi_state α}
    {op : ast.op} {vs : List v} {r : result v v} (h : do_app (refs,f) op vs = some ((refs',f'),r))
    (hn : ¬∃ n, op = FFI n) (g : ffi_state β) :
    f' = f ∧ do_app (refs,g) op vs = some ((refs',g),r) := by
  rw [do_app.eq_def] at h ⊢
  dsimp only at h ⊢
  delta do_app.match_37 at h ⊢
  dsimp only at h ⊢
  cases op <;> unfold do_app._sparseCasesOn_37 at h ⊢ <;> dsimp only at h ⊢
  all_goals try exact False.elim (hn ⟨_,rfl⟩)
  all_goals try (rw [thunk_op.eq_def] at h ⊢; dsimp only at h ⊢)
  all_goals sc_elim
  all_goals cases h
  all_goals refine ⟨rfl,?_⟩
  all_goals try rfl
  all_goals simp_all [pmatch_list._sparseCasesOn_3, pmatch_list._sparseCasesOn_4,
    pmatch._sparseCasesOn_3, pmatch._sparseCasesOn_5,
    lit_same_type._sparseCasesOn_1, lit_same_type._sparseCasesOn_2, lit_same_type._sparseCasesOn_3,
    lit_same_type._sparseCasesOn_4, do_eq._sparseCasesOn_2, store_alloc]
  all_goals grind

theorem Aux.assign_bytes {refs : List (store_v v)} {n : Nat} {ws : List word8}
    (h : store_lookup n refs = some (W8array ws)) (ys : List word8) :
    store_assign n (W8array ys) refs = some (LUPDATE (W8array ys) n refs) := by
  unfold store_lookup at h
  split at h
  · simp only [Option.some.injEq] at h
    simp [store_assign, *, store_v_same_type]
  · cases h

theorem Aux.ffi_defined {α β : Type} {refs refs' : List (store_v v)} {f f' : ffi_state α}
    {n : mlstring} {vs : List v} {r : result v v} (h : do_app (refs,f) (FFI n) vs = some ((refs',f'),r))
    (g : ffi_state β) : do_app (refs,g) (FFI n) vs ≠ none := by
  rw [do_app.eq_def] at h ⊢
  dsimp only at h ⊢
  delta do_app.match_37 at h ⊢
  dsimp only [do_app._sparseCasesOn_37] at h ⊢
  sc_elim
  all_goals cases h
  all_goals dsimp only [pmatch_list._sparseCasesOn_4, pmatch_list._sparseCasesOn_3,
    pmatch._sparseCasesOn_3, pmatch._sparseCasesOn_5, lit_same_type._sparseCasesOn_3]
  all_goals rw [‹store_lookup _ _ = some (W8array _)›]
  all_goals simp only [Aux.assign_bytes ‹store_lookup _ _ = some (W8array _)›]
  all_goals split <;> simp

theorem Aux.app_none {α β : Type} (refs : List (store_v v)) (f : ffi_state α) (g : ffi_state β)
    (op : ast.op) (vs : List v) (h : do_app (refs,f) op vs = none) :
    do_app (refs,g) op vs = none := by
  cases hg : do_app (refs,g) op vs with
  | none => rfl
  | some q =>
    obtain ⟨⟨refs',g'⟩,r⟩ := q
    by_cases hn : ∃ n, op = FFI n
    · obtain ⟨n,rfl⟩ := hn
      exact False.elim (Aux.ffi_defined hg f h)
    · have he := (Aux.nonffi_copy hg hn f).2
      rw [h] at he
      cases he

end
end evaluateProps
