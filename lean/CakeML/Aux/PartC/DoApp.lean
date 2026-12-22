/-
  Helper lemmas (part C): case analysis of `do_app` without the matcher splitter.
  `do_app` is compiled into `_sparseCasesOn` functions; the lemmas `Aux.sc_*` describe when
  such a function (with a `none` fall-through) returns `some y`.
-/
import CakeML.Semantics.SemanticPrimitives
open Classical

noncomputable section

namespace evaluateProps
open HOL mlstring ast «namespace» ffi semanticPrimitives

set_option hygiene false in
/-- Proof of the `Aux.sc_*` lemmas: case split on the scrutinee `t`. -/
macro "sc_tac" : tactic => `(tactic| (intro h; cases t <;> first
  | exact ⟨rfl, h⟩ | exact ⟨_, rfl, h⟩ | exact ⟨_, _, rfl, h⟩
  | exact Or.inl ⟨_, rfl, h⟩ | exact Or.inl ⟨_, _, rfl, h⟩
  | exact Or.inr ⟨_, rfl, h⟩ | exact Or.inr ⟨_, _, rfl, h⟩
  | (cases h)))

theorem Aux.sc_nil {α β : Type} {t : List α} {x : Option β} {y : β} :
    pmatch_list._sparseCasesOn_3 (motive := fun _ => Option β) t x (fun _ => none) = some y →
      t = [] ∧ x = some y := by sc_tac

theorem Aux.sc_cons {α β : Type} {t : List α} {f : α → List α → Option β} {y : β} :
    pmatch_list._sparseCasesOn_4 (motive := fun _ => Option β) t f (fun _ => none) = some y →
      ∃ hd tl, t = hd :: tl ∧ f hd tl = some y := by sc_tac

theorem Aux.sc_Litv {β : Type} {t : v} {f : lit → Option β} {y : β} :
    pmatch._sparseCasesOn_3 (motive_1 := fun _ => Option β) t f (fun _ => none) = some y →
      ∃ a, t = Litv a ∧ f a = some y := by sc_tac

theorem Aux.sc_Conv {β : Type} {t : v} {f : Option stamp → List v → Option β} {y : β} :
    pmatch._sparseCasesOn_4 (motive_1 := fun _ => Option β) t f (fun _ => none) = some y →
      ∃ a b, t = Conv a b ∧ f a b = some y := by sc_tac

theorem Aux.sc_Loc {β : Type} {t : v} {f : Prop → Nat → Option β} {y : β} :
    pmatch._sparseCasesOn_5 (motive_1 := fun _ => Option β) t f (fun _ => none) = some y →
      ∃ a b, t = Loc a b ∧ f a b = some y := by sc_tac

theorem Aux.sc_none {α β : Type} {t : Option α} {x : Option β} {y : β} :
    ctor_same_type._sparseCasesOn_1 (motive := fun _ => Option β) t x (fun _ => none) = some y →
      t = none ∧ x = some y := by sc_tac

theorem Aux.sc_some {α β : Type} {t : Option α} {f : α → Option β} {y : β} :
    ctor_same_type._sparseCasesOn_2 (motive := fun _ => Option β) t f (fun _ => none) = some y →
      ∃ a, t = some a ∧ f a = some y := by sc_tac

theorem Aux.sc_EnvConv {β : Type} {t : v} {f : sem_env v → Nat × Nat → Option β}
    {g : Option stamp → List v → Option β} {y : β} :
    do_app._sparseCasesOn_38 (motive_1 := fun _ => Option β) t f g (fun _ => none) = some y →
      (∃ a b, t = Env a b ∧ f a b = some y) ∨ (∃ a b, t = Conv a b ∧ g a b = some y) := by sc_tac

theorem Aux.sc_IntLit {β : Type} {t : lit} {f : Int → Option β} {y : β} :
    lit_same_type._sparseCasesOn_1 (motive := fun _ => Option β) t f (fun _ => none) = some y →
      ∃ a, t = IntLit a ∧ f a = some y := by sc_tac

theorem Aux.sc_Char {β : Type} {t : lit} {f : char → Option β} {y : β} :
    lit_same_type._sparseCasesOn_2 (motive := fun _ => Option β) t f (fun _ => none) = some y →
      ∃ a, t = ast.Char a ∧ f a = some y := by sc_tac

theorem Aux.sc_StrLit {β : Type} {t : lit} {f : mlstring → Option β} {y : β} :
    lit_same_type._sparseCasesOn_3 (motive := fun _ => Option β) t f (fun _ => none) = some y →
      ∃ a, t = StrLit a ∧ f a = some y := by sc_tac

theorem Aux.sc_Word8 {β : Type} {t : lit} {f : word8 → Option β} {y : β} :
    lit_same_type._sparseCasesOn_4 (motive := fun _ => Option β) t f (fun _ => none) = some y →
      ∃ a, t = Word8 a ∧ f a = some y := by sc_tac

theorem Aux.sc_Vectorv {β : Type} {t : v} {f : List v → Option β} {y : β} :
    do_eq._sparseCasesOn_2 (motive_1 := fun _ => Option β) t f (fun _ => none) = some y →
      ∃ a, t = Vectorv a ∧ f a = some y := by sc_tac

theorem Aux.LUPDATE_length {α : Type} (e : α) : ∀ (n : Nat) (l : List α), (LUPDATE e n l).length = l.length
  | n, [] => by cases n <;> simp [LUPDATE]
  | 0, _ :: _ => by simp [LUPDATE]
  | n + 1, _ :: l => by simp [LUPDATE, Aux.LUPDATE_length e n l]

theorem Aux.store_assign_length {α : Type} {n : Nat} {x : store_v α} {s s' : List (store_v α)}
    (h : store_assign n x s = some s') : s'.length = s.length := by
  unfold store_assign at h
  split at h
  · simp only [Option.some.injEq] at h
    rw [← h, Aux.LUPDATE_length]
  · cases h

set_option hygiene false in
/-- Eliminate the nested `_sparseCasesOn` calls and matches in hypothesis `h`. -/
macro "sc_elim" : tactic => `(tactic| repeat' (first
      | (replace h := Aux.sc_cons h; obtain ⟨_, _, rfl, h⟩ := h; try dsimp only at h)
      | (replace h := Aux.sc_nil h; obtain ⟨rfl, h⟩ := h; try dsimp only at h)
      | (replace h := Aux.sc_Litv h; obtain ⟨_, rfl, h⟩ := h; try dsimp only at h)
      | (replace h := Aux.sc_Conv h; obtain ⟨_, _, rfl, h⟩ := h; try dsimp only at h)
      | (replace h := Aux.sc_Loc h; obtain ⟨_, _, rfl, h⟩ := h; try dsimp only at h)
      | (replace h := Aux.sc_none h; obtain ⟨rfl, h⟩ := h; try dsimp only at h)
      | (replace h := Aux.sc_some h; obtain ⟨_, rfl, h⟩ := h; try dsimp only at h)
      | (replace h := Aux.sc_IntLit h; obtain ⟨_, rfl, h⟩ := h; try dsimp only at h)
      | (replace h := Aux.sc_Char h; obtain ⟨_, rfl, h⟩ := h; try dsimp only at h)
      | (replace h := Aux.sc_StrLit h; obtain ⟨_, rfl, h⟩ := h; try dsimp only at h)
      | (replace h := Aux.sc_Word8 h; obtain ⟨_, rfl, h⟩ := h; try dsimp only at h)
      | (replace h := Aux.sc_Vectorv h; obtain ⟨_, rfl, h⟩ := h; try dsimp only at h)
      | (replace h := Aux.sc_EnvConv h
         obtain ⟨_, _, rfl, h⟩ | ⟨_, _, rfl, h⟩ := h <;> try dsimp only at h)
      | (split at h <;> try dsimp only [store_alloc] at h)
      | (dsimp only [store_alloc] at h)))

set_option hygiene false in
/-- Close a leaf of the `do_app` case analysis for `Aux.do_app_shape`. -/
macro "sc_leaf" : tactic => `(tactic| first
      | (cases h; done)
      | (simp only [Option.some.injEq, Prod.mk.injEq] at h
         obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
         refine ⟨?_, ?_⟩
         · first | exact Nat.le_refl _
                 | exact Nat.le_of_eq (Aux.store_assign_length ‹store_assign _ _ _ = some _›).symm
                 | simp
         · first | exact Or.inl rfl | exact Or.inr ⟨_, _, _, _, ‹call_FFI _ _ _ _ = FFI_return _ _›⟩))

set_option maxHeartbeats 3000000 in
/-- `do_app` only extends the store and changes the FFI state by at most one `call_FFI`. -/
theorem Aux.do_app_shape {φ : Type} (s : List (store_v v)) (t : ffi_state φ) (op : ast.op) (vs : List v)
    (s' : List (store_v v)) (t' : ffi_state φ) (r : result v v)
    (h : do_app (s, t) op vs = some ((s', t'), r)) :
    s.length ≤ s'.length ∧ (t' = t ∨ ∃ n conf ws ws', call_FFI t n conf ws = FFI_return t' ws') := by
  rw [do_app.eq_def] at h
  dsimp only at h
  delta do_app.match_37 at h
  dsimp only at h
  cases op <;> unfold do_app._sparseCasesOn_37 at h <;> dsimp only at h
  case ThunkOp =>
    rw [thunk_op.eq_def] at h
    dsimp only at h
    sc_elim
    all_goals sc_leaf
  all_goals sc_elim
  all_goals sc_leaf

end evaluateProps

end
