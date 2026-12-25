import CakeML.Aux.M12PartC.Swap

/-! Facts proved with the relational induction principle: code grows, stack bounds, `ptr_eq_free`,
`no_install`; and small facts on `find_code` and code labels. -/

open Classical
noncomputable section
namespace Aux.M12PartC
open HOL wordLang wordSem

/-! ### find_code -/

theorem fc_some {α β γ δ : Type} {n : Nat} {args : List (word_loc α)} {code : num_map (Nat × β × γ)}
    {ls : num_map δ} {args1 : List (word_loc α)} {e : β} {ps : Option δ}
    (h : find_code (some n) args code ls = some (args1,e,ps)) :
    ∃ a md, sptree.lookup n code = some (a,e,md) := by
  unfold find_code at h
  dsimp only at h
  split at h
  · rename_i a e' md heq
    split at h
    · cases h; exact ⟨a, md, heq⟩
    · cases h
  · cases h

theorem fc_lookup {α β γ δ : Type} {dest : Option Nat} {args : List (word_loc α)}
    {code : num_map (Nat × β × γ)} {ls : num_map δ} {args1 : List (word_loc α)} {e : β} {ps : Option δ}
    (h : find_code dest args code ls = some (args1,e,ps)) :
    ∃ k a md, sptree.lookup k code = some (a,e,md) := by
  cases dest with
  | some n => obtain ⟨a, md, h⟩ := fc_some h; exact ⟨n, a, md, h⟩
  | none =>
    unfold find_code at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · rename_i loc _
        split at h
        · rename_i a e' md heq
          split at h
          · cases h; exact ⟨loc, a, md, heq⟩
          · cases h
        · cases h
      · cases h

/-! ### The code only grows -/

variable {α C F : Type}

theorem code_grows (p : prog) (s : state α C F) : ∀ k v, sptree.lookup k s.code = some v →
    sptree.lookup k (evaluate (p,s)).2.code = some v := by
  refine ev_rel' (R := fun s t : state α C F => ∀ k v, sptree.lookup k s.code = some v →
    sptree.lookup k t.code = some v) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p s
  · exact fun _ _ _ h => h
  · exact fun _ _ _ h1 h2 k v h => h2 k v (h1 k v h)
  · intro p s h; rw [leaf_form p s h]; exact fun _ _ h => h
  · intro a b c d e n s
    simp only [evaluate]
    repeat' split
    all_goals first
      | exact fun _ _ h => h
      | (intro k v h
         show sptree.lookup k (sptree.union s.code _) = some v
         rw [Aux.lookup_union, h])
  · intro a b c d e s
    simp only [evaluate]
    repeat' split
    all_goals exact fun _ _ h => h
  · intro s; rw [flush_true]; exact fun _ _ h => h
  · exact fun _ _ _ _ h => h
  · exact fun _ _ _ _ _ h => h
  · exact fun _ _ _ _ _ h => h
  · exact fun _ _ _ _ _ _ _ h => h
  · intro s t h
    obtain ⟨⟨m, e0, e, o⟩, xs, _, rfl⟩ := pop_inv h
    exact fun _ _ h => h
  · intro s args ss envs h; rw [flush_true]; exact fun _ _ h => h

/-! ### The stack bound -/

/-- the current stack is covered by `stack_max` -/
def okM (s : state α C F) : Prop :=
  backendProps.option_le (OPTION_MAP2 (· + ·) (stack_size s.stack) s.locals_size) s.stack_max

theorem okM_stack {s : state α C F} (h : okM s) : backendProps.option_le (stack_size s.stack) s.stack_max := by
  unfold okM at h
  revert h
  cases stack_size s.stack <;> cases s.locals_size <;> cases s.stack_max <;>
    simp [OPTION_MAP2, backendProps.option_le] <;> omega

theorem okM_one {s : state α C F} (h : okM s) : backendProps.option_le (some 1) s.stack_max := by
  have h1 := okM_stack h
  have h2 := ssize_pos s.stack
  revert h1 h2
  cases stack_size s.stack <;> cases s.stack_max <;>
    simp [backendProps.option_le] <;> omega

theorem ole_frame {m : Option Nat} {e0 e : List (Nat × word_loc α)} {o xs y}
    (h : backendProps.option_le (stack_size (.StackFrame m e0 e o :: xs)) y) :
    backendProps.option_le (OPTION_MAP2 (· + ·) (stack_size xs) m) y := by
  rw [ssize_cons] at h
  revert h
  cases o <;> cases m <;> cases stack_size xs <;> cases y <;>
    simp [stack_size_frame, OPTION_MAP2, backendProps.option_le] <;> omega

theorem okM_flush {s : state α C F} (h : backendProps.option_le (some 1) s.stack_max) :
    okM (flush_state True s) := by
  rw [flush_true]
  exact h

theorem okM_alloc (w : HOL.word α) (names : cutsets) (s : state α C F) (hs : okM s) :
    okM (alloc w names s).2 := by
  unfold alloc
  cases cut_envs names s.locals with
  | none => exact okM_flush (okM_one hs)
  | some envs =>
  dsimp only
  cases hg : gc (push_env envs none (set_store stackLang.store_name.AllocSize (.Word w) s)) with
  | none => exact okM_flush (okM_one hs)
  | some t =>
  obtain ⟨stk, st, m, ht, hk⟩ := gc_inv hg
  have hk' : kS (push_env envs none (set_store stackLang.store_name.AllocSize (.Word w) s)).stack t.stack := by
    rw [ht]; exact hk
  obtain ⟨l, ls, h1, h2, h3, h4⟩ := push_pop envs none _ t hk'
  have hm : backendProps.option_le s.stack_max t.stack_max := by
    rw [ht]; exact ole_max
  dsimp only
  rw [h4]
  dsimp only
  have hu : okM (popF (.StackFrame s.locals_size (sptree.toAList envs.1) l none) ls t) := by
    show backendProps.option_le (OPTION_MAP2 (· + ·) (stack_size ls) s.locals_size) t.stack_max
    rw [← kS_size h3]
    exact ole_trans hs hm
  change okM (match get_store stackLang.store_name.AllocSize
      (popF (.StackFrame s.locals_size (sptree.toAList envs.1) l none) ls t) with
    | some alloc_w => match has_space alloc_w
          (popF (.StackFrame s.locals_size (sptree.toAList envs.1) l none) ls t) with
      | some h => if h then ((none : Option (result α)),
            popF (.StackFrame s.locals_size (sptree.toAList envs.1) l none) ls t)
          else (some .NotEnoughSpace, flush_state True
            (popF (.StackFrame s.locals_size (sptree.toAList envs.1) l none) ls t))
      | none => (some .Error, popF (.StackFrame s.locals_size (sptree.toAList envs.1) l none) ls t)
    | none => (some .Error, popF (.StackFrame s.locals_size (sptree.toAList envs.1) l none) ls t)).2
  split
  · split
    · split
      · exact hu
      · exact okM_flush (okM_one hu)
    · exact hu
  · exact hu

theorem okM_share (op : asm.memop) (v : Nat) (a : HOL.word α) (s : state α C F) (hs : okM s) :
    okM (share_inst op v a s : Option (result α) × state α C F).2 := by
  have key : ∀ r : Option (ffi.ffi_result F), okM (sh_mem_set_var r v s : Option (result α) × _).2 := by
    intro r
    cases r with
    | none => exact hs
    | some r =>
      cases r with
      | FFI_final o => exact okM_flush (okM_one hs)
      | FFI_return a b => exact hs
  cases op with
  | Load => exact key _
  | Load8 => exact key _
  | Load16 => exact key _
  | Load32 => exact key _
  | _ =>
    simp only [share_inst]
    split
    · first
        | unfold sh_mem_store
        | unfold sh_mem_store_byte
        | unfold sh_mem_store16
        | unfold sh_mem_store32
      split
      · split
        · exact okM_flush (okM_one hs)
        · exact hs
      · exact hs
    · exact hs

theorem okM_all (p : prog) (s : state α C F) : okM s → okM (evaluate (p,s)).2 := by
  refine ev_rel' (R := fun s t : state α C F => okM s → okM t) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p s
  · exact fun _ h => h
  · exact fun _ _ _ h1 h2 h => h2 (h1 h)
  · intro p s hp
    refine leaf_cases (Q := fun p => okM s → okM (evaluate (p,s)).2) ?_ ?_ ?_ ?_ ?_ ?_ p hp
    · intro p hp h; rw [quiet_form p s hp]; exact h
    · intro n names h
      simp only [evaluate]
      split
      · exact okM_alloc _ _ _ h
      · exact h
    · intro n h
      simp only [evaluate]
      split
      · exact h
      · split
        · rename_i s1 l1 l2 hj
          unfold jump_exc at hj
          split at hj
          · split at hj
            · rename_i hl
              cases hj
              have hl' := ssize_lastn (s.handler + 1) s.stack
              rw [hl] at hl'
              have h2 := okM_stack h
              have h3 : backendProps.option_le (stack_size (LASTN (s.handler + 1) s.stack)) (stack_size s.stack) := by
                cases hx : stack_size s.stack with
                | none => exact ole_none _
                | some x =>
                  obtain ⟨y, hy, hle⟩ := hl' x hx
                  rw [hl, hy]
                  exact hle
              rw [hl] at h3
              exact ole_frame (ole_trans h3 h2)
            · cases hj
          · cases hj
        · exact h
    · intro n ms h
      simp only [evaluate]
      split
      · rw [flush_false]
        have := okM_stack h
        show backendProps.option_le (OPTION_MAP2 (· + ·) (stack_size s.stack) (some 0)) s.stack_max
        revert this
        cases stack_size s.stack <;> exact fun h => h
      · exact h
    · intro a b c d e n h
      simp only [evaluate]
      repeat' split
      all_goals first
        | exact h
        | exact okM_flush (okM_one h)
    · intro op v e h
      simp only [evaluate]
      split
      · exact okM_share _ _ _ _ h
      · exact h
  · intro a b c d e n s h
    simp only [evaluate]
    repeat' split
    all_goals first
      | exact h
      | exact ole_none _
  · intro a b c d e s h
    simp only [evaluate]
    repeat' split
    all_goals exact h
  · exact fun s h => okM_flush (okM_one h)
  · exact fun _ _ h => h
  · exact fun _ _ _ h => h
  · exact fun _ _ _ _ => ole_max_r
  · exact fun _ _ _ _ _ _ => ole_max_r
  · intro s t h hs
    obtain ⟨⟨m, e0, e, o⟩, xs, h1, rfl⟩ := pop_inv h
    have h2 := okM_stack hs
    rw [h1] at h2
    exact ole_frame h2
  · intro s args ss envs h hs
    refine okM_flush (ole_trans (okM_one hs) ?_)
    exact ole_trans (ole_max (a := s.stack_max)) ole_max

/-! ### `ptr_eq_free` and `no_install` -/

theorem ptr_free_all (ns : HOL.set Nat) (p : prog) (s : state α C F)
    (hp : wordConvs.ptr_eq_free ns p)
    (hc : ∀ n, ns n → ∃ a q md, sptree.lookup n s.code = some (a,q,md) ∧ wordConvs.ptr_eq_free ns q) :
    (evaluate (p,s)).2.ptr_eq_oracle = s.ptr_eq_oracle ∧ (evaluate (p,s)).2.code = s.code := by
  refine ev_rel (R := fun s t : state α C F => t.ptr_eq_oracle = s.ptr_eq_oracle ∧ t.code = s.code)
    (Q := wordConvs.ptr_eq_free ns)
    (I := fun s => ∀ n, ns n → ∃ a q md, sptree.lookup n s.code = some (a,q,md) ∧ wordConvs.ptr_eq_free ns q)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p s hp hc
  · exact fun _ => ⟨rfl, rfl⟩
  · exact fun _ _ _ h1 h2 => ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  · intro s t h hi; rw [h.2]; exact hi
  · intro p h; exact h
  · intro p q h; exact h
  · intro c r ri p q h; exact h
  · intro n p e h; exact h
  · intro ns names rh l1 l2 dest args h hq
    unfold wordConvs.ptr_eq_free at hq; exact hq.2.1
  · intro ret dest args n h l1 l2 hq
    unfold wordConvs.ptr_eq_free at hq; exact hq.2.2
  · intro ret dest args h s xs args1 callee ss hq hi _ _ hf
    unfold wordConvs.ptr_eq_free at hq
    cases dest with
    | none => exact hq.1.elim
    | some n =>
      obtain ⟨a, md, h1⟩ := fc_some hf
      obtain ⟨a', q, md', h2, h3⟩ := hi n hq.1
      rw [h1] at h2; cases h2; exact h3
  · intro p s h _ _; rw [leaf_form p s h]; exact ⟨rfl, rfl⟩
  · intro a b c d e n s h; exact h.elim
  · intro a b c d e s h; exact h.elim
  · intro s; rw [flush_true]; exact ⟨rfl, rfl⟩
  · exact fun _ _ => ⟨rfl, rfl⟩
  · exact fun _ _ _ => ⟨rfl, rfl⟩
  · exact fun _ _ _ => ⟨rfl, rfl⟩
  · exact fun _ _ _ _ _ => ⟨rfl, rfl⟩
  · intro s t h
    obtain ⟨⟨m, e0, e, o⟩, xs, _, rfl⟩ := pop_inv h
    exact ⟨rfl, rfl⟩
  · intro s args ss envs h; rw [flush_true]; exact ⟨rfl, rfl⟩

/-- `no_install` is inherited by the programs that are run. -/
theorem ncs_ret {P : prog → Prop} {ns names rh l1 l2 dest args h}
    (hq : wordConvs.not_created_subprogs P (.Call (some (ns,names,rh,l1,l2)) dest args h)) :
    wordConvs.not_created_subprogs P rh := by
  unfold wordConvs.not_created_subprogs at hq; exact hq.2.1

theorem ncs_han {P : prog → Prop} {ret dest args n h l1 l2}
    (hq : wordConvs.not_created_subprogs P (.Call ret dest args (some (n,h,l1,l2)))) :
    wordConvs.not_created_subprogs P h := by
  unfold wordConvs.not_created_subprogs at hq; exact hq.2.2.2

theorem no_install_all (p : prog) (s : state α C F) (hp : wordConvs.no_install p)
    (hc : ∀ k n q md, sptree.lookup k s.code = some (n,q,md) → wordConvs.no_install q) :
    (evaluate (p,s)).2.code = s.code := by
  refine ev_rel (R := fun s t : state α C F => t.code = s.code)
    (Q := wordConvs.no_install)
    (I := fun s => ∀ k n q md, sptree.lookup k s.code = some (n,q,md) → wordConvs.no_install q)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p s hp hc
  · exact fun _ => rfl
  · exact fun _ _ _ h1 h2 => h2.trans h1
  · intro s t h hi; rw [h]; exact hi
  · intro p h; exact h.2
  · intro p q h; exact h
  · intro c r ri p q h; exact h
  · intro n p e h; exact h
  · intro ns names rh l1 l2 dest args h hq; exact ncs_ret hq
  · intro ret dest args n h l1 l2 hq; exact ncs_han hq
  · intro ret dest args h s xs args1 callee ss hq hi _ _ hf
    obtain ⟨k, a, md, h1⟩ := fc_lookup hf
    exact hi k a _ md h1
  · intro p s h _ _; rw [leaf_form p s h]; rfl
  · intro a b c d e n s h; exact (h rfl).elim
  · intro a b c d e s _ _
    simp only [evaluate]
    repeat' split
    all_goals rfl
  · intro s; rw [flush_true]
  · exact fun _ _ => rfl
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ _ _ => rfl
  · intro s t h
    obtain ⟨⟨m, e0, e, o⟩, xs, _, rfl⟩ := pop_inv h
    rfl
  · intro s args ss envs h; rw [flush_true]

/-! ### Code labels -/

theorem three_or {A B C a b c : Prop} (h1 : A ↔ ¬ a) (h2 : B ↔ ¬ b) (h3 : C ↔ ¬ c) :
    (A ∨ B ∨ C) ↔ ¬ (a ∧ b ∧ c) := by
  rw [h1, h2, h3, Classical.not_and_iff_not_or_not, Classical.not_and_iff_not_or_not]

theorem labels_not_created(x : Nat) : ∀ p : prog, wordConvs.get_code_labels p x ↔
    ¬ wordConvs.not_created_subprogs (fun sp => sp ≠ .Call none (some x) [] none ∧ sp ≠ .LocValue 0 x) p
  | .Skip | .StoreConsts .. | .Move .. | .Inst .. | .Assign .. | .Get .. | .Set ..
  | .OpCurrHeap .. | .Store .. | .Break .. | .Continue .. | .DataBufferWrite ..
  | .Return .. | .Raise .. | .Tick | .FFI .. => by
      simp [wordConvs.get_code_labels, wordConvs.not_created_subprogs, HOL.EMPTY]
  | .Alloc .. | .ShareInst .. | .Install .. | .PtrEq .. => by
      simp [wordConvs.get_code_labels, wordConvs.not_created_subprogs, HOL.EMPTY]
  | .LocValue r l => by
      simp [wordConvs.get_code_labels, wordConvs.not_created_subprogs, HOL.EMPTY, HOL.INSERT, eq_comm]
  | .MustTerminate p => by
      have h := labels_not_created x p
      simpa [wordConvs.get_code_labels, wordConvs.not_created_subprogs] using h
  | .Loop _ p _ => by
      have h := labels_not_created x p
      simpa [wordConvs.get_code_labels, wordConvs.not_created_subprogs] using h
  | .Seq p q => by
      have h1 := labels_not_created x p
      have h2 := labels_not_created x q
      simp only [wordConvs.get_code_labels, wordConvs.not_created_subprogs]
      show (_ ∨ _) ↔ _
      rw [h1, h2, Classical.not_and_iff_not_or_not]
  | .If _ _ _ p q => by
      have h1 := labels_not_created x p
      have h2 := labels_not_created x q
      simp only [wordConvs.get_code_labels, wordConvs.not_created_subprogs]
      show (_ ∨ _) ↔ _
      rw [h1, h2, Classical.not_and_iff_not_or_not]
  | .Call r d a h => by
      have hd : (match d with | some x => HOL.INSERT x HOL.EMPTY | none => HOL.EMPTY) x ↔
          ¬ ((.Call none d [] none : prog) ≠ .Call none (some x) [] none ∧
            (.Call none d [] none : prog) ≠ .LocValue 0 x) := by
        cases d <;> simp [HOL.EMPTY, HOL.INSERT, eq_comm]
      have hr : (match r with | some (_,_,p,_,_) => wordConvs.get_code_labels p | none => HOL.EMPTY) x ↔
          ¬ (match r with
            | none => True
            | some (_,_,p,_,_) => wordConvs.not_created_subprogs
                (fun sp => sp ≠ .Call none (some x) [] none ∧ sp ≠ .LocValue 0 x) p) := by
        match r with
        | none => simp [HOL.EMPTY]
        | some (_,_,p,_,_) => exact labels_not_created x p
      have hh : (match h with | some (_,p,_,_) => wordConvs.get_code_labels p | none => HOL.EMPTY) x ↔
          ¬ (match h with
            | none => True
            | some (_,p,l1,_) =>
              ((.Call none none [] (some (0,.Skip,l1,0)) : prog) ≠ .Call none (some x) [] none ∧
                (.Call none none [] (some (0,.Skip,l1,0)) : prog) ≠ .LocValue 0 x) ∧
              wordConvs.not_created_subprogs
                (fun sp => sp ≠ .Call none (some x) [] none ∧ sp ≠ .LocValue 0 x) p) := by
        match h with
        | none => simp [HOL.EMPTY]
        | some (_,p,_,_) => simpa using labels_not_created x p
      unfold wordConvs.get_code_labels wordConvs.not_created_subprogs
      exact three_or hd hr hh

end Aux.M12PartC
