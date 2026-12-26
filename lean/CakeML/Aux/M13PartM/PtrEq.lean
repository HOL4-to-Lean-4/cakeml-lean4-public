/-
  The compiled `PtrEq`, and some facts about finite maps.
-/
import CakeML.Aux.M13PartM.Comp
import CakeML.Compiler.Backend.Semantics.StackProps

open HOL wordLang word_to_stack stackLang stackSem wordSem asm backend_common
open Classical
noncomputable section
namespace Aux.M13PartM

theorem comp_PtrEq_eq {c perf dst v1 v2 tw fw bs k f f'} : (comp c perf (.PtrEq dst v1 v2 tw fw) bs (k,f,f')).1 =
    (let r1 := v1 / 2
     let r2 := v2 / 2
     let d := dst / 2
     let x1 := if r1 < k then r1 else k
     let x2 := if r2 < k then r2 else k+1
     let g := fun d => stackLang.If .Equal x1 (.Reg x2) (const_inst d tw) (const_inst d fw)
     wStackLoad ((if r1 < k then [] else [(k,f-1-(r1-k))]) ++ (if r2 < k then [] else [(k+1,f-1-(r2-k))]))
       (if d < k then g d else .Seq (g k) (.StackStore k (f-1-(d-k))))) := by
  rw [comp]
  simp only [wReg1, wReg2, wRegWrite1]
  by_cases h1 : v1 / 2 < k <;> by_cases h2 : v2 / 2 < k <;> simp [h1, h2, const_inst]

/-- The four shapes of a compiled `PtrEq`. -/
theorem ptrEq_ind {c perf dst v1 v2 tw fw bs} {kf : Nat × Nat × Nat} (P : stackLang.prog → Prop)
    (hs : ∀ p q, P p → P q → P (.Seq p q)) (hl : ∀ r n, r < kf.1 + 2 → P (.StackLoad r n))
    (hst : ∀ n, P (.StackStore kf.1 n))
    (hi : ∀ x1 x2 d, x1 < kf.1 + 1 → x2 < kf.1 + 2 → d < kf.1 + 1 → P (.If .Equal x1 (.Reg x2) (.Inst (.Const d tw)) (.Inst (.Const d fw)))) :
    P (comp c perf (.PtrEq dst v1 v2 tw fw) bs kf).1 := by
  obtain ⟨k,f,f'⟩ := kf
  rw [comp_PtrEq_eq]
  dsimp only at hl hst hi ⊢
  have hx1 : (if v1 / 2 < k then v1 / 2 else k) < k + 1 := by split <;> omega
  have hx2 : (if v2 / 2 < k then v2 / 2 else k + 1) < k + 2 := by split <;> omega
  have hg : P (if dst / 2 < k then stackLang.If .Equal (if v1 / 2 < k then v1 / 2 else k) (.Reg (if v2 / 2 < k then v2 / 2 else k + 1))
        (const_inst (dst/2) tw) (const_inst (dst/2) fw)
      else .Seq (stackLang.If .Equal (if v1 / 2 < k then v1 / 2 else k) (.Reg (if v2 / 2 < k then v2 / 2 else k + 1))
        (const_inst k tw) (const_inst k fw)) (.StackStore k (f-1-(dst/2-k)))) := by
    split
    · exact hi _ _ _ hx1 hx2 (by omega)
    · exact hs _ _ (hi _ _ _ hx1 hx2 (by omega)) (hst _)
  generalize hq : (if dst / 2 < k then _ else _) = q at hg ⊢
  have hw : ∀ (l : List (Nat × Nat)), (∀ p ∈ l, p.1 < k + 2) → P (wStackLoad l q) := by
    intro l
    induction l with
    | nil => intro _; exact hg
    | cons p l ih =>
      intro h
      exact hs _ _ (hl _ _ (h p (by simp))) (ih (fun p hp => h p (by simp [hp])))
  refine hw _ ?_
  intro p hp
  simp only [List.mem_append] at hp
  rcases hp with hp | hp <;> split at hp <;> simp at hp <;> subst hp <;> simp

theorem comp_PtrEq_stack_asm_name {c : asm_config} {perf dst v1 v2 tw fw bs} {kf : Nat × Nat × Nat} : kf.1+1 < c.reg_count - c.avoid_regs.length →
    stackProps.stack_asm_name c (comp c perf (.PtrEq dst v1 v2 tw fw) bs kf).1 := by
  intro h
  refine ptrEq_ind (stackProps.stack_asm_name c) ?_ ?_ ?_ ?_
  · intro p q h1 h2; exact ⟨h1, h2⟩
  · intro r n h; simp [stackProps.stack_asm_name]
  · intro n; simp [stackProps.stack_asm_name]
  · intro x1 x2 d h1 h2 h3; simp only [stackProps.stack_asm_name, stackProps.inst_name, stackProps.reg_name]; omega

theorem comp_PtrEq_stack_asm_remove {c : asm_config} {perf dst v1 v2 tw fw bs} {kf : Nat × Nat × Nat} : kf.1+1 < c.reg_count - c.avoid_regs.length →
    stackProps.stack_asm_remove c (comp c perf (.PtrEq dst v1 v2 tw fw) bs kf).1 := by
  intro h
  refine ptrEq_ind (stackProps.stack_asm_remove c) ?_ ?_ ?_ ?_
  · intro p q h1 h2; exact ⟨h1, h2⟩
  · intro r n h; simp only [stackProps.stack_asm_remove, stackProps.reg_name]; omega
  · intro n; simp only [stackProps.stack_asm_remove, stackProps.reg_name]; omega
  · intro x1 x2 d h1 h2 h3; simp [stackProps.stack_asm_remove]

theorem comp_PtrEq_alloc_arg {c perf dst v1 v2 tw fw bs kf} : stackProps.alloc_arg (comp c perf (.PtrEq dst v1 v2 tw fw) bs kf).1 := by
  refine ptrEq_ind stackProps.alloc_arg ?_ ?_ ?_ ?_
  · intro p q h1 h2; exact ⟨h1, h2⟩
  all_goals intros; simp [stackProps.alloc_arg]

theorem comp_PtrEq_reg_bound {c perf dst v1 v2 tw fw bs} {kf : Nat × Nat × Nat} : stackProps.reg_bound (comp c perf (.PtrEq dst v1 v2 tw fw) bs kf).1 (kf.1+2) := by
  refine ptrEq_ind (fun p => stackProps.reg_bound p (kf.1+2)) ?_ ?_ ?_ ?_
  · intro p q h1 h2; exact ⟨h1, h2⟩
  · intro r n h; simpa [stackProps.reg_bound] using h
  · intro n; simp [stackProps.reg_bound]
  · intro x1 x2 d h1 h2 h3
    exact ⟨Nat.lt_succ_of_lt h1, h2, Nat.lt_succ_of_lt h3, Nat.lt_succ_of_lt h3⟩

theorem comp_PtrEq_call_args {c perf dst v1 v2 tw fw bs kf a b d e g} : stackProps.call_args (comp c perf (.PtrEq dst v1 v2 tw fw) bs kf).1 a b d e g := by
  refine ptrEq_ind (fun p => stackProps.call_args p a b d e g) ?_ ?_ ?_ ?_
  · intro p q h1 h2; exact ⟨h1, h2⟩
  all_goals intros; simp [stackProps.call_args]

theorem comp_PtrEq_get_code_labels {c perf dst v1 v2 tw fw bs kf} : stackProps.get_code_labels (comp c perf (.PtrEq dst v1 v2 tw fw) bs kf).1 = EMPTY := by
  refine ptrEq_ind (fun p => stackProps.get_code_labels p = EMPTY) ?_ ?_ ?_ ?_
  · intro p q h1 h2; rw [stackProps.get_code_labels, h1, h2]; funext x; simp [UNION, EMPTY]
  · intros; rw [stackProps.get_code_labels] <;> simp
  · intros; rw [stackProps.get_code_labels] <;> simp
  · intros; simp only [stackProps.get_code_labels]; funext x; simp [UNION, EMPTY]

theorem comp_PtrEq_no_install {c perf dst v1 v2 tw fw bs kf} : stackProps.no_install (comp c perf (.PtrEq dst v1 v2 tw fw) bs kf).1 := by
  refine ptrEq_ind stackProps.no_install ?_ ?_ ?_ ?_
  · intro p q h1 h2; exact ⟨h1, h2⟩
  all_goals intros; simp [stackProps.no_install]

theorem comp_PtrEq_no_shmemop {c perf dst v1 v2 tw fw bs kf} : stackProps.no_shmemop (comp c perf (.PtrEq dst v1 v2 tw fw) bs kf).1 := by
  refine ptrEq_ind stackProps.no_shmemop ?_ ?_ ?_ ?_
  · intro p q h1 h2; exact ⟨h1, h2⟩
  all_goals intros; simp [stackProps.no_shmemop]

/-! ### finite maps -/

theorem ALOOKUP_iff_mem {β : Type} {ls : List (Nat × β)} (h : (ls.map Prod.fst).Nodup) (k : Nat) (v : β) :
    ALOOKUP ls k = some v ↔ (k,v) ∈ ls := by
  induction ls with
  | nil => simp [ALOOKUP]
  | cons a ls ih =>
    obtain ⟨a, b⟩ := a
    rw [List.map_cons, List.nodup_cons] at h
    rw [Aux.ALOOKUP_cons]
    by_cases ha : a = k
    · subst ha
      have : (a, v) ∉ ls := fun hm => h.1 (List.mem_map.2 ⟨_, hm, rfl⟩)
      simp [this, eq_comm]
    · simp [ha, ih h.2, Ne.symm ha]

theorem ALL_DISTINCT_MEM_toAList_fromAList {β : Type} {ls : List (Nat × β)} {x : Nat × β} :
    ALL_DISTINCT (MAP Prod.fst ls) → (MEM x (sptree.toAList (sptree.fromAList ls)) ↔ MEM x ls) := by
  intro h
  rw [Aux.ALL_DISTINCT_iff] at h
  obtain ⟨k, v⟩ := x
  show (k,v) ∈ _ ↔ (k,v) ∈ _
  rw [Aux.M12PartE.mem_toAList, Aux.lookup_fromAList, ALOOKUP_iff_mem h]

theorem loc_check_SUBSET {β : Type} {s t : HOL.num_map (stackLang.prog × β)} :
    sptree.subspt s t → SUBSET (stackSem.loc_check s) (stackSem.loc_check t) := by
  intro h
  have h1 := fun k v => Aux.subspt_lookup s t k v h
  rintro ⟨a, b⟩ hx
  unfold stackSem.loc_check at hx ⊢
  rcases hx with ⟨h2, h3⟩ | ⟨n, e, h2, h3⟩
  · refine Or.inl ⟨h2, ?_⟩
    obtain ⟨v, hv⟩ := (Aux.domain_iff _ _).1 h3
    exact (Aux.domain_iff _ _).2 ⟨v, h1 _ _ hv⟩
  · refine Or.inr ⟨n, e, ?_, h3⟩
    cases h4 : sptree.lookup n s with
    | none => rw [h4] at h2; simp at h2
    | some v => rw [h4] at h2; rw [h1 _ _ h4]; exact h2

theorem lookup_fromList2_eq {β : Type} (l : List β) (n : Nat) :
    sptree.lookup n (misc.fromList2 l) = if n % 2 = 0 then l[n/2]? else none := by
  rw [misc.lookup_fromList2, Aux.lookup_fromList]
  simp only [Aux.EVEN_iff]

theorem lookup_fromList2_prefix {β : Type} {n : Nat} : ∀ (x z : List β) y,
    HOL.IS_PREFIX z x ∧ sptree.lookup n (misc.fromList2 x) = some y →
    sptree.lookup n (misc.fromList2 z) = some y := by
  rintro x z y ⟨h1, h2⟩
  have h1 : x <+: z := (Aux.isPREFIX_iff _ _).1 h1
  rw [lookup_fromList2_eq] at h2 ⊢
  split at h2
  · rename_i h
    rw [if_pos h]
    obtain ⟨w, rfl⟩ := h1
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h2).1]; exact h2
  · simp at h2

theorem get_vars_get {α C F : Type} {s : wordSem.state α C F} : ∀ {l : List Nat} {x : List (word_loc α)},
    wordSem.get_vars l s = some x → x.length = l.length ∧ ∀ (i v : Nat), l[i]? = some v → sptree.lookup v s.locals = x[i]?
  | [], x, h => by simp [wordSem.get_vars] at h; subst h; simp
  | v :: l, x, h => by
    rw [wordSem.get_vars] at h
    cases h1 : wordSem.get_var v s with
    | none => simp [h1] at h
    | some a =>
      cases h2 : wordSem.get_vars l s with
      | none => simp [h1, h2] at h
      | some xs =>
        simp only [h1, h2, Option.some.injEq] at h
        subst h
        obtain ⟨h3, h4⟩ := get_vars_get h2
        refine ⟨by simp [h3], ?_⟩
        intro i w hi
        cases i with
        | zero => simp at hi; subst hi; simpa [wordSem.get_var] using h1
        | succ i => simp at hi ⊢; exact h4 i w hi

theorem GENLIST_get {β : Type} (f : Nat → β) (n i : Nat) (h : i < n) : (GENLIST f n)[i]? = some (f i) := by
  rw [Aux.GENLIST_eq]; simp [h]

theorem get_vars_fromList2_eq {α C F : Type} {n x y} {β : Type} (args : List β) (s : wordSem.state α C F) :
    wordSem.get_vars (GENLIST (fun x => 2*x) args.length) s = some x ∧ sptree.lookup n (misc.fromList2 x) = some y →
    sptree.lookup n s.locals = some y := by
  rintro ⟨h1, h2⟩
  obtain ⟨h3, h4⟩ := get_vars_get h1
  rw [lookup_fromList2_eq] at h2
  split at h2
  · rename_i h
    have h5 := (List.getElem?_eq_some_iff.1 h2).1
    rw [h3, Aux.GENLIST_eq, List.length_map, List.length_range] at h5
    rw [← h2, ← h4 (n/2) n]
    rw [GENLIST_get _ _ _ h5]; congr 1; omega
  · simp at h2

theorem get_vars_fromList2_eq_cons {α C F : Type} {n x y x3 x4} {β : Type} (args : List β) (s : wordSem.state α C F) :
    wordSem.get_vars (GENLIST (fun x => 2*(x+1)) args.length) s = some x ∧
      sptree.lookup n (misc.fromList2 (wordSem.Loc x3 x4 :: x)) = some y ∧ n ≠ 0 →
    sptree.lookup n s.locals = some y := by
  rintro ⟨h1, h2, h0⟩
  obtain ⟨h3, h4⟩ := get_vars_get h1
  rw [lookup_fromList2_eq] at h2
  split at h2
  · rename_i h
    rw [show n / 2 = (n/2-1)+1 by omega, List.getElem?_cons_succ] at h2
    have h5 := (List.getElem?_eq_some_iff.1 h2).1
    rw [h3, Aux.GENLIST_eq, List.length_map, List.length_range] at h5
    rw [← h2, ← h4 (n/2-1) n]
    rw [GENLIST_get _ _ _ h5]; congr 1; omega
  · simp at h2

end Aux.M13PartM
