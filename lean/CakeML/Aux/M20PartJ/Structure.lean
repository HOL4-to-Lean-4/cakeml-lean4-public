import CakeML.Compiler.Backend.Semantics.StackProps
import CakeML.Compiler.Backend.StackRemove
import CakeML.Aux.PartA.Spt

open Classical HOL asm backend_common stackLang stackProps stack_remove
noncomputable section
namespace Aux.M20PartJ
set_option linter.unusedSimpArgs false

set_option maxHeartbeats 1200000

variable (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat)

theorem single_ok (n : Nat) :
    extract_labels (single_stack_alloc aw jump k n) = [] ∧
    call_args (single_stack_alloc aw jump k n) 1 2 3 4 0 := by
  unfold single_stack_alloc
  split <;> exact ⟨rfl, by simp [halt_inst, extract_labels, call_args]⟩

theorem stack_ok (n : Nat) :
    (extract_labels (stack_alloc aw jump k n) = [] ∧
      call_args (stack_alloc aw jump k n) 1 2 3 4 0) ∧
    (extract_labels (stack_free aw k n) = [] ∧
      call_args (stack_free aw k n) 1 2 3 4 0) ∧
    (extract_labels (upshift aw k n) = [] ∧
      call_args (upshift aw k n) 1 2 3 4 0) ∧
    (extract_labels (downshift aw k n) = [] ∧
      call_args (downshift aw k n) 1 2 3 4 0) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [stack_alloc, stack_free, upshift, downshift]
    by_cases h : n ≤ max_stack_alloc
    · by_cases hz : n = 0 <;>
        simp only [h, hz, if_true, if_false, single_stack_free, extract_labels, call_args,
          single_ok, and_self, true_and, and_true] <;>
        simp [single_stack_alloc, halt_inst, extract_labels, call_args, apply_ite]
    · have hz : n ≠ 0 := by omega
      obtain ⟨⟨a,b⟩, ⟨d,e⟩, ⟨f,g⟩, i,j⟩ :=
        ih (n - max_stack_alloc) (by unfold max_stack_alloc at *; omega)
      obtain ⟨l,m⟩ := single_ok aw jump k max_stack_alloc
      simp [h, hz, single_stack_free, extract_labels, call_args, a,b,d,e,f,g,i,j,l,m]

theorem labels_comp (p : prog) :
    extract_labels (comp aw jump off k p) = extract_labels p := by
  induction p using stack_remove.comp.induct aw off with
  | case22 ret dest exc ih1 ih2 =>
    rcases ret with _ | ⟨p,r,l,m⟩ <;> rcases exc with _ | ⟨q,a,b⟩ <;>
      simp_all [comp, extract_labels]
  | case23 p =>
    have e : comp aw jump off k p = p := by
      rw [comp] <;> assumption
    rw [e]
  | case6 n => simp only [comp, extract_labels, call_args]; exact (stack_ok aw jump k n).2.1.1
  | case7 n => simp only [comp, extract_labels, call_args]; exact (stack_ok aw jump k n).1.1
  | _ =>
    try subst_vars
    simp_all +zetaDelta [comp, stack_store, stack_load, list_Seq, copy_loop, copy_each, While,
      extract_labels, show ∀ r n, extract_labels (upshift aw r n) = [] from fun r n => (stack_ok aw jump r n).2.2.1.1, show ∀ r n, extract_labels (downshift aw r n) = [] from fun r n => (stack_ok aw jump r n).2.2.2.1]

theorem args_comp (p : prog) :
    call_args (comp aw jump off k p) 1 2 3 4 0 = call_args p 1 2 3 4 0 := by
  induction p using stack_remove.comp.induct aw off with
  | case22 ret dest exc ih1 ih2 =>
    rcases ret with _ | ⟨p,r,l,m⟩ <;> rcases exc with _ | ⟨q,a,b⟩ <;>
      simp_all [comp, call_args]
  | case23 p =>
    have e : comp aw jump off k p = p := by
      rw [comp] <;> assumption
    rw [e]
  | case6 n => simp only [comp, extract_labels, call_args]; exact (stack_ok aw jump k n).2.1.2 |> eq_true
  | case7 n => simp only [comp, extract_labels, call_args]; exact (stack_ok aw jump k n).1.2 |> eq_true
  | _ =>
    try subst_vars
    simp_all +zetaDelta [comp, stack_store, stack_load, list_Seq, copy_loop, copy_each, While,
      call_args, show ∀ r n, call_args (upshift aw r n) 1 2 3 4 0 from fun r n => (stack_ok aw jump r n).2.2.1.2, show ∀ r n, call_args (downshift aw r n) 1 2 3 4 0 from fun r n => (stack_ok aw jump r n).2.2.2.2]

theorem store_args (xs : List (Int ⊕ Nat)) (r t : Nat) :
    call_args (store_list_code aw r t xs) 1 2 3 4 0 := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih =>
    cases x <;> simp [store_list_code, list_Seq, call_args, ih]

theorem init_args (g : Prop) (m : Nat) :
    call_args (init_code aw g m k) 1 2 3 4 0 := by
  simp only [init_code, init_memory, list_Seq, call_args, store_args, true_and]

theorem lookup_map (xs : List (Nat × prog × metadata)) (n : Nat) :
    ALOOKUP (MAP (prog_comp aw jump off k) xs) n =
      (ALOOKUP xs n).map (fun x => (comp aw jump off k x.1, x.2)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨i,p,md⟩
    simp only [MAP, List.map_cons, prog_comp, ALOOKUP]
    split
    · rfl
    · exact ih

theorem lookup_bound (xs : List (Nat × prog × metadata)) (n : Nat) (x : prog × metadata)
    (h : EVERY (fun (i,p,_) => reg_bound p k ∧ stack_num_stubs ≤ i + 1) xs)
    (e : ALOOKUP xs n = some x) : reg_bound x.1 k ∧ 2 < n := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rcases a with ⟨i,p,md⟩
    rw [ALOOKUP] at e
    split at e
    · cases e
      obtain ⟨⟨hp, hi⟩, _⟩ := h
      exact ⟨hp, by unfold stack_num_stubs at hi; omega⟩
    · exact ih h.2 e

theorem nonempty_of_width {α : Type} (h : arch_width_bits aw = dimindex α) : Nonempty α := by
  apply Classical.byContradiction
  intro hn
  have he := Aux.CARD_eq (UNIV : HOL.set α) [] (by simp) (fun x => (hn ⟨x⟩).elim)
  unfold dimindex at h
  rw [he] at h
  cases aw <;> simp [arch_width_bits] at h

theorem sub_eq {α : Type} (x y : word α) :
    word_add (word_mul (word_2comp (n2w 1)) x) y = word_sub y x := by
  change -(BitVec.ofNat (dimindex α) 1) * x + y = y - x
  rw [BitVec.neg_mul, BitVec.one_mul, BitVec.add_comm, BitVec.sub_eq_add_neg]

end Aux.M20PartJ
