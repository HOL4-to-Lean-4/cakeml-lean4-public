import CakeML.Compiler.Backend.Semantics.StackProps
import CakeML.Compiler.Backend.StackRemove
import CakeML.Aux.PartA.Spt

open Classical HOL asm backend_common stackLang stackProps stack_remove
noncomputable section
namespace Aux.M20PartJ
set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2000000
variable (c : asm_config) (aw : arch_width) (jump : Prop) (k : Nat)

theorem load_name (b : Nat) (w : Int) :
    addr_name .Load (.Addr b w) c ↔ reg_name b c ∧ int_offset_ok c.addr_offset w := by
  simp only [stack_asm_name, inst_name, addr_name]
  rw [if_pos (by exact Or.inl rfl)]

theorem store_name_ok (b : Nat) (w : Int) :
    addr_name .Store (.Addr b w) c ↔ reg_name b c ∧ int_offset_ok c.addr_offset w := by
  simp only [stack_asm_name, inst_name, addr_name]
  rw [if_pos (by exact Or.inr (Or.inl rfl))]

theorem single_names (hi : ∀ n, n ≤ max_stack_alloc →
    c.valid_imm (.inl .Sub) (int_of_num (n * arch_bytes aw)) ∧
    c.valid_imm (.inl .Add) (int_of_num (n * arch_bytes aw)))
    (hk : reg_name k c) (n : Nat) (hn : n ≤ max_stack_alloc) (h1 : reg_name 1 c) :
    stack_asm_name c (single_stack_alloc aw jump k n) ∧
    stack_asm_name c (single_stack_free aw k n) ∧
    stack_asm_name c (.Inst (.Arith (.Binop .Sub k k (.Imm (word_offset aw n))))) := by
  obtain ⟨ha,hb⟩ := hi n hn
  simp at ha hb
  unfold single_stack_alloc
  split <;> simp [single_stack_free, halt_inst, stack_asm_name, inst_name, arith_name,
    reg_imm_name, hk, word_offset, Nat.mul_comm (arch_bytes aw), ha, hb, h1]

theorem stack_names (hi : ∀ n, n ≤ max_stack_alloc →
    c.valid_imm (.inl .Sub) (int_of_num (n * arch_bytes aw)) ∧
    c.valid_imm (.inl .Add) (int_of_num (n * arch_bytes aw)))
    (hk : reg_name k c) (h1 : reg_name 1 c) (n : Nat) :
    stack_asm_name c (stack_alloc aw jump k n) ∧
    stack_asm_name c (stack_free aw k n) ∧
    stack_asm_name c (upshift aw k n) ∧ stack_asm_name c (downshift aw k n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [stack_alloc, stack_free, upshift, downshift]
    by_cases h : n ≤ max_stack_alloc
    · obtain ⟨a,b,d⟩ := single_names c aw jump k hi hk n h h1
      by_cases hz : n = 0
      · simp only [if_pos hz, if_pos h]
        exact ⟨trivial, trivial, b, d⟩
      · simp only [if_neg hz, if_pos h]
        exact ⟨a,b,b,d⟩
    · have hz : n ≠ 0 := by omega
      obtain ⟨a,b,d⟩ := single_names c aw jump k hi hk max_stack_alloc (Nat.le_refl _) h1
      obtain ⟨e,f,g,i⟩ := ih (n - max_stack_alloc) (by unfold max_stack_alloc at *; omega)
      simp only [if_neg hz, if_neg h]
      exact ⟨⟨a,e⟩, ⟨b,f⟩, ⟨b,g⟩, ⟨d,i⟩⟩

theorem shift_bound (hw : arch_width_bits aw = isa_bits c) :
    0 < arch_shift aw ∧ arch_shift aw + 1 < isa_bits c := by
  rw [← hw]
  cases aw <;> decide

theorem comp_name (hw : arch_width_bits aw = isa_bits c)
    (h0 : int_offset_ok c.addr_offset (int_of_num 0))
    (hi : ∀ n, n ≤ max_stack_alloc →
      c.valid_imm (.inl .Sub) (int_of_num (n * arch_bytes aw)) ∧
      c.valid_imm (.inl .Add) (int_of_num (n * arch_bytes aw)))
    (hs : ∀ s, int_offset_ok c.addr_offset (store_offset aw s))
    (hk2 : reg_name (k + 2) c) (hk1 : reg_name (k + 1) c) (hk : reg_name k c)
    (hne : k ≠ 0) (p : prog) :
    stack_asm_name c p → stack_asm_remove c p →
      stack_asm_name c (comp aw jump c.addr_offset k p) := by
  have h1 : reg_name 1 c := by unfold reg_name at *; omega
  have h2 : reg_name 2 c := by unfold reg_name at *; omega
  have h3 : reg_name 3 c := by unfold reg_name at *; omega
  have hb := (hi 1 (by exact Nat.succ_le_succ (Nat.zero_le _))).2
  simp at hb h0
  obtain ⟨hpos, hlt⟩ := shift_bound c aw hw
  have stk := stack_names c aw jump k hi hk h1
  induction p using stack_remove.comp.induct aw c.addr_offset with
  | case22 ret dest exc ih1 ih2 =>
    rcases ret with _ | ⟨p,r,l,m⟩ <;> rcases exc with _ | ⟨q,a,b⟩ <;>
      simp only [comp, stack_asm_name, stack_asm_remove] at * <;> grind
  | case23 p =>
    have e : comp aw jump c.addr_offset k p = p := by rw [comp] <;> assumption
    rw [e]; exact fun h _ => h
  | case6 n => intro _ _; rw [comp]; exact (stk n).2.1
  | case7 n => intro _ _; rw [comp]; exact (stk n).1
  | case9 r n w h =>
    intro _ hr
    rw [comp]
    simp only [show ¬int_offset_ok c.addr_offset (word_offset aw n) from h, if_false, stack_store]
    exact ⟨(stk n).2.2.1, ⟨hr, (store_name_ok c k _).mpr ⟨hk,h0⟩⟩, (stk n).2.2.2⟩
  | case11 r n w h =>
    intro _ hr
    rw [comp]
    simp only [show ¬int_offset_ok c.addr_offset (word_offset aw n) from h, if_false, stack_load]
    refine ⟨?_, (stack_names c aw jump r hi hr h1 n).2.2.1, ?_⟩
    · exact ⟨fun _ => Or.inr ⟨rfl, rfl⟩, hr, hk, hk⟩
    · exact ⟨hr, (load_name c r _).mpr ⟨hr,h0⟩⟩
  | _ =>
    simp_all +zetaDelta [comp, stack_asm_name, stack_asm_remove, list_Seq, copy_loop,
      copy_each, While, inst_name, arith_name, reg_imm_name, load_name, store_name_ok]
    all_goals grind

theorem store_names (xs : List (Int ⊕ Nat)) (r t : Nat)
    (h0 : int_offset_ok c.addr_offset (int_of_num 0))
    (hb : c.valid_imm (.inl .Add) (int_of_num (arch_bytes aw)))
    (hr : reg_name r c) (ht : reg_name t c)
    (hx : ∀ i, Sum.inr i ∈ xs → reg_name i c) :
    stack_asm_name c (store_list_code aw r t xs) := by
  simp at hb h0
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    have tail := ih fun i h => hx i (List.mem_cons_of_mem _ h)
    cases x with
    | inl w =>
      simp [store_list_code, list_Seq, stack_asm_name, inst_name, arith_name, reg_imm_name,
        store_name_ok, tail, ht, hr, h0, hb]
    | inr i =>
      have hh := hx i (by simp)
      simp [store_list_code, list_Seq, stack_asm_name, inst_name, arith_name, reg_imm_name,
        store_name_ok, tail, hh, hr, h0, hb]

theorem update_regs (xs : List (store_name × (Int ⊕ Nat))) (f : store_name → Int ⊕ Nat)
    (hf : ∀ x i, f x = .inr i → reg_name i c)
    (hb : ∀ x i, (x, Sum.inr i) ∈ xs → reg_name i c) :
    ∀ x i, misc.UPDATE_LIST f xs x = .inr i → reg_name i c := by
  induction xs generalizing f with
  | nil => exact hf
  | cons a xs ih =>
    rcases a with ⟨y,v⟩
    apply ih (UPDATE y v f) _ (fun x i h => hb x i (List.mem_cons_of_mem _ h))
    intro x i h
    rw [UPDATE] at h
    split at h
    · exact hb y i (by simp [h])
    · exact hf x i h

theorem init_names (g : Prop) (m : Nat)
    (hw : arch_width_bits aw = isa_bits c)
    (h0 : int_offset_ok c.addr_offset (int_of_num 0))
    (hb : c.valid_imm (.inl .Add) (int_of_num (arch_bytes aw)))
    (h7 : reg_name 7 c) (hk2 : reg_name (k+2) c) (hk1 : reg_name (k+1) c)
    (hk : reg_name k c) : stack_asm_name c (init_code aw g m k) := by
  have hr0 : reg_name 0 c := by unfold reg_name at *; omega
  have hr1 : reg_name 1 c := by unfold reg_name at *; omega
  have hr2 : reg_name 2 c := by unfold reg_name at *; omega
  have hr3 : reg_name 3 c := by unfold reg_name at *; omega
  have hr4 : reg_name 4 c := by unfold reg_name at *; omega
  have hr5 : reg_name 5 c := by unfold reg_name at *; omega
  have hr6 : reg_name 6 c := by unfold reg_name at *; omega
  have hm : stack_asm_name c
      (store_list_code aw (k+1) 0 (MAP (store_init g k) (REVERSE store_list))) := by
    apply store_names c aw _ _ _ h0 hb hk1 hr0
    intro i h
    obtain ⟨x, _, e⟩ := List.mem_map.mp h
    unfold store_init at e
    refine update_regs c _ _ ?_ ?_ x i e
    · simp [K]
    · intro y j hy
      simp only [List.mem_cons, Prod.mk.injEq, Sum.inr.injEq, List.not_mem_nil] at hy
      split at hy <;>
        rcases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | h <;> first | assumption | contradiction
  simp only [MAP, REVERSE, List.map_reverse] at hm
  obtain ⟨hpos,hlt⟩ := shift_bound c aw hw
  simp at h0 hb
  simp [init_code, init_memory, list_Seq, stack_asm_name, inst_name, arith_name, reg_imm_name,
    load_name, store_name_ok, h0, hb, hm, hk, hk1, hk2, h7, hr0, hr1, hr2, hr3, hr4, hr5, hr6]
  omega

end Aux.M20PartJ
