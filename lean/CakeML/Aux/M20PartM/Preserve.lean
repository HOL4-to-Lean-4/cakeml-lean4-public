import CakeML.Aux.M20PartM.Basic

noncomputable section
namespace Aux.M20PartM
open Classical HOL stackProps stack_to_lab
open labLang hiding prog
open misc (append app_list)
open stackLang (prog)
open backend_common (metadata)
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false


open stackLang (gc_stub_location)
open stack_alloc (word_gc_code)
open asm (arch_width)
open bvl_to_bvi (InitGlobals_location)
set_option maxRecDepth 5000

theorem gcEmpty (aw : arch_width) (c : data_to_word.config) :
    extract_labels (word_gc_code aw c) = [] := by
  unfold word_gc_code
  split
  · rfl
  · rfl
  · rename_i gs _
    cases gs <;> rfl

def valid (v : Nat × prog × metadata) :=
  EVERY (fun (l1,l2) => l1 = v.1 ∧ l2 ≠ 0 ∧ l2 ≠ 1) (extract_labels v.2.1) ∧
    ALL_DISTINCT (extract_labels v.2.1)

theorem validAlloc (x : Nat × prog × metadata) (h : valid x) : valid (stack_alloc.prog_comp x) := by
  obtain ⟨n,p,md⟩ := x
  have a := stack_allocProof.stack_alloc_lab_pres n (stack_alloc.next_lab p 2) p ()
    ⟨h.1,h.2,Nat.le_refl _⟩
  exact ⟨a.1,a.2.1⟩

theorem validRemove (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat)
    (x : Nat × prog × metadata) (h : valid x) : valid (stack_remove.prog_comp aw jump off k x) := by
  obtain ⟨n,p,md⟩ := x
  simpa only [valid, stack_remove.prog_comp, ← stack_removeProof.stack_remove_lab_pres] using h

theorem validNames (f : spt Nat) (x : Nat × prog × metadata) (h : valid x) :
    valid (stack_names.prog_comp f x) := by
  simpa only [valid, stack_names.prog_comp, ← stack_namesProof.stack_names_lab_pres] using h

theorem validRaw (i : spt Nat) (x : Nat × prog × metadata) (h : valid x) :
    valid (x.1,stack_rawcall.comp_top i x.2.1,x.2.2) := by
  simpa only [valid, (stack_rawcallProof.extract_labels_comp i x.2.1).2] using h

theorem validStubs (aw : arch_width) (gen : Prop) (mh k start : Nat) :
    EVERY valid (stack_remove.init_stubs aw gen mh k start) := by
  have h (a t : Nat) (ls : List (Int ⊕ Nat)) :
      extract_labels (stack_remove.store_list_code aw a t ls) = [] := by
    induction ls with
    | nil => rfl
    | cons x xs ih =>
      cases x <;> simp only [stack_remove.store_list_code, extract_labels, ih] <;> rfl
  simp only [stack_remove.init_stubs, EVERY, valid, stack_remove.init_code, stack_remove.init_memory,
    stack_remove.halt_inst, stackLang.move, stackLang.load_inst, stackLang.store_inst, stackLang.left_shift_inst,
      stackLang.right_shift_inst, stackLang.add_bytes_in_word_inst, stackLang.add_inst,
      stackLang.sub_inst, stackLang.const_inst, stackLang.While, stackLang.list_Seq, extract_labels, h, List.nil_append, ALL_DISTINCT, and_self]

theorem distinct (ls : List Nat) (d : ALL_DISTINCT ls)
    (h : EVERY (fun n => n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ gc_stub_location) ls) :
    ALL_DISTINCT (0::1::2::gc_stub_location::ls) := by
  rw [everyMem] at h
  simp [ALL_DISTINCT, d, gc_stub_location, backend_common.stack_num_stubs]
  simp [gc_stub_location, backend_common.stack_num_stubs] at h
  grind

abbrev Program := List (Nat × prog × metadata)

def stages (aw : arch_width) (f : spt Nat) (j : Prop) (off : Int × Int) (k : Nat)
    (ps : Program) :=
  stack_names.compile f (MAP (stack_remove.prog_comp aw j off k) (MAP stack_alloc.prog_comp ps))

theorem validStages (aw : arch_width) (f : spt Nat) (j : Prop) (off : Int × Int) (k : Nat)
    (ps : Program) (h : EVERY valid ps) :
    EVERY valid (stages aw f j off k ps) := by
  rw [everyMem]
  intro x hx
  obtain ⟨_,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,hb,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,hc,rfl⟩ := List.mem_map.mp hb
  exact validNames _ _ (validRemove _ _ _ _ _ (validAlloc _ ((everyMem ..).mp h y hc)))

theorem validCompiled (aw : arch_width) (f : spt Nat) (j : Prop) (off : Int × Int)
    (gen : Prop) (mh k : Nat) (dc : data_to_word.config) (ps : Program) (h : EVERY valid ps) :
    EVERY valid (stack_names.compile f (stack_remove.compile aw j off gen mh k InitGlobals_location
      (stack_alloc.compile aw dc (stack_rawcall.compile ps)))) := by
  rw [everyMem]
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  apply validNames
  rcases List.mem_append.mp hy with hs | hs
  · exact (everyMem ..).mp (validStubs ..) _ hs
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hs
  apply validRemove
  rcases List.mem_append.mp hz with hg | hg
  · simp only [stack_alloc.stubs, List.mem_singleton] at hg
    subst z
    simp [valid, extract_labels, gcEmpty, EVERY, ALL_DISTINCT]
  obtain ⟨_,ha,rfl⟩ := List.mem_map.mp hg
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
  exact validAlloc _ (validRaw _ _ ((everyMem ..).mp h v hv))

end Aux.M20PartM
