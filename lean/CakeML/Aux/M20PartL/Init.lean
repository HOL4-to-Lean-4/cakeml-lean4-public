import CakeML.Compiler.Backend.Proofs.StackRemoveProof
import CakeML.Compiler.Backend.Proofs.StackAllocProof

open HOL stack_removeProof stackSem
namespace Aux.M20PartL

theorem init_fields {α β γ : Type} (aw : asm.arch_width) (ggc : Prop) (mh : Nat)
    (bm : List (word α)) (sp : Nat)
    (co : Nat → β × List (Nat × stackLang.prog × backend_common.metadata) × List (word α))
    (j : Prop) (off : Int × Int) (k : Nat) (code : spt (stackLang.prog × backend_common.metadata))
    (s : state α β γ) :
    let t := make_init_any aw ggc mh bm sp co j off k code s
    (t.code_buffer.buffer = [] ∧ t.data_buffer.buffer = []) ∧
      t.compile = fun c p => s.compile c (MAP (stack_remove.prog_comp aw j off k) p) := by
  unfold make_init_any make_init_opt
  cases he : evaluate (stack_remove.init_code aw ggc mh k,s) with
  | mk res t =>
    have h := (stackProps.evaluate_consts _ _ _ _ he).2.2.2.2.2.2.2
    cases res with
    | some => exact ⟨⟨rfl,rfl⟩,rfl⟩
    | none =>
      simp only
      by_cases hh : init_prop ggc mh sp (get_stack_heap_limit mh (read_pointers s))
          (init_reduce aw ggc j off k code bm sp co t) <;> simp only [hh, if_true, if_false]
      · obtain ⟨_,_,_,_,hp⟩ := hh
        refine ⟨⟨hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,rfl⟩,?_⟩
        simp only [init_reduce,h]
      · simp

theorem oracle {α β γ : Type} (aw : asm.arch_width) (ggc : Prop) (mh : Nat)
    (bm : List (word α)) (sp : Nat)
    (co co' oc oc' : Nat → β × List (Nat × stackLang.prog × backend_common.metadata) × List (word α))
    (j : Prop) (off : Int × Int) (k : Nat) (code cs : spt (stackLang.prog × backend_common.metadata))
    (s s' : state α β γ) (cfg : data_to_word.config)
    (h : s = {s' with compile_oracle := s.compile_oracle}) :
    stack_allocProof.make_init cfg cs oc (make_init_any aw ggc mh bm sp co j off k code s) =
      {stack_allocProof.make_init cfg cs oc' (make_init_any aw ggc mh bm sp co' j off k code s') with
        compile_oracle := oc} := by
  rw [make_init_any_oracle_cong _ _ _ aw ggc mh bm sp co j off k code co' h]
  rfl

end Aux.M20PartL
