import CakeML.Aux.M20PartL.Labels
import CakeML.Compiler.Backend.Semantics.StackProps
import CakeML.Aux.M13PartG.Elim
import CakeML.Aux.PartA.Spt

open HOL stackSem stack_to_lab
namespace Aux.M20PartL

theorem noRet {α β γ : Type} (t : Prop) (p : stackLang.prog) (y z : Nat) (cs bs : List Nat) :
    (flatten t p y z cs bs).2.1 →
      ∀ s : state α β γ, IS_SOME (evaluate (p,s)).1 := by
  have hb (r : Option (result α)) (h : ¬ bad_fun_return r) : IS_SOME r := by
    cases r <;> simp_all [bad_fun_return, IS_SOME]
  have hnz (r : Option (result α)) (h : r ≠ none) : IS_SOME r := by
    cases r <;> simp_all [IS_SOME]
  fun_induction flatten t p y z cs bs <;> simp_all only [false_implies, true_implies]
  case case4 | case5 =>
    rename_i ih ih'
    intro hn s
    rw [evaluate_def]
    simp only
    split
    · rename_i he
      rcases hn with h | h
      · have ht := ih h s
        rw [he] at ht
        exact False.elim ht
      · exact ih' h _
    · rename_i he
      revert he
      generalize (evaluate _).1 = z
      cases z <;> simp [IS_SOME]
  case case9 =>
    rename_i ih ih'
    intro hn s
    rw [evaluate_def]
    simp only
    repeat' first | exact True.intro | exact ih s | exact ih' hn s | split
  case case19 =>
    rename_i ih
    intro hn s
    rw [evaluate_def]
    simp only
    repeat' first | exact True.intro | exact ih hn _ | split
    exact hnz _ (by assumption)
  case case20 =>
    rename_i ih ih'
    intro hn s
    rw [evaluate_def]
    simp only
    repeat' first | exact True.intro | exact ih hn.1 _ | exact ih' hn.2 _ | split
    exact hnz _ (by assumption)
  all_goals
    intro s
    rw [evaluate_def]
    simp only
    repeat' first | exact True.intro | exact hb _ (by assumption) | split

theorem halt {α β γ : Type} (f : spt Nat) (aw : asm.arch_width) (jump : Prop)
    (off : Int × Int) (gen : Prop) (mh k l : Nat) (code : List (Nat × stackLang.prog × backend_common.metadata))
    (s : state α β γ)
    (hs : sptree.subspt (sptree.fromAList (stack_names.compile f
        (stack_remove.compile aw jump off gen mh k l code))) s.code)
    (hc : s.clock ≠ 0) :
    ∃ t, evaluate (.Call none (.inl 1) none,s) = (some (.Halt (.Word (n2w 0))),t) ∧
      t.ffi = s.ffi ∧ t.clock = s.clock - 1 := by
  have hl : find_code (.inl 1) s.regs s.code = some (stack_names.comp f (stack_remove.halt_inst 0)) := by
    have hx := Aux.M13PartG.subspt_lookup _ _ hs 1
    simp only [stack_names.compile,stack_remove.compile,stack_remove.init_stubs,
      List.cons_append,MAP,List.map_cons,stack_names.prog_comp,sptree.fromAList,Aux.lookup_insert] at hx
    simp only [Nat.one_ne_zero, ↓reduceIte] at hx
    rw [find_code, hx _ rfl]
    rfl
  let r := stack_names.find_name f 1
  have hi (u : state α β γ) : evaluate (.Inst (.Const r 0),u) =
      (none,set_var r (.Word (n2w 0)) u) := by
    rw [evaluate_def]
    have hn : Num 0 = 0 := by
      have hn : (0 : Int) = ↑(Num 0) := Classical.epsilon_spec (p := fun n : Nat => (0 : Int) = ↑n) ⟨0,rfl⟩
      omega
    simp [inst, assign, word_exp, set_word, i2w, hn]
  have hh (u : state α β γ) : evaluate (.Halt r,set_var r (.Word (n2w 0)) u) =
      (some (.Halt (.Word (n2w 0))),empty_env (set_var r (.Word (n2w 0)) u)) := by
    rw [evaluate_def]
    simp [get_var,set_var,FLOOKUP,FUPDATE]
  have hq (u : state α β γ) : evaluate (stack_names.comp f (stack_remove.halt_inst 0),u) =
      (some (.Halt (.Word (n2w 0))),empty_env (set_var r (.Word (n2w 0)) u)) := by
    simp only [stack_remove.halt_inst,stackLang.const_inst,stack_names.comp,stack_names.inst_find_name]
    rw [evaluate_def]
    simp only
    rw [hi]
    exact hh u
  rw [evaluate_def]
  simp only [hl,hc,if_false,Option.isSome_none, Bool.false_eq_true,hq,bad_fun_return]
  exact ⟨_,rfl,rfl,rfl⟩

end Aux.M20PartL
