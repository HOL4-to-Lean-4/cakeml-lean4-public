import CakeML.Compiler.Backend.WordToWord
import CakeML.Compiler.Backend.Semantics.WordConvs

open Classical HOL wordLang word_alloc wordConvs reg_alloc
noncomputable section
namespace Aux.M13PartB

/-- A program without labels and handlers. -/
def Leaf (p : wordLang.prog) : Prop := extract_labels p = [] ∧ ∀ n, good_handlers n p

/-- `Red p q`: `q` is `p` with some instructions replaced by moves or removed. -/
inductive Red : wordLang.prog → wordLang.prog → Prop
  | refl (p) : Red p p
  | move {p} (n xs) : Leaf p → Red p (.Move n xs)
  | skip {p} : Leaf p → Red p .Skip
  | seq {p q p' q'} : Red p p' → Red q q' → Red (.Seq p q) (.Seq p' q')
  | seqL {p q q'} : Red p .Skip → Red q q' → Red (.Seq p q) q'
  | seqR {p q p'} : Red p p' → Red q .Skip → Red (.Seq p q) p'
  | ifs {p q p' q'} (c r i) : Red p p' → Red q q' → Red (.If c r i p q) (.If c r i p' q')
  | ifSkip {p q} (c r i) : Red p .Skip → Red q .Skip → Red (.If c r i p q) .Skip
  | loop {p p'} (n e) : Red p p' → Red (.Loop n p e) (.Loop n p' e)
  | mt {p p'} : Red p p' → Red (.MustTerminate p) (.MustTerminate p')
  | callN {p p'} (v s l1 l2 d a) : Red p p' →
      Red (.Call (some (v, s, p, l1, l2)) d a none) (.Call (some (v, s, p', l1, l2)) d a none)
  | callS {p p' q q'} (v s l1 l2 d a w m1 m2) : Red p p' → Red q q' →
      Red (.Call (some (v, s, p, l1, l2)) d a (some (w, q, m1, m2)))
        (.Call (some (v, s, p', l1, l2)) d a (some (w, q', m1, m2)))

theorem Red.labels {p q : wordLang.prog} (h : Red p q) : extract_labels q = extract_labels p := by
  induction h <;> simp_all [extract_labels, Leaf]

theorem Red.handlers {p q : wordLang.prog} (h : Red p q) (n : Nat) :
    good_handlers n q ↔ good_handlers n p := by
  induction h <;> simp_all [good_handlers, Leaf]

theorem Red.code {p q : wordLang.prog} (h : Red p q) :
    HOL.SUBSET (get_code_labels q) (get_code_labels p) := by
  induction h <;>
    simp_all only [get_code_labels, HOL.SUBSET, HOL.UNION, HOL.EMPTY] <;> grind

theorem Red.flat {p q : wordLang.prog} (h : Red p q) : flat_exp_conventions p → flat_exp_conventions q := by
  induction h <;> simp_all [flat_exp_conventions]

theorem Red.wf {p q : wordLang.prog} (h : Red p q) : wf_cutsets p → wf_cutsets q := by
  induction h <;> simp_all [wf_cutsets]

theorem Red.created {p q : wordLang.prog} (h : Red p q) (P : wordLang.prog → Prop) :
    not_created_subprogs P p → not_created_subprogs P q := by
  induction h <;> simp_all [not_created_subprogs]

theorem Red.inst_ok {p q : wordLang.prog} (h : Red p q) (c : asm.asm_config) :
    full_inst_ok_less c p → full_inst_ok_less c q := by
  induction h <;> simp_all [full_inst_ok_less]

theorem Red.every_inst {p q : wordLang.prog} (h : Red p q) (P : asm.inst → Prop) :
    wordConvs.every_inst P p → wordConvs.every_inst P q := by
  induction h <;> simp_all [wordConvs.every_inst]

theorem Red.stack {p q : wordLang.prog} (h : Red p q) (P : Nat → Prop) :
    every_stack_var P p → every_stack_var P q := by
  induction h <;> simp_all [every_stack_var]

theorem Red.call {p q : wordLang.prog} (h : Red p q) : call_arg_convention p → call_arg_convention q := by
  induction h with
  | refl => exact id
  | move | skip => exact fun _ => trivial
  | seq _ _ h g => exact fun a => ⟨h a.1, g a.2⟩
  | seqL _ _ _ g => exact fun a => g a.2
  | seqR _ _ h _ => exact fun a => h a.1
  | ifs _ _ _ _ _ h g => exact fun a => ⟨h a.1, g a.2⟩
  | ifSkip => exact fun _ => trivial
  | loop _ _ _ h => exact h
  | mt _ h => exact h
  | callN _ _ _ _ _ _ _ h =>
    simp only [call_arg_convention]; exact fun a => ⟨a.1, a.2.1, h a.2.2.1, trivial⟩
  | callS _ _ _ _ _ _ _ _ _ _ _ h g =>
    simp only [call_arg_convention]; exact fun a => ⟨a.1, a.2.1, h a.2.2.1, a.2.2.2.1, g a.2.2.2.2⟩

theorem Red.pre_alloc {p q : wordLang.prog} (h : Red p q) :
    pre_alloc_conventions p → pre_alloc_conventions q :=
  fun hp => ⟨h.stack _ hp.1, h.call hp.2⟩

/-! ### Dead code removal -/

theorem leaf_move (n xs) : Leaf (.Move n xs) := ⟨rfl, fun _ => trivial⟩

theorem remove_dead_red : ∀ (fuel bits : Nat) (p : wordLang.prog) (live : HOL.num_set)
    (nlive : List stackLang.store_name) (lt : List (HOL.num_set × HOL.num_set)),
    Red p (remove_dead_fuel fuel bits p live nlive lt).1 := by
  intro fuel
  induction fuel with
  | zero => intro bits p live nlive lt; rw [remove_dead_fuel]; exact .refl _
  | succ fuel ih =>
    intro bits p live nlive lt
    cases p with
    | Move pri ls =>
      rw [remove_dead_fuel]; dsimp only; split
      · exact .skip (leaf_move _ _)
      · exact .move _ _ (leaf_move _ _)
    | Inst i =>
      rw [remove_dead_fuel]; split
      · exact .skip ⟨rfl, fun _ => trivial⟩
      · exact .refl _
    | Get n s =>
      rw [remove_dead_fuel]; split
      · exact .skip ⟨rfl, fun _ => trivial⟩
      · exact .refl _
    | OpCurrHeap b n s =>
      rw [remove_dead_fuel]; split
      · exact .skip ⟨rfl, fun _ => trivial⟩
      · exact .refl _
    | LocValue r l =>
      rw [remove_dead_fuel]; split
      · exact .skip ⟨rfl, fun _ => trivial⟩
      · exact .refl _
    | Set s e =>
      cases e with
      | Var r =>
        simp only [remove_dead_fuel]; split
        · exact .skip ⟨rfl, fun _ => trivial⟩
        · exact .refl _
      | _ => simp only [remove_dead_fuel]; exact .refl _
    | Seq p q =>
      rw [remove_dead_fuel]
      have hq := ih bits q live nlive lt
      have hp := ih bits p (remove_dead_fuel fuel bits q live nlive lt).2.1
        (remove_dead_fuel fuel bits q live nlive lt).2.2 lt
      generalize remove_dead_fuel fuel bits q live nlive lt = x at hp hq ⊢
      rcases x with ⟨q', b, c⟩
      dsimp only at hp hq ⊢
      generalize remove_dead_fuel fuel bits p b c lt = y at hp ⊢
      rcases y with ⟨p', b', c'⟩
      dsimp only at hp ⊢
      split
      · next h => subst h; exact .seqL hp hq
      · split
        · next h => subst h; exact .seqR hp hq
        · exact .seq hp hq
    | MustTerminate p =>
      rw [remove_dead_fuel]; exact .mt (ih bits p live nlive lt)
    | If c r i p q =>
      rw [remove_dead_fuel]
      have hq := ih bits q live nlive lt
      have hp := ih bits p live nlive lt
      generalize remove_dead_fuel fuel bits q live nlive lt = x at hq ⊢
      generalize remove_dead_fuel fuel bits p live nlive lt = y at hp ⊢
      rcases x with ⟨q', b, c⟩
      rcases y with ⟨p', b', c'⟩
      dsimp only at hp hq ⊢
      split
      · next h =>
        obtain ⟨h1, h2⟩ := h
        subst h1 h2
        exact .ifSkip _ _ _ hp hq
      · exact .ifs _ _ _ hp hq
    | Loop n p e =>
      rw [remove_dead_fuel]; exact .loop _ _ (ih bits p n [] _)
    | Call r d a h =>
      rcases r with _ | ⟨v, s, p, l1, l2⟩
      · rw [remove_dead_fuel]; exact .refl _
      · rw [remove_dead_fuel]
        rcases h with _ | ⟨w, q, m1, m2⟩
        · exact .callN _ _ _ _ _ _ (ih bits p live nlive lt)
        · exact .callS _ _ _ _ _ _ _ _ _ (ih bits p live nlive lt) (ih bits q live nlive lt)
    | _ => simp only [remove_dead_fuel]; exact .refl _

/-! ### Common subexpression elimination -/

open word_cse

theorem add_data_red (d : knowledge) (r : Nat) (i : List Nat) {x : wordLang.prog} (h : Leaf x) :
    Red x (add_to_data_aux d r i x).2 := by
  unfold add_to_data_aux
  split
  · dsimp only; split <;> exact .move _ _ h
  · dsimp only; split <;> exact .refl _

theorem add_load_red (d : knowledge) (r : Nat) (i : List Nat) {x : wordLang.prog} (h : Leaf x) :
    Red x (add_to_load_aux d r i x).2 := by
  unfold add_to_load_aux
  split
  · dsimp only; split <;> exact .move _ _ h
  · dsimp only; split <;> exact .refl _

theorem leaf_inst (i) : Leaf (.Inst i) := ⟨rfl, fun _ => trivial⟩

theorem cseInst_red (d : knowledge) (i : asm.inst) : Red (.Inst i) (word_cseInst d i).2 := by
  cases i with
  | Skip => exact .refl _
  | Const r w =>
    simp only [word_cseInst]
    split
    · exact .refl _
    · unfold add_to_data_const; dsimp only; split <;> exact .refl _
  | Arith a =>
    simp only [word_cseInst]
    split
    · exact add_data_red _ _ _ (leaf_inst _)
    · exact .refl _
  | Mem op r a =>
    cases a with
    | Addr a w =>
      simp only [word_cseInst]
      split
      · exact .refl _
      · split
        · exact .refl _
        · exact add_load_red _ _ _ (leaf_inst _)
  | FP f => exact .refl _

theorem cse_red (p : wordLang.prog) : ∀ d : knowledge, Red p (word_cse d p).2 := by
  match p with
  | .Inst i => intro d; rw [word_cse]; exact cseInst_red d i
  | .Get r x =>
    intro d; rw [word_cse]
    split
    · split <;> exact .refl _
    · split <;> exact .move _ _ ⟨rfl, fun _ => trivial⟩
  | .Set x e =>
    intro d; rw [word_cse]
    split
    · exact .refl _
    · dsimp only
      split
      · exact .refl _
      · split <;> exact .refl _
  | .MustTerminate p => intro d; rw [word_cse]; exact .mt (cse_red p d)
  | .Seq p q => intro d; rw [word_cse]; exact .seq (cse_red p d) (cse_red q _)
  | .If c r i p q => intro d; rw [word_cse]; exact .ifs _ _ _ (cse_red p d) (cse_red q _)
  | .OpCurrHeap b r1 r2 =>
    intro d; rw [word_cse]; dsimp only
    split
    · exact .refl _
    · exact add_data_red _ _ _ ⟨rfl, fun _ => trivial⟩
  | .LocValue r l => intro d; rw [word_cse]; exact add_data_red _ _ _ ⟨rfl, fun _ => trivial⟩
  | .Loop n p e => intro d; rw [word_cse]; exact .loop _ _ (cse_red p _)
  | .Skip | .Move _ _ | .Call _ _ _ _ | .Store _ _ | .Assign _ _ | .Raise _ | .Return _ _ | .Tick
  | .Alloc _ _ | .Install _ _ _ _ _ _ | .DataBufferWrite _ _ | .FFI _ _ _ _ _ _
  | .StoreConsts _ _ _ _ _ | .ShareInst _ _ _ | .Break _ | .Continue _ | .PtrEq _ _ _ _ _ =>
    intro d; rw [word_cse]; exact .refl _

end Aux.M13PartB
