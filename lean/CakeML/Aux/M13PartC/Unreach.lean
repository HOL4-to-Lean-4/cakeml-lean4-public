import CakeML.Compiler.Backend.WordUnreach
import CakeML.Compiler.Backend.Semantics.WordConvs

/-! Generic preservation of program predicates by `SimpSeq` and `Seq_assoc_right`. -/

open Classical
noncomputable section
namespace Aux.M13PartC
open HOL wordLang word_unreach wordConvs asm

/-- A program predicate that is kept when subprograms are replaced by a `Q`-preserving map. -/
structure Cong (Q : wordLang.prog → Prop) : Prop where
  skip : Q .Skip
  move : ∀ n l, Q (.Move n l)
  seq : ∀ p q, Q (.Seq p q) ↔ Q p ∧ Q q
  ite : ∀ (G : wordLang.prog → wordLang.prog), (∀ p, Q p → Q (G p)) →
    ∀ c r ri p q, Q (.If c r ri p q) → Q (.If c r ri (G p) (G q))
  must : ∀ (G : wordLang.prog → wordLang.prog), (∀ p, Q p → Q (G p)) →
    ∀ p, Q (.MustTerminate p) → Q (.MustTerminate (G p))
  loop : ∀ (G : wordLang.prog → wordLang.prog), (∀ p, Q p → Q (G p)) →
    ∀ a p b, Q (.Loop a p b) → Q (.Loop a (G p) b)
  call : ∀ (G : wordLang.prog → wordLang.prog), (∀ p, Q p → Q (G p)) →
    ∀ x1 x2 p x3 x4 d a h, Q (.Call (some (x1,x2,p,x3,x4)) d a h) →
      Q (.Call (some (x1,x2,G p,x3,x4)) d a (h.map fun (y1,q,y2,y3) => (y1,G q,y2,y3)))

theorem dest_Seq_Move_some {p : wordLang.prog} {n l r} (h : dest_Seq_Move p = some (n,l,r)) :
    (p = .Move n l ∧ r = .Skip) ∨ p = .Seq (.Move n l) r := by
  unfold dest_Seq_Move at h
  split at h <;> simp_all

theorem Cong.simpSeq {Q : wordLang.prog → Prop} (C : Cong Q) {p q : wordLang.prog}
    (hp : Q p) (hq : Q q) : Q (SimpSeq p q) := by
  unfold SimpSeq
  dsimp only
  split
  · exact hp
  · split
    · exact hq
    · exact hp
    · exact hp
    · exact hp
    · exact hp
    · split
      · exact (C.seq _ _).2 ⟨hp, hq⟩
      · next hd =>
        split
        · exact C.move _ _
        · refine (C.seq _ _).2 ⟨C.move _ _, ?_⟩
          rcases dest_Seq_Move_some hd with ⟨_, rfl⟩ | rfl
          · exact C.skip
          · exact ((C.seq _ _).1 hq).2
    · exact (C.seq _ _).2 ⟨hp, hq⟩

theorem Cong.assoc_fuel {Q : wordLang.prog → Prop} (C : Cong Q) (fuel : Nat) :
    ∀ p acc : wordLang.prog, Q p → Q acc → Q (Seq_assoc_right_fuel fuel p acc) := by
  induction fuel with
  | zero => intro p acc _ ha; simpa only [Seq_assoc_right_fuel] using ha
  | succ fuel ih =>
    intro p acc hp ha
    have hG : ∀ p, Q p → Q (Seq_assoc_right_fuel fuel p .Skip) := fun p h => ih p _ h C.skip
    cases p with
    | Skip => simpa only [Seq_assoc_right_fuel] using ha
    | Seq p q =>
        have h := (C.seq _ _).1 hp
        simp only [Seq_assoc_right_fuel]
        exact ih _ _ h.1 (ih _ _ h.2 ha)
    | If c r ri p q =>
        simp only [Seq_assoc_right_fuel]
        exact C.simpSeq (C.ite _ hG _ _ _ _ _ hp) ha
    | MustTerminate p =>
        simp only [Seq_assoc_right_fuel]
        exact C.simpSeq (C.must _ hG _ hp) ha
    | Loop a p b =>
        simp only [Seq_assoc_right_fuel]
        exact C.simpSeq (C.loop _ hG _ _ _ hp) ha
    | Call r d a h =>
        rcases r with _ | ⟨x1,x2,p,x3,x4⟩
        · simpa only [Seq_assoc_right_fuel] using hp
        · simp only [Seq_assoc_right_fuel]
          exact C.simpSeq (C.call _ hG _ _ _ _ _ _ _ _ hp) ha
    | _ => simp only [Seq_assoc_right_fuel]; exact C.simpSeq hp ha

theorem Cong.assoc {Q : wordLang.prog → Prop} (C : Cong Q) {p q : wordLang.prog}
    (hp : Q p) (hq : Q q) : Q (Seq_assoc_right p q) := C.assoc_fuel _ p q hp hq

theorem cong_code_labels (S : HOL.set Nat) : Cong (fun p => ∀ x, get_code_labels p x → S x) := by
  constructor
  · simp [get_code_labels, HOL.EMPTY]
  · simp [get_code_labels, HOL.EMPTY]
  · intro p q; simp only [get_code_labels, HOL.UNION]; grind only
  · intro G hG c r ri p q; simp only [get_code_labels, HOL.UNION]; grind only
  · intro G hG p; simpa only [get_code_labels] using hG p
  · intro G hG a p b; simpa only [get_code_labels] using hG p
  · intro G hG x1 x2 p x3 x4 d a h
    rcases h with _ | ⟨y1,q,y2,y3⟩ <;>
      simp only [get_code_labels, HOL.UNION, HOL.EMPTY, Option.map_some, Option.map_none] <;>
      grind only

theorem cong_not_created (P : wordLang.prog → Prop) : Cong (not_created_subprogs P) := by
  constructor
  · simp [not_created_subprogs]
  · simp [not_created_subprogs]
  · intro p q; simp only [not_created_subprogs]
  · intro G hG c r ri p q; simp only [not_created_subprogs]; exact fun h => ⟨hG _ h.1, hG _ h.2⟩
  · intro G hG p; simp only [not_created_subprogs]; exact fun h => ⟨h.1, hG _ h.2⟩
  · intro G hG a p b; simpa only [not_created_subprogs] using hG p
  · intro G hG x1 x2 p x3 x4 d a h
    rcases h with _ | ⟨y1,q,y2,y3⟩ <;>
      simp only [not_created_subprogs, Option.map_some, Option.map_none]
    · exact fun h => ⟨h.1, hG _ h.2.1, trivial⟩
    · exact fun h => ⟨h.1, hG _ h.2.1, h.2.2.1, hG _ h.2.2.2⟩

theorem cong_call_arg : Cong call_arg_convention := by
  constructor
  · simp [call_arg_convention]
  · simp [call_arg_convention]
  · intro p q; simp only [call_arg_convention]
  · intro G hG c r ri p q; simp only [call_arg_convention]; exact fun h => ⟨hG _ h.1, hG _ h.2⟩
  · intro G hG p; simpa only [call_arg_convention] using hG p
  · intro G hG a p b; simpa only [call_arg_convention] using hG p
  · intro G hG x1 x2 p x3 x4 d a h
    rcases h with _ | ⟨y1,q,y2,y3⟩ <;>
      simp only [call_arg_convention, Option.map_some, Option.map_none]
    · exact fun h => ⟨h.1, h.2.1, hG _ h.2.2.1, trivial⟩
    · exact fun h => ⟨h.1, h.2.1, hG _ h.2.2.1, h.2.2.2.1, hG _ h.2.2.2.2⟩

theorem cong_stack_var (P : Nat → Prop) : Cong (every_stack_var P) := by
  constructor
  · simp [every_stack_var]
  · simp [every_stack_var]
  · intro p q; simp only [every_stack_var]
  · intro G hG c r ri p q; simp only [every_stack_var]; exact fun h => ⟨hG _ h.1, hG _ h.2⟩
  · intro G hG p; simpa only [every_stack_var] using hG p
  · intro G hG a p b; simpa only [every_stack_var] using hG p
  · intro G hG x1 x2 p x3 x4 d a h
    rcases h with _ | ⟨y1,q,y2,y3⟩ <;>
      simp only [every_stack_var, Option.map_some, Option.map_none]
    · exact fun h => ⟨h.1, hG _ h.2.1, trivial⟩
    · exact fun h => ⟨h.1, hG _ h.2.1, hG _ h.2.2⟩

theorem cong_full_inst (c : asm.asm_config) : Cong (full_inst_ok_less c) := by
  constructor
  · simp [full_inst_ok_less]
  · simp [full_inst_ok_less]
  · intro p q; simp only [full_inst_ok_less]
  · intro G hG c r ri p q; simp only [full_inst_ok_less]; exact fun h => ⟨hG _ h.1, hG _ h.2⟩
  · intro G hG p; simpa only [full_inst_ok_less] using hG p
  · intro G hG a p b; simpa only [full_inst_ok_less] using hG p
  · intro G hG x1 x2 p x3 x4 d a h
    rcases h with _ | ⟨y1,q,y2,y3⟩ <;>
      simp only [full_inst_ok_less, Option.map_some, Option.map_none]
    · exact fun h => ⟨hG _ h.1, trivial⟩
    · exact fun h => ⟨hG _ h.1, hG _ h.2⟩

theorem cong_wf_cutsets : Cong wf_cutsets := by
  constructor
  · simp [wf_cutsets]
  · simp [wf_cutsets]
  · intro p q; simp only [wf_cutsets]
  · intro G hG c r ri p q; simp only [wf_cutsets]; exact fun h => ⟨hG _ h.1, hG _ h.2⟩
  · intro G hG p; simpa only [wf_cutsets] using hG p
  · intro G hG a p b; simp only [wf_cutsets]; exact fun h => ⟨h.1, h.2.1, hG _ h.2.2⟩
  · intro G hG x1 x2 p x3 x4 d a h
    rcases h with _ | ⟨y1,q,y2,y3⟩ <;>
      simp only [wf_cutsets, Option.map_some, Option.map_none]
    · exact fun h => ⟨h.1, hG _ h.2.1, trivial⟩
    · exact fun h => ⟨h.1, hG _ h.2.1, hG _ h.2.2⟩

theorem cong_every_inst (P : asm.inst → Prop) : Cong (every_inst P) := by
  constructor
  · simp [every_inst]
  · simp [every_inst]
  · intro p q; simp only [every_inst]
  · intro G hG c r ri p q; simp only [every_inst]; exact fun h => ⟨hG _ h.1, hG _ h.2⟩
  · intro G hG p; simpa only [every_inst] using hG p
  · intro G hG a p b; simpa only [every_inst] using hG p
  · intro G hG x1 x2 p x3 x4 d a h
    rcases h with _ | ⟨y1,q,y2,y3⟩ <;>
      simp only [every_inst, Option.map_some, Option.map_none]
    · exact fun h => ⟨hG _ h.1, trivial⟩
    · exact fun h => ⟨hG _ h.1, hG _ h.2⟩

theorem cong_flat_exp : Cong flat_exp_conventions := by
  constructor
  · simp [flat_exp_conventions]
  · simp [flat_exp_conventions]
  · intro p q; simp only [flat_exp_conventions]
  · intro G hG c r ri p q; simp only [flat_exp_conventions]; exact fun h => ⟨hG _ h.1, hG _ h.2⟩
  · intro G hG p; simpa only [flat_exp_conventions] using hG p
  · intro G hG a p b; simpa only [flat_exp_conventions] using hG p
  · intro G hG x1 x2 p x3 x4 d a h
    rcases h with _ | ⟨y1,q,y2,y3⟩ <;>
      simp only [flat_exp_conventions, Option.map_some, Option.map_none]
    · exact fun h => ⟨hG _ h.1, trivial⟩
    · exact fun h => ⟨hG _ h.1, hG _ h.2⟩

/-! Labels: the labels of the result are a sublist of the labels of the input. -/

theorem labels_simpSeq (p q : wordLang.prog) :
    (extract_labels (SimpSeq p q)).Sublist (extract_labels p ++ extract_labels q) := by
  unfold SimpSeq
  dsimp only
  split
  · exact List.sublist_append_left _ _
  · split
    · exact List.sublist_append_right _ _
    · exact List.sublist_append_left _ _
    · exact List.sublist_append_left _ _
    · exact List.sublist_append_left _ _
    · exact List.sublist_append_left _ _
    · split
      · simp only [extract_labels]; exact List.Sublist.refl _
      · next hd =>
        split
        · simp only [extract_labels]; exact List.nil_sublist _
        · rcases dest_Seq_Move_some hd with ⟨rfl, rfl⟩ | rfl <;> simp [extract_labels]
    · simp only [extract_labels]; exact List.Sublist.refl _

theorem labels_assoc_fuel (fuel : Nat) : ∀ p acc : wordLang.prog,
    (extract_labels (Seq_assoc_right_fuel fuel p acc)).Sublist
      (extract_labels p ++ extract_labels acc) := by
  induction fuel with
  | zero => intro p acc; simp only [Seq_assoc_right_fuel]; exact List.sublist_append_right _ _
  | succ fuel ih =>
    intro p acc
    have hG : ∀ p, (extract_labels (Seq_assoc_right_fuel fuel p .Skip)).Sublist
        (extract_labels p) := by
      intro p; simpa [extract_labels] using ih p .Skip
    have hS : ∀ {p' p : wordLang.prog}, (extract_labels p').Sublist (extract_labels p) →
        (extract_labels (SimpSeq p' acc)).Sublist (extract_labels p ++ extract_labels acc) :=
      fun h => (labels_simpSeq _ _).trans (h.append (List.Sublist.refl _))
    cases p with
    | Skip => simp only [Seq_assoc_right_fuel]; exact List.sublist_append_right _ _
    | Seq p q =>
        simp only [Seq_assoc_right_fuel, extract_labels, List.append_assoc]
        exact (ih _ _).trans ((List.Sublist.refl _).append (ih _ _))
    | If c r ri p q =>
        simp only [Seq_assoc_right_fuel]
        apply hS
        simp only [extract_labels]
        exact (hG p).append (hG q)
    | MustTerminate p =>
        simp only [Seq_assoc_right_fuel]
        apply hS
        simpa only [extract_labels] using hG p
    | Loop a p b =>
        simp only [Seq_assoc_right_fuel]
        apply hS
        simpa only [extract_labels] using hG p
    | Call r d a h =>
        rcases r with _ | ⟨x1,x2,p,x3,x4⟩
        · simp only [Seq_assoc_right_fuel]; exact List.sublist_append_left _ _
        · simp only [Seq_assoc_right_fuel]
          apply hS
          rcases h with _ | ⟨y1,q,y2,y3⟩ <;>
            simp only [extract_labels, Option.map_some, Option.map_none]
          · exact (List.Sublist.refl _).append (hG p)
          · exact ((List.Sublist.refl _).append (hG p)).append (hG q)
    | _ => simp only [Seq_assoc_right_fuel]; exact labels_simpSeq _ _

theorem labels_assoc (p q : wordLang.prog) :
    (extract_labels (Seq_assoc_right p q)).Sublist (extract_labels p ++ extract_labels q) :=
  labels_assoc_fuel _ p q

end Aux.M13PartC
