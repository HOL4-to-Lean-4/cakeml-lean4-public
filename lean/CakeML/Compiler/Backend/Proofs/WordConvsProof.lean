import CakeML.Compiler.Backend.WordToWord
import CakeML.Compiler.Backend.Semantics.WordConvs
import CakeML.Compiler.Backend.WordToStack
import CakeML.Aux.M13PartA.ConstFp
import CakeML.Aux.M13PartA.InstSelect
import CakeML.Aux.M13PartB.Moves
import CakeML.Aux.M13PartB.Ssa
import CakeML.Aux.M13PartB.SsaGood
import CakeML.Aux.M13PartB.Red
import CakeML.Aux.M13PartB.Copy
import CakeML.Aux.M13PartC.Unreach
import CakeML.Aux.M13PartC.Passes

open Classical
noncomputable section
namespace wordConvsProof
open HOL wordLang word_alloc word_remove word_unreach word_simp word_cse word_copy word_inst word_to_word wordConvs asm reg_alloc

/- HOL4: extract_labels (SmartSeq p1 p2) = extract_labels (Seq p1 p2) -/
theorem extract_labels_SmartSeq (p1 p2 : wordLang.prog) : extract_labels (SmartSeq p1 p2) = extract_labels (Seq p1 p2) := by
  cases p1 <;> simp [SmartSeq, extract_labels]

/- HOL4: !p1 p2. extract_labels (Seq_assoc p1 p2) = extract_labels p1 ++ extract_labels p2 -/
theorem extract_labels_Seq_assoc_lemma (p1 p2 : wordLang.prog) : extract_labels (Seq_assoc p1 p2) = extract_labels p1 ++ extract_labels p2 := by
  have hfuel : ∀ fuel p1 p2, extract_labels (Seq_assoc_fuel fuel p1 p2) = extract_labels p1 ++ extract_labels p2 := by
    intro fuel
    induction fuel with
    | zero =>
        intro p1 p2
        simp [Seq_assoc_fuel, extract_labels_SmartSeq, extract_labels]
    | succ fuel ih =>
        intro p1 p2
        cases p2 <;> simp [Seq_assoc_fuel, extract_labels_SmartSeq, extract_labels, ih,
          List.append_assoc]
        case Call ret dest args handler =>
          cases ret <;> cases handler <;>
            simp [Seq_assoc_fuel, extract_labels_SmartSeq, extract_labels, ih, List.append_assoc]
  change extract_labels (Seq_assoc_fuel (prog_size p2 + 1) p1 p2) = _
  exact hfuel _ p1 p2

/- HOL4: extract_labels (Seq_assoc Skip p) = extract_labels p -/
theorem extract_labels_Seq_assoc (p : wordLang.prog) : extract_labels (Seq_assoc .Skip p) = extract_labels p := by
  rw [extract_labels_Seq_assoc_lemma]
  simp [extract_labels]

/- HOL4: extract_labels (drop_consts cs ls) = [] -/
theorem extract_labels_drop_consts_1 (cs : HOL.num_map Int) (ls : List Nat) : extract_labels (drop_consts cs ls) = [] := by
  induction ls with
  | nil => simp [drop_consts, extract_labels]
  | cons n ns ih =>
      simp only [drop_consts]
      split
      · exact ih
      · simp [extract_labels_SmartSeq, ih, extract_labels]

/- HOL4: extract_labels (SmartSeq (drop_consts cs ls) p) = extract_labels p -/
theorem extract_labels_drop_consts (cs : HOL.num_map Int) (ls : List Nat) (p : wordLang.prog) : extract_labels (SmartSeq (drop_consts cs ls) p) = extract_labels p := by
  by_cases h : drop_consts cs ls = .Skip
  · simp [SmartSeq, extract_labels, h]
  · simp [SmartSeq, extract_labels, h, extract_labels_drop_consts_1]

/- HOL4: !bits p cs p1 cs1. const_fp_loop bits p cs = (p1,cs1) ==> labels_rel (extract_labels p) (extract_labels p1) -/
theorem extract_labels_const_fp_loop (bits : Nat) (p : wordLang.prog) (cs : HOL.num_map Int) (p1 : wordLang.prog) (cs1 : HOL.num_map Int) :
  const_fp_loop bits p cs = (p1, cs1) → labels_rel (extract_labels p) (extract_labels p1) := by
  intro h
  have hl := Aux.M13PartA.cfp_labels bits p cs
  rwa [h] at hl
/- HOL4: labels_rel (extract_labels p) (extract_labels (const_fp bits p)) -/
theorem extract_labels_const_fp (bits : Nat) (p : wordLang.prog) : labels_rel (extract_labels p) (extract_labels (const_fp bits p)) := by
  exact extract_labels_const_fp_loop bits p HOL.LN (const_fp bits p) (const_fp_loop bits p HOL.LN).2 rfl

/- HOL4: labels_rel (Y ++ X) Z ==> labels_rel (X ++ Y) Z -/
theorem labels_rel_append_imp {α : Type} (Y X Z : List α) : labels_rel (Y ++ X) Z → labels_rel (X ++ Y) Z := by
  intro h
  have hp : (Y ++ X).Perm (X ++ Y) := List.perm_append_comm
  rcases h with ⟨hd, hs⟩
  refine ⟨?_, ?_⟩
  · intro hx
    have hn : (X ++ Y).Nodup := (Aux.ALL_DISTINCT_iff (X ++ Y)).mp hx
    have ho : (Y ++ X).Nodup := hp.nodup_iff.mpr hn
    exact hd ((Aux.ALL_DISTINCT_iff (Y ++ X)).mpr ho)
  · intro x hx
    exact hp.subset (hs x hx)

/- HOL4: const_fp_loop bits (Seq p q) cs = (Seq r1.1 r2.1,r2.2), where r1 = const_fp_loop bits p cs and r2 = const_fp_loop bits r1.1 r1.2 -/
theorem const_fp_loop_Seq (bits : Nat) (p q : wordLang.prog) (cs : HOL.num_map Int) :
  let r1 := const_fp_loop bits p cs
  let r2 := const_fp_loop bits q r1.2
  const_fp_loop bits (.Seq p q) cs = (.Seq r1.1 r2.1, r2.2) := by rfl
/- HOL4: const_fp_loop bits (If cmp lhs rhs (Raise 1) (Raise 2):prog) cs = (p2, cs2) ==> (dest_Raise_num p2 = 1 /\ (! (br1:prog) br2 . const_fp_loop bits (If cmp lhs rhs br1 br2) cs = const_fp_loop bits br1 cs)) \/ (dest_Raise_num p2 = 2 /\ (! (br1:prog) br2 . const_fp_loop bits (If cmp lhs rhs br1 br2) cs = const_fp_loop bits br2 cs)) \/ (dest_Raise_num p2 = 0) -/
theorem const_fp_loop_dummy_cases (bits : Nat) (cmp : asm.cmp) (lhs : Nat) (rhs : asm.reg_imm) (cs cs2 : HOL.num_map Int) (p2 : wordLang.prog) :
  const_fp_loop bits (.If cmp lhs rhs (.Raise 1) (.Raise 2)) cs = (p2,cs2) →
  (dest_Raise_num p2 = 1 ∧ (∀ br1 br2, const_fp_loop bits (.If cmp lhs rhs br1 br2) cs = const_fp_loop bits br1 cs)) ∨
  (dest_Raise_num p2 = 2 ∧ (∀ br1 br2, const_fp_loop bits (.If cmp lhs rhs br1 br2) cs = const_fp_loop bits br2 cs)) ∨
  dest_Raise_num p2 = 0 := by
  intro h
  cases hL : sptree.lookup lhs cs with
  | none =>
      cases hR : get_var_imm_cs rhs cs with
      | none =>
          have hp := congrArg Prod.fst h
          have hp' : p2 = .If cmp (const_fp_if_args cmp lhs rhs cs).1
              (const_fp_if_args cmp lhs rhs cs).2 (.Raise 1) (.Raise 2) := by
            simpa [const_fp_loop, hL, hR] using hp.symm
          subst p2
          exact Or.inr (Or.inr (by simp [dest_Raise_num]))
      | some b =>
          have hp := congrArg Prod.fst h
          have hp' : p2 = .If cmp (const_fp_if_args cmp lhs rhs cs).1
              (const_fp_if_args cmp lhs rhs cs).2 (.Raise 1) (.Raise 2) := by
            simpa [const_fp_loop, hL, hR] using hp.symm
          subst p2
          exact Or.inr (Or.inr (by simp [dest_Raise_num]))
  | some a =>
      cases hR : get_var_imm_cs rhs cs with
      | none =>
          have hp := congrArg Prod.fst h
          have hp' : p2 = .If cmp (const_fp_if_args cmp lhs rhs cs).1
              (const_fp_if_args cmp lhs rhs cs).2 (.Raise 1) (.Raise 2) := by
            simpa [const_fp_loop, hL, hR] using hp.symm
          subst p2
          exact Or.inr (Or.inr (by simp [dest_Raise_num]))
      | some b =>
          by_cases hc : int_cmp bits cmp a b
          · have hp := congrArg Prod.fst h
            have hp' : p2 = (const_fp_loop bits (.Raise 1) cs).1 := by
              simpa [const_fp_loop, hL, hR, hc] using hp.symm
            subst p2
            apply Or.inl
            constructor
            · simp [dest_Raise_num, const_fp_loop]
            · intro br1 br2
              simp [const_fp_loop, hL, hR, hc]
          · have hp := congrArg Prod.fst h
            have hp' : p2 = (const_fp_loop bits (.Raise 2) cs).1 := by
              simpa [const_fp_loop, hL, hR, hc] using hp.symm
            subst p2
            apply Or.inr
            apply Or.inl
            constructor
            · simp [dest_Raise_num, const_fp_loop]
            · intro br1 br2
              simp [const_fp_loop, hL, hR, hc]
/- HOL4: dest_If x2 = SOME (g1,g2,g3,g4,g5) <=> x2 = If g1 g2 g3 g4 g5 -/
theorem dest_If_thm (x2 : wordLang.prog) : ∀ g1 g2 g3 g4 g5, dest_If x2 = some (g1,g2,g3,g4,g5) ↔ x2 = .If g1 g2 g3 g4 g5 := by
  cases x2 <;> intro g1 g2 g3 g4 g5 <;> simp [dest_If]

/- HOL4: !bits  N p1 interm dummy p2 s. try_if_hoist2 bits N p1 interm dummy p2 = SOME p3 ==> dest_If p2 = SOME (cmp, lhs, rhs, br1, br2) ==> dummy = If cmp lhs rhs (Raise 1) (Raise 2) ==> extract_labels interm = [] ==> labels_rel (extract_labels p1 ++ extract_labels p2) (extract_labels p3) -/
theorem labels_rel_hoist2 (bits N : Nat) (p1 interm dummy p2 p3 : wordLang.prog) (cmp : asm.cmp) (lhs : Nat) (rhs : asm.reg_imm) (br1 br2 : wordLang.prog) :
  try_if_hoist2 bits N p1 interm dummy p2 = some p3 → dest_If p2 = some (cmp,lhs,rhs,br1,br2) → dummy = .If cmp lhs rhs (.Raise 1) (.Raise 2) → extract_labels interm = [] → labels_rel (extract_labels p1 ++ extract_labels p2) (extract_labels p3) := by
  intro h hd hm hi
  rw [Aux.M13PartA.dest_if_eq hd] at h ⊢
  rw [hm] at h
  exact Aux.M13PartA.hoist_labels bits (Aux.M13PartA.cfp_labels bits) _ _ _ _ _ _ _ _ _ h hi

/- HOL4: !bits p. labels_rel (extract_labels p) (extract_labels (simp_duplicate_if bits p)) -/
theorem labels_rel_simp_duplicate_if (bits : Nat) (p : wordLang.prog) : labels_rel (extract_labels p) (extract_labels (simp_duplicate_if bits p)) :=
  Aux.M13PartA.dup_labels bits (Aux.M13PartA.cfp_labels bits) extract_labels_Seq_assoc p

/- HOL4: !p. labels_rel (extract_labels p) (extract_labels (push_out_if p)) -/
theorem labels_rel_push_out_if (p : wordLang.prog) : labels_rel (extract_labels p) (extract_labels (push_out_if p)) :=
  Aux.M13PartA.push_labels p
/- HOL4: !p. labels_rel (extract_labels p) (extract_labels (word_simp$compile_exp bits p)) -/
theorem extract_labels_compile_exp (bits : Nat) (p : wordLang.prog) : labels_rel (extract_labels p) (extract_labels (compile_exp bits p)) := by
  have trans : ∀ {α : Type} (a b c : List α), labels_rel a b → labels_rel b c → labels_rel a c := by
    intro α a b c h1 h2
    rcases h1 with ⟨h1d,h1s⟩
    rcases h2 with ⟨h2d,h2s⟩
    exact ⟨fun h => h2d (h1d h), fun x hx => h1s x (h2s x hx)⟩
  unfold compile_exp
  have h1 : labels_rel (extract_labels p) (extract_labels (const_fp bits (Seq_assoc .Skip p))) := by
    simpa only [extract_labels_Seq_assoc] using (extract_labels_const_fp bits (Seq_assoc .Skip p))
  have h2 := labels_rel_simp_duplicate_if bits (const_fp bits (Seq_assoc .Skip p))
  have h3 := labels_rel_push_out_if (simp_duplicate_if bits (const_fp bits (Seq_assoc .Skip p)))
  exact trans _ _ _ h1 (trans _ _ _ h2 h3)

/- HOL4: ∀prog. every_inst P prog ⇒ every_inst P (FST (dest_Seq prog)) ∧ every_inst P (SND (dest_Seq prog)) -/
theorem dest_Seq_no_inst (P : asm.inst → Prop) (prog : wordLang.prog) : every_inst P prog → every_inst P (dest_Seq prog).1 ∧ every_inst P (dest_Seq prog).2 := by
  cases prog <;> simp [dest_Seq, every_inst]

/- HOL4: ∀p1 p2. every_inst P p1 ∧ every_inst P p2 ⇒ every_inst P (Seq_assoc p1 p2) -/
theorem Seq_assoc_no_inst (P : asm.inst → Prop) (p1 p2 : wordLang.prog) : every_inst P p1 ∧ every_inst P p2 → every_inst P (Seq_assoc p1 p2) := by
  have hfuel : ∀ fuel p1 p2, every_inst P p1 ∧ every_inst P p2 → every_inst P (Seq_assoc_fuel fuel p1 p2) := by
    intro fuel
    induction fuel with
    | zero =>
        intro p1 p2 h
        rcases h with ⟨hp, hq⟩
        by_cases hs : p1 = .Skip
        · subst p1
          simpa [Seq_assoc_fuel, SmartSeq, every_inst] using hq
        · simp [Seq_assoc_fuel, SmartSeq, every_inst, hs, hp, hq]
    | succ fuel ih =>
        intro p1 p2 h
        rcases h with ⟨hp, hq⟩
        by_cases hs : p1 = .Skip
        · subst p1
          cases p2 <;> simp_all [Seq_assoc_fuel, SmartSeq, every_inst, ih]
          case pos.Call ret dest args handler =>
            cases ret <;> cases handler <;> simp_all [Seq_assoc_fuel, SmartSeq, every_inst, ih]
        · cases p2 <;> simp_all [Seq_assoc_fuel, SmartSeq, every_inst, ih, hs]
          case neg.Call ret dest args handler =>
            cases ret <;> cases handler <;> simp_all [Seq_assoc_fuel, SmartSeq, every_inst, ih, hs]
  intro h
  change every_inst P (Seq_assoc_fuel (prog_size p2 + 1) p1 p2)
  exact hfuel _ p1 p2 h

/- HOL4: every_inst P (SmartSeq p q) = (every_inst P p ∧ every_inst P q) -/
theorem every_inst_SmartSeq (P : asm.inst → Prop) (p q : wordLang.prog) : every_inst P (SmartSeq p q) ↔ every_inst P p ∧ every_inst P q := by
  cases p <;> simp [SmartSeq, every_inst]

/- HOL4: every_inst P (SmartSeq (drop_consts cs ls) p) = every_inst P p -/
theorem every_inst_drop_consts (P : asm.inst → Prop) (cs : HOL.num_map Int) (ls : List Nat) (p : wordLang.prog) : every_inst P (SmartSeq (drop_consts cs ls) p) ↔ every_inst P p := by
  rw [every_inst_SmartSeq]
  have h : every_inst P (drop_consts cs ls) := by
    induction ls with
    | nil => simp [drop_consts, every_inst]
    | cons n ns ih =>
        cases hl : sptree.lookup n cs with
        | none => simpa [drop_consts, hl] using ih
        | some w =>
            by_cases ht : drop_consts cs ns = .Skip
            · simp [drop_consts, hl, SmartSeq, every_inst, ht]
            · simp [drop_consts, hl, SmartSeq, every_inst, ht, ih]
  constructor
  · intro hp
    exact hp.2
  · intro hp
    exact ⟨h, hp⟩

/- HOL4: ∀bits prog. every_inst P prog ⇒ every_inst P (const_fp bits prog) -/
theorem every_inst_const_fp (P : asm.inst → Prop) (bits : Nat) (prog : wordLang.prog) : every_inst P prog → every_inst P (const_fp bits prog) := by
  intro hp
  unfold const_fp
  fun_induction const_fp_loop bits prog HOL.LN <;>
    simp_all [const_fp_loop, every_inst, every_inst_drop_consts]
/- HOL4: !bits  N p1 interm dummy p2 s. try_if_hoist2 bits N p1 interm dummy p2 = SOME p3 ==> every_inst P p1 ==> every_inst P interm ==> every_inst P p2 ==> every_inst P p3 -/
theorem try_if_hoist2_no_inst (P : asm.inst → Prop) (bits N : Nat) (p1 interm dummy p2 p3 : wordLang.prog) : try_if_hoist2 bits N p1 interm dummy p2 = some p3 → every_inst P p1 → every_inst P interm → every_inst P p2 → every_inst P p3 :=
  Aux.M13PartA.hoist_gen (every_inst P) bits (fun _ _ => by simp [every_inst])
    (fun _ _ _ _ _ => by simp [every_inst]) (every_inst_const_fp P bits) N p1 interm dummy p2 p3

/- HOL4: !bits p. every_inst P p ==> every_inst P (simp_duplicate_if bits p) -/
theorem simp_duplicate_if_no_inst (P : asm.inst → Prop) (bits : Nat) (p : wordLang.prog) : every_inst P p → every_inst P (simp_duplicate_if bits p) := by
  refine Aux.M13PartA.dup_gen (every_inst P) bits (by simp [every_inst])
    (fun _ _ => by simp [every_inst]) (fun _ _ _ _ _ => by simp [every_inst])
    (every_inst_const_fp P bits)
    (fun p h => Seq_assoc_no_inst P .Skip p ⟨by simp [every_inst], h⟩) ?_ ?_ ?_ p
  · intro f p hf h; simp only [every_inst] at *; exact hf _ h
  · intro f n p e hf h; simp only [every_inst] at *; exact hf _ h
  · intro f r d a h hf hq
    rcases r with _ | ⟨v, ⟨s, s'⟩, p, l1, l2⟩ <;> rcases h with _ | ⟨v', q, l1', l2'⟩ <;>
      simp_all [every_inst]

/- HOL4: !p. every_inst P p ==> every_inst P (push_out_if p) -/
theorem simp_push_out_if_no_inst (P : asm.inst → Prop) (p : wordLang.prog) : every_inst P p → every_inst P (push_out_if p) := by
  induction p using push_out_if_aux.induct <;>
    simp_all [push_out_if, push_out_if_aux, every_inst]

/- HOL4: ∀prog. every_inst P prog ⇒ every_inst P (compile_exp bits prog) -/
theorem compile_exp_no_inst (P : asm.inst → Prop) (bits : Nat) (prog : wordLang.prog) : every_inst P prog → every_inst P (compile_exp bits prog) := by
  intro hp
  unfold compile_exp
  apply simp_push_out_if_no_inst P
  apply simp_duplicate_if_no_inst P
  apply every_inst_const_fp P
  apply Seq_assoc_no_inst P
  exact ⟨by simp [every_inst], hp⟩

/- HOL4: not_created_subprogs P (SmartSeq p1 p2) = (not_created_subprogs P p1 /\ not_created_subprogs P p2) -/
theorem not_created_subprogs_SmartSeq (P : wordLang.prog → Prop) (p1 p2 : wordLang.prog) : not_created_subprogs P (SmartSeq p1 p2) ↔ not_created_subprogs P p1 ∧ not_created_subprogs P p2 := by
  cases p1 <;> simp [SmartSeq, not_created_subprogs]

/- HOL4: !p1 p2. not_created_subprogs P (Seq_assoc p1 p2) = (not_created_subprogs P p1 /\ not_created_subprogs P p2) -/
theorem not_created_subprogs_Seq_assoc (P : wordLang.prog → Prop) (p1 p2 : wordLang.prog) : not_created_subprogs P (Seq_assoc p1 p2) ↔ not_created_subprogs P p1 ∧ not_created_subprogs P p2 := by
  have hfuel : ∀ fuel p1 p2, not_created_subprogs P (Seq_assoc_fuel fuel p1 p2) ↔ not_created_subprogs P p1 ∧ not_created_subprogs P p2 := by
    intro fuel
    induction fuel with
    | zero =>
        intro p1 p2
        simpa [Seq_assoc_fuel] using not_created_subprogs_SmartSeq P p1 p2
    | succ fuel ih =>
        intro p1 p2
        cases p2 <;> simp [Seq_assoc_fuel, not_created_subprogs_SmartSeq,
          not_created_subprogs, ih, and_assoc]
        case Call ret dest args handler =>
          cases ret <;> cases handler <;>
            simp [Seq_assoc_fuel, not_created_subprogs_SmartSeq, not_created_subprogs, ih, and_assoc]
  change not_created_subprogs P (Seq_assoc_fuel (prog_size p2 + 1) p1 p2) ↔ _
  exact hfuel _ p1 p2

/- HOL4: not_created_subprogs P (SmartSeq (drop_consts cs ls) p) = not_created_subprogs P p -/
theorem not_created_subprogs_drop_consts (P : wordLang.prog → Prop) (cs : HOL.num_map Int) (ls : List Nat) (p : wordLang.prog) : not_created_subprogs P (SmartSeq (drop_consts cs ls) p) ↔ not_created_subprogs P p := by
  rw [not_created_subprogs_SmartSeq]
  have h : not_created_subprogs P (drop_consts cs ls) := by
    induction ls with
    | nil => simp [drop_consts, not_created_subprogs]
    | cons n ns ih =>
        cases hl : sptree.lookup n cs with
        | none => simpa [drop_consts, hl] using ih
        | some w =>
            by_cases ht : drop_consts cs ns = .Skip
            · simp [drop_consts, hl, SmartSeq, not_created_subprogs, ht]
            · simp [drop_consts, hl, SmartSeq, not_created_subprogs, ht, ih]
  constructor
  · intro hp
    exact hp.2
  · intro hp
    exact ⟨h, hp⟩

/- HOL4: !bits p cs p1 cs1. const_fp_loop bits p cs = (p1,cs1) ==> not_created_subprogs P p ==> not_created_subprogs P p1 -/
theorem not_created_subprogs_const_fp_loop (P : wordLang.prog → Prop) (bits : Nat) (p : wordLang.prog) (cs : HOL.num_map Int) (p1 : wordLang.prog) (cs1 : HOL.num_map Int) : const_fp_loop bits p cs = (p1,cs1) → not_created_subprogs P p → not_created_subprogs P p1 := by
  intro h hp
  have hl := Aux.M13PartA.cfp_not_created P bits p cs hp
  rwa [h] at hl
/- HOL4: not_created_subprogs P p ==> not_created_subprogs P (const_fp bits p) -/
theorem not_created_subprogs_const_fp (P : wordLang.prog → Prop) (bits : Nat) (p : wordLang.prog) : not_created_subprogs P p → not_created_subprogs P (const_fp bits p) := by
  intro hp
  unfold const_fp
  apply not_created_subprogs_const_fp_loop P bits p HOL.LN _ _ rfl hp

/- HOL4: !bits  N p1 interm dummy p2. try_if_hoist2 bits N p1 interm dummy p2 = SOME p3 ==> not_created_subprogs P p1 ==> not_created_subprogs P interm ==> not_created_subprogs P p2 ==> not_created_subprogs P p3 -/
theorem not_created_subprogs_hoist2 (P : wordLang.prog → Prop) (bits N : Nat) (p1 interm dummy p2 p3 : wordLang.prog) : try_if_hoist2 bits N p1 interm dummy p2 = some p3 → not_created_subprogs P p1 → not_created_subprogs P interm → not_created_subprogs P p2 → not_created_subprogs P p3 :=
  Aux.M13PartA.hoist_gen (not_created_subprogs P) bits (fun _ _ => by simp [not_created_subprogs])
    (fun _ _ _ _ _ => by simp [not_created_subprogs]) (not_created_subprogs_const_fp P bits) N p1 interm dummy p2 p3

/- HOL4: !bits p. not_created_subprogs P p ==> not_created_subprogs P (simp_duplicate_if bits p) -/
theorem not_created_subprogs_simp_duplicate_if (P : wordLang.prog → Prop) (bits : Nat) (p : wordLang.prog) : not_created_subprogs P p → not_created_subprogs P (simp_duplicate_if bits p) := by
  refine Aux.M13PartA.dup_gen (not_created_subprogs P) bits (by simp [not_created_subprogs])
    (fun _ _ => by simp [not_created_subprogs]) (fun _ _ _ _ _ => by simp [not_created_subprogs])
    (not_created_subprogs_const_fp P bits)
    (fun p h => (not_created_subprogs_Seq_assoc P .Skip p).2 ⟨by simp [not_created_subprogs], h⟩) ?_ ?_ ?_ p
  · intro f p hf h; simp only [not_created_subprogs] at *; exact ⟨h.1, hf _ h.2⟩
  · intro f n p e hf h; simp only [not_created_subprogs] at *; exact hf _ h
  · intro f r d a h hf hq
    rcases r with _ | ⟨v, ⟨s, s'⟩, p, l1, l2⟩ <;> rcases h with _ | ⟨v', q, l1', l2'⟩ <;>
      simp_all [not_created_subprogs]

/- HOL4: !p. not_created_subprogs P (push_out_if p) = not_created_subprogs P p -/
theorem not_created_subprogs_push_out_if (P : wordLang.prog → Prop) (p : wordLang.prog) : not_created_subprogs P (push_out_if p) ↔ not_created_subprogs P p := by
  induction p using push_out_if_aux.induct <;>
    simp_all [push_out_if, push_out_if_aux, not_created_subprogs, and_comm]

/- HOL4: not_created_subprogs P p ==> not_created_subprogs P (compile_exp bits p) -/
theorem compile_exp_not_created_subprogs (P : wordLang.prog → Prop) (bits : Nat) (p : wordLang.prog) : not_created_subprogs P p → not_created_subprogs P (compile_exp bits p) := by
  intro hp
  unfold compile_exp
  apply (not_created_subprogs_push_out_if P _).2
  apply not_created_subprogs_simp_duplicate_if P
  apply not_created_subprogs_const_fp P
  apply (not_created_subprogs_Seq_assoc P _ _).2
  exact ⟨by simp [not_created_subprogs], hp⟩

/- HOL4: word_get_code_labels (SmartSeq p q) = word_get_code_labels p ∪ word_get_code_labels q -/
theorem word_get_code_labels_SmartSeq (p q : wordLang.prog) : word_get_code_labels (SmartSeq p q) = HOL.UNION (word_get_code_labels p) (word_get_code_labels q) := by
  cases p <;> simp [SmartSeq, word_get_code_labels, get_code_labels]
  case Skip =>
    funext x
    simp [HOL.UNION, HOL.EMPTY]

/- HOL4: ∀args. word_get_code_labels (drop_consts l args) = {} -/
theorem word_get_code_labels_drop_consts (l : HOL.num_map Int) (args : List Nat) : word_get_code_labels (drop_consts l args) = HOL.EMPTY := by
  induction args with
  | nil => simp [drop_consts, word_get_code_labels, get_code_labels]
  | cons a as ih =>
      cases hl : sptree.lookup a l with
      | none => simpa [drop_consts, hl] using ih
      | some w =>
          simp [drop_consts, hl, word_get_code_labels_SmartSeq, ih,
            word_get_code_labels, get_code_labels]
          change HOL.UNION HOL.EMPTY HOL.EMPTY = HOL.EMPTY
          funext x
          simp [HOL.UNION, HOL.EMPTY]

/- HOL4: ∀bits p l. word_get_code_labels (FST (const_fp_loop bits p l)) ⊆ word_get_code_labels p -/
theorem word_get_code_labels_const_fp_loop (bits : Nat) (p : wordLang.prog) (l : HOL.num_map Int) : HOL.SUBSET (word_get_code_labels (const_fp_loop bits p l).1) (word_get_code_labels p) := by
  fun_induction const_fp_loop bits p l <;>
    simp_all [const_fp_loop, word_get_code_labels, get_code_labels,
      word_get_code_labels_SmartSeq, word_get_code_labels_drop_consts,
      HOL.SUBSET, HOL.UNION, HOL.EMPTY] <;> grind
/- HOL4: word_good_handlers n (SmartSeq p q) ⇔ word_good_handlers n p ∧ word_good_handlers n q -/
theorem word_good_handlers_SmartSeq (n : Nat) (p q : wordLang.prog) : word_good_handlers n (SmartSeq p q) ↔ word_good_handlers n p ∧ word_good_handlers n q := by
  cases p <;> simp [SmartSeq, word_good_handlers, good_handlers]

/- HOL4: ∀args. word_good_handlers n (drop_consts l args) -/
theorem word_good_handlers_drop_consts (n : Nat) (l : HOL.num_map Int) (args : List Nat) : word_good_handlers n (drop_consts l args) := by
  induction args with
  | nil => simp [drop_consts, word_good_handlers, good_handlers]
  | cons a as ih =>
      cases hl : sptree.lookup a l with
      | none => simpa [drop_consts, hl] using ih
      | some w =>
          by_cases ht : drop_consts l as = .Skip
          · simp [drop_consts, hl, SmartSeq, word_good_handlers, good_handlers, ht]
          · simp [drop_consts, hl, SmartSeq, word_good_handlers, good_handlers, ht, ih]

/- HOL4: ∀bits p l. word_good_handlers n p ⇒ word_good_handlers n (FST (const_fp_loop bits p l)) -/
theorem word_good_handlers_const_fp_loop (n bits : Nat) (p : wordLang.prog) (l : HOL.num_map Int) : word_good_handlers n p → word_good_handlers n (const_fp_loop bits p l).1 := by
  intro hp
  fun_induction const_fp_loop bits p l <;>
    simp_all [word_good_handlers_SmartSeq, word_good_handlers_drop_consts, good_handlers]
/- HOL4: ∀p1 p2. word_get_code_labels (Seq_assoc p1 p2) = word_get_code_labels p1 ∪ word_get_code_labels p2 -/
theorem word_get_code_labels_Seq_assoc (p1 p2 : wordLang.prog) : word_get_code_labels (Seq_assoc p1 p2) = HOL.UNION (word_get_code_labels p1) (word_get_code_labels p2) := by
  funext lab
  apply propext
  have hfuel : ∀ fuel p1 p2, word_get_code_labels (Seq_assoc_fuel fuel p1 p2) lab ↔
      word_get_code_labels p1 lab ∨ word_get_code_labels p2 lab := by
    intro fuel
    induction fuel with
    | zero =>
        intro p1 p2
        by_cases hs : p1 = .Skip
        · subst p1
          simp [Seq_assoc_fuel, SmartSeq, word_get_code_labels, get_code_labels, HOL.UNION, HOL.EMPTY, HOL.INSERT]
        · simp [Seq_assoc_fuel, SmartSeq, word_get_code_labels, get_code_labels, hs, HOL.UNION, HOL.EMPTY, HOL.INSERT]
    | succ fuel ih =>
        intro p1 p2
        by_cases hs : p1 = .Skip
        · subst p1
          cases p2 <;> simp_all [Seq_assoc_fuel, SmartSeq, word_get_code_labels, get_code_labels, ih, or_assoc, HOL.UNION, HOL.EMPTY, HOL.INSERT]
          case pos.Call ret dest args handler =>
            cases ret <;> cases handler <;>
              simp_all [Seq_assoc_fuel, SmartSeq, word_get_code_labels, get_code_labels, ih, or_assoc, HOL.UNION, HOL.EMPTY, HOL.INSERT]
        · cases p2 <;> simp_all [Seq_assoc_fuel, SmartSeq, word_get_code_labels, get_code_labels, ih, hs, or_assoc, HOL.UNION, HOL.EMPTY, HOL.INSERT]
          case neg.Call ret dest args handler =>
            cases ret <;> cases handler <;>
              simp_all [Seq_assoc_fuel, SmartSeq, word_get_code_labels, get_code_labels, ih, hs, or_assoc, HOL.UNION, HOL.EMPTY, HOL.INSERT]
  change word_get_code_labels (Seq_assoc_fuel (prog_size p2 + 1) p1 p2) lab ↔ _
  simpa [HOL.UNION] using hfuel _ p1 p2

/- HOL4: ∀p1 p2. word_good_handlers n (Seq_assoc p1 p2) ⇔ word_good_handlers n p1 ∧ word_good_handlers n p2 -/
theorem word_good_handlers_Seq_assoc (n : Nat) (p1 p2 : wordLang.prog) : word_good_handlers n (Seq_assoc p1 p2) ↔ word_good_handlers n p1 ∧ word_good_handlers n p2 := by
  have hfuel : ∀ fuel p1 p2, word_good_handlers n (Seq_assoc_fuel fuel p1 p2) ↔ word_good_handlers n p1 ∧ word_good_handlers n p2 := by
    intro fuel
    induction fuel with
    | zero =>
        intro p1 p2
        by_cases hs : p1 = .Skip
        · subst p1
          simp [Seq_assoc_fuel, SmartSeq, word_good_handlers, good_handlers]
        · simp [Seq_assoc_fuel, SmartSeq, word_good_handlers, good_handlers, hs]
    | succ fuel ih =>
        intro p1 p2
        by_cases hs : p1 = .Skip
        · subst p1
          cases p2 <;> simp_all [Seq_assoc_fuel, SmartSeq, word_good_handlers, good_handlers, ih, and_assoc]
          case pos.Call ret dest args handler =>
            cases ret <;> cases handler <;>
              simp_all [Seq_assoc_fuel, SmartSeq, word_good_handlers, good_handlers, ih, and_assoc]
        · cases p2 <;> simp_all [Seq_assoc_fuel, SmartSeq, word_good_handlers, good_handlers, ih, hs, and_assoc]
          case neg.Call ret dest args handler =>
            cases ret <;> cases handler <;>
              simp_all [Seq_assoc_fuel, SmartSeq, word_good_handlers, good_handlers, ih, hs, and_assoc]
  change word_good_handlers n (Seq_assoc_fuel (prog_size p2 + 1) p1 p2) ↔ _
  exact hfuel _ p1 p2

/- HOL4: !bits  N p1 interm dummy p2 s. try_if_hoist2 bits N p1 interm dummy p2 = SOME p3 ==> word_good_handlers n p1 /\ word_good_handlers n p2 /\ word_good_handlers n interm ==> word_good_handlers n p3 -/
theorem word_good_handlers_try_if_hoist2 (n bits N : Nat) (p1 interm dummy p2 p3 : wordLang.prog) : try_if_hoist2 bits N p1 interm dummy p2 = some p3 → (word_good_handlers n p1 ∧ word_good_handlers n p2 ∧ word_good_handlers n interm) → word_good_handlers n p3 := by
  intro h ⟨h1, h2, hi⟩
  exact Aux.M13PartA.hoist_gen (good_handlers n) bits (fun _ _ => by simp [good_handlers])
    (fun _ _ _ _ _ => by simp [good_handlers])
    (fun p hp => word_good_handlers_const_fp_loop n bits p HOL.LN hp) N p1 interm dummy p2 p3 h h1 hi h2

/- HOL4: !bits p. word_good_handlers n p ==> word_good_handlers n (simp_duplicate_if bits p) -/
theorem word_good_handlers_simp_duplicate_if (n bits : Nat) (p : wordLang.prog) : word_good_handlers n p → word_good_handlers n (simp_duplicate_if bits p) := by
  refine Aux.M13PartA.dup_gen (good_handlers n) bits (by simp [good_handlers])
    (fun _ _ => by simp [good_handlers]) (fun _ _ _ _ _ => by simp [good_handlers])
    (fun p hp => word_good_handlers_const_fp_loop n bits p HOL.LN hp)
    (fun p h => (word_good_handlers_Seq_assoc n .Skip p).2 ⟨by simp [good_handlers], h⟩) ?_ ?_ ?_ p
  · intro f p hf h; simp only [good_handlers] at *; exact hf _ h
  · intro f n p e hf h; simp only [good_handlers] at *; exact hf _ h
  · intro f r d a h hf hq
    rcases r with _ | ⟨v, ⟨s, s'⟩, p, l1, l2⟩ <;> rcases h with _ | ⟨v', q, l1', l2'⟩ <;>
      simp_all [good_handlers]

/- HOL4: !p. word_good_handlers n p ==> word_good_handlers n (push_out_if p) -/
theorem word_good_handlers_simp_push_out_if (n : Nat) (p : wordLang.prog) : word_good_handlers n p → word_good_handlers n (push_out_if p) := by
  induction p using push_out_if_aux.induct <;>
    simp_all [push_out_if, push_out_if_aux, word_good_handlers, good_handlers]

/- HOL4: ∀ps. word_good_handlers n ps ⇒ word_good_handlers n (word_simp$compile_exp bits ps) -/
theorem word_good_handlers_word_simp (n bits : Nat) (ps : wordLang.prog) : word_good_handlers n ps → word_good_handlers n (word_simp.compile_exp bits ps) := by
  intro hp
  unfold word_simp.compile_exp
  apply word_good_handlers_simp_push_out_if
  apply word_good_handlers_simp_duplicate_if
  unfold const_fp
  apply word_good_handlers_const_fp_loop n bits
  exact (word_good_handlers_Seq_assoc n .Skip ps).2 ⟨by simp [word_good_handlers, good_handlers], hp⟩

/- HOL4: !bits  N p1 interm dummy p2 s. try_if_hoist2 bits N p1 interm dummy p2 = SOME p3 ==> word_get_code_labels p3 SUBSET (word_get_code_labels p1 UNION word_get_code_labels interm UNION word_get_code_labels p2) -/
theorem word_get_code_labels_try_if_hoist2 (bits N : Nat) (p1 interm dummy p2 p3 : wordLang.prog) : try_if_hoist2 bits N p1 interm dummy p2 = some p3 → HOL.SUBSET (word_get_code_labels p3) (HOL.UNION (word_get_code_labels p1) (HOL.UNION (word_get_code_labels interm) (word_get_code_labels p2))) := by
  intro h
  refine Aux.M13PartA.hoist_gen (fun p => ∀ x, get_code_labels p x →
      get_code_labels p1 x ∨ get_code_labels interm x ∨ get_code_labels p2 x) bits
    (fun _ _ => by simp only [get_code_labels, HOL.UNION]; grind)
    (fun _ _ _ _ _ => by simp only [get_code_labels, HOL.UNION]; grind)
    (fun p hp x hx => hp x (word_get_code_labels_const_fp_loop bits p HOL.LN x hx))
    N p1 interm dummy p2 p3 h (fun x hx => Or.inl hx) (fun x hx => Or.inr (Or.inl hx))
    (fun x hx => Or.inr (Or.inr hx))

/- HOL4: !bits p. word_get_code_labels (simp_duplicate_if bits p) SUBSET word_get_code_labels p -/
theorem word_get_code_labels_simp_duplicate_if (bits : Nat) (p : wordLang.prog) : HOL.SUBSET (word_get_code_labels (simp_duplicate_if bits p)) (word_get_code_labels p) := by
  refine Aux.M13PartA.dup_gen (fun q => ∀ x, get_code_labels q x → get_code_labels p x) bits
    (by simp [get_code_labels, HOL.EMPTY])
    (fun _ _ => by simp only [get_code_labels, HOL.UNION]; grind)
    (fun _ _ _ _ _ => by simp only [get_code_labels, HOL.UNION]; grind)
    (fun p hp x hx => hp x (word_get_code_labels_const_fp_loop bits p HOL.LN x hx))
    ?_ ?_ ?_ ?_ p (fun _ h => h)
  · intro q hq x hx
    have hx : word_get_code_labels (Seq_assoc .Skip q) x := hx
    rw [word_get_code_labels_Seq_assoc] at hx
    exact hq x (by simpa [get_code_labels, HOL.UNION, HOL.EMPTY] using hx)
  · intro f p hf h; simp only [get_code_labels] at *; exact hf _ h
  · intro f n p e hf h; simp only [get_code_labels] at *; exact hf _ h
  · intro f r d a h hf hq
    rcases r with _ | ⟨v, ⟨s, s'⟩, p, l1, l2⟩ <;> rcases h with _ | ⟨v', q, l1', l2'⟩ <;>
      simp only [get_code_labels, HOL.UNION, HOL.EMPTY, Option.map] at * <;> grind

/- HOL4: !p. word_get_code_labels (push_out_if p) SUBSET word_get_code_labels p -/
theorem word_get_code_labels_push_out_if (p : wordLang.prog) : HOL.SUBSET (word_get_code_labels (push_out_if p)) (word_get_code_labels p) := by
  induction p using push_out_if_aux.induct <;>
    simp_all [push_out_if, push_out_if_aux, word_get_code_labels, get_code_labels,
      HOL.SUBSET, HOL.UNION, HOL.EMPTY, HOL.INSERT] <;> grind

/- HOL4: ∀ps. word_get_code_labels (word_simp$compile_exp bits ps) ⊆ word_get_code_labels ps -/
theorem word_get_code_labels_word_simp (bits : Nat) (ps : wordLang.prog) : HOL.SUBSET (word_get_code_labels (word_simp.compile_exp bits ps)) (word_get_code_labels ps) := by
  have trans : ∀ {α : Type} (a b c : HOL.set α), HOL.SUBSET a b → HOL.SUBSET b c → HOL.SUBSET a c := by
    intro α a b c h1 h2 x hx
    exact h2 x (h1 x hx)
  unfold word_simp.compile_exp
  have h1 := word_get_code_labels_push_out_if (simp_duplicate_if bits (const_fp bits (Seq_assoc .Skip ps)))
  have h2 := word_get_code_labels_simp_duplicate_if bits (const_fp bits (Seq_assoc .Skip ps))
  have h3 := word_get_code_labels_const_fp_loop bits (Seq_assoc .Skip ps) HOL.LN
  have h4 : HOL.SUBSET (word_get_code_labels (Seq_assoc .Skip ps)) (word_get_code_labels ps) := by
    rw [word_get_code_labels_Seq_assoc]
    intro x hx
    simpa [word_get_code_labels, get_code_labels, HOL.UNION, HOL.EMPTY] using hx
  exact trans _ _ _ h1 (trans _ _ _ h2 (trans _ _ _ h3 h4))

/- HOL4: ∀bits c temp temp' exp. extract_labels (inst_select_exp bits c temp temp' exp) = [] -/
theorem inst_select_exp_no_lab (bits : Nat) (c : asm.asm_config) (temp temp' : Nat) (exp : wordLang.exp) : extract_labels (inst_select_exp bits c temp temp' exp) = [] := by
  apply Aux.M13PartA.sel_exp_gen (fun p => extract_labels p = []) <;> intros <;> simp_all [extract_labels]

/- HOL4: ∀bits c temp prog. extract_labels prog = extract_labels (inst_select bits c temp prog) -/
theorem inst_select_lab_pres (bits : Nat) (c : asm.asm_config) (temp : Nat) (prog : wordLang.prog) : extract_labels prog = extract_labels (inst_select bits c temp prog) := by
  apply Aux.M13PartA.sel_gen (fun p q => extract_labels p = extract_labels q)
  case hcall =>
    intro r d a h f hr hh
    rcases r with _ | ⟨v, ⟨s, s'⟩, p, l1, l2⟩ <;> rcases h with _ | ⟨v', q, l1', l2'⟩ <;>
      simp_all [extract_labels]
  all_goals intros
  all_goals simp_all [extract_labels, inst_select_exp_no_lab]

/- HOL4: ∀bits c tar temp exp. flat_exp_conventions (inst_select_exp bits c tar temp exp) -/
theorem inst_select_exp_flat_exp_conventions (bits : Nat) (c : asm.asm_config) (tar temp : Nat) (exp : wordLang.exp) : flat_exp_conventions (inst_select_exp bits c tar temp exp) := by
  apply Aux.M13PartA.sel_exp_gen flat_exp_conventions <;> intros <;> simp_all [flat_exp_conventions]

/- HOL4: ∀bits c temp prog. flat_exp_conventions (inst_select bits c temp prog) -/
theorem inst_select_flat_exp_conventions (bits : Nat) (c : asm.asm_config) (temp : Nat) (prog : wordLang.prog) : flat_exp_conventions (inst_select bits c temp prog) := by
  apply Aux.M13PartA.sel_gen (fun _ q => flat_exp_conventions q)
  case hcall =>
    intro r d a h f hr hh
    rcases r with _ | ⟨v, ⟨s, s'⟩, p, l1, l2⟩ <;> rcases h with _ | ⟨v', q, l1', l2'⟩ <;>
      simp_all [flat_exp_conventions]
  case hother =>
    intro p
    intros
    cases p <;> simp_all [flat_exp_conventions]
    grind
  all_goals intros
  all_goals simp_all [flat_exp_conventions, inst_select_exp_flat_exp_conventions]

/- HOL4: not_created_subprogs P (inst_select_exp bits c c' n exp) -/
theorem inst_select_exp_not_created_subprogs (P : wordLang.prog → Prop) (bits : Nat) (c : asm.asm_config) (c' n : Nat) (exp : wordLang.exp) : not_created_subprogs P (inst_select_exp bits c c' n exp) := by
  apply Aux.M13PartA.sel_exp_gen (not_created_subprogs P) <;> intros <;> simp_all [not_created_subprogs]

/- HOL4: not_created_subprogs P prog ⇒ not_created_subprogs P (inst_select bits c n prog) -/
theorem inst_select_not_created_subprogs (P : wordLang.prog → Prop) (bits : Nat) (c : asm.asm_config) (n : Nat) (prog : wordLang.prog) : not_created_subprogs P prog → not_created_subprogs P (inst_select bits c n prog) := by
  apply Aux.M13PartA.sel_gen (fun p q => not_created_subprogs P p → not_created_subprogs P q)
  case hcall =>
    intro r d a h f hr hh
    rcases r with _ | ⟨v, ⟨s, s'⟩, p, l1, l2⟩ <;> rcases h with _ | ⟨v', q, l1', l2'⟩ <;>
      simp_all [not_created_subprogs]
  all_goals intros
  all_goals simp_all [not_created_subprogs, inst_select_exp_not_created_subprogs]

/- HOL4: ∀bits c tar temp exp. isa_bits c = bits ∧ addr_offset_ok c 0 ⇒ full_inst_ok_less c (inst_select_exp bits c tar temp exp:wordLang$prog) -/
theorem inst_select_exp_full_inst_ok_less (bits : Nat) (c : asm.asm_config) (tar temp : Nat) (exp : wordLang.exp) : isa_bits c = bits ∧ addr_offset_ok c 0 → full_inst_ok_less c (inst_select_exp bits c tar temp exp) :=
  fun h => Aux.M13PartA.sel_exp_ok bits c h.1 h.2 tar temp exp

/- HOL4: ∀bits c temp (prog:wordLang$prog). isa_bits c = bits ∧ addr_offset_ok c 0 ∧ hw_offset_ok c 0 ∧ byte_offset_ok c 0 ∧ every_inst (inst_ok_less c) prog ⇒ full_inst_ok_less c (inst_select bits c temp prog) -/
theorem inst_select_full_inst_ok_less (bits : Nat) (c : asm.asm_config) (temp : Nat) (prog : wordLang.prog) : isa_bits c = bits ∧ addr_offset_ok c 0 ∧ hw_offset_ok c 0 ∧ byte_offset_ok c 0 ∧ every_inst (inst_ok_less c) prog → full_inst_ok_less c (inst_select bits c temp prog) := by
  rintro ⟨hb, h0, hh, hy, hp⟩
  have he := fun tar temp exp => inst_select_exp_full_inst_ok_less bits c tar temp exp ⟨hb, h0⟩
  revert hp
  apply Aux.M13PartA.sel_gen (fun p q => every_inst (inst_ok_less c) p → full_inst_ok_less c q)
  case hcall =>
    intro r d a h f hr hh
    rcases r with _ | ⟨v, ⟨s, s'⟩, p, l1, l2⟩ <;> rcases h with _ | ⟨v', q, l1', l2'⟩ <;>
      simp_all [every_inst, full_inst_ok_less]
  case hstore =>
    intro e v x w hw _
    rcases hw with rfl | hw <;> simp_all [full_inst_ok_less, inst_ok_less]
  case hshare =>
    intro op v e x _
    cases op <;> simp_all [full_inst_ok_less, wordLang.exp_to_addr]
  case hshare' =>
    intro op v e x w hw _
    cases op <;> simp_all [full_inst_ok_less, wordLang.exp_to_addr]
  case hother =>
    intro p
    intros
    cases p <;> simp_all [every_inst, full_inst_ok_less]
    grind
  all_goals intros
  all_goals simp_all [every_inst, full_inst_ok_less]

/- HOL4: ∀bits a b c exp. word_get_code_labels (inst_select_exp bits a b c exp) = {} -/
theorem word_get_code_labels_inst_select_exp (bits : Nat) (a : asm.asm_config) (b c : Nat) (exp : wordLang.exp) : word_get_code_labels (inst_select_exp bits a b c exp) = HOL.EMPTY := by
  apply Aux.M13PartA.sel_exp_gen (fun p => get_code_labels p = HOL.EMPTY) <;> intros <;>
    simp_all [get_code_labels]
  funext x
  simp [HOL.UNION, HOL.EMPTY]

/- HOL4: ∀bits ac v ps. word_get_code_labels (inst_select bits ac v ps) = word_get_code_labels ps -/
theorem word_get_code_labels_inst_select (bits : Nat) (ac : asm.asm_config) (v : Nat) (ps : wordLang.prog) : word_get_code_labels (inst_select bits ac v ps) = word_get_code_labels ps := by
  have hu : HOL.UNION (HOL.EMPTY : HOL.set Nat) HOL.EMPTY = HOL.EMPTY := by
    funext x; simp [HOL.UNION, HOL.EMPTY]
  have he : ∀ b c e, get_code_labels (inst_select_exp bits ac b c e) = HOL.EMPTY :=
    fun b c e => word_get_code_labels_inst_select_exp bits ac b c e
  apply Aux.M13PartA.sel_gen (fun p q => get_code_labels q = get_code_labels p)
  case hcall =>
    intro r d a h f hr hh
    rcases r with _ | ⟨v, ⟨s, s'⟩, p, l1, l2⟩ <;> rcases h with _ | ⟨v', q, l1', l2'⟩ <;>
      simp_all [get_code_labels]
  all_goals intros
  all_goals simp_all [get_code_labels]

/- HOL4: ∀bits a b c exp. word_good_handlers n (inst_select_exp bits a b c exp) -/
theorem word_good_handlers_inst_select_exp (n bits : Nat) (a : asm.asm_config) (b c : Nat) (exp : wordLang.exp) : word_good_handlers n (inst_select_exp bits a b c exp) := by
  apply Aux.M13PartA.sel_exp_gen (good_handlers n) <;> intros <;> simp_all [good_handlers]

/- HOL4: ∀bits ac v ps. word_good_handlers n (inst_select bits ac v ps) ⇔ word_good_handlers n ps -/
theorem word_good_handlers_inst_select (n : Nat) (bits : Nat) (ac : asm.asm_config) (v : Nat) (ps : wordLang.prog) : word_good_handlers n (inst_select bits ac v ps) ↔ word_good_handlers n ps := by
  have he : ∀ b c e, good_handlers n (inst_select_exp bits ac b c e) :=
    fun b c e => word_good_handlers_inst_select_exp n bits ac b c e
  apply Aux.M13PartA.sel_gen (fun p q => good_handlers n q ↔ good_handlers n p)
  case hcall =>
    intro r d a h f hr hh
    rcases r with _ | ⟨v, ⟨s, s'⟩, p, l1, l2⟩ <;> rcases h with _ | ⟨v', q, l1', l2'⟩ <;>
      simp_all [good_handlers]
  all_goals intros
  all_goals simp_all [good_handlers]

/- HOL4: ∀ls a b c d e f g h. fake_moves prio ls a b c = (d,e,f,g,h) ⇒ extract_labels d = [] ∧ extract_labels e = [] -/
theorem fake_moves_no_labs (prio : Option (Sum Unit Unit)) (ls : List Nat) (a b : HOL.num_map Nat) (c : Nat) (d e : wordLang.prog) (f : Nat) (g h : HOL.num_map Nat) : fake_moves prio ls a b c = (d,e,f,g,h) → extract_labels d = [] ∧ extract_labels e = [] := by
  induction ls generalizing a b c d e f g h with
  | nil => intro h; cases h; simp [extract_labels]
  | cons x xs ih =>
    have hi := ih a b c (fake_moves prio xs a b c).fst (fake_moves prio xs a b c).2.fst
      (fake_moves prio xs a b c).2.2.fst (fake_moves prio xs a b c).2.2.2.fst
      (fake_moves prio xs a b c).2.2.2.snd rfl
    simp only [fake_moves]
    split <;> try split
    all_goals intro h
    all_goals rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
    all_goals simp [extract_labels, fake_move, hi]

/- HOL4: ∀ls. extract_labels (FOLDR Seq Skip (MAP (λr. fake_move r) ls)) = [] -/
theorem fake_seq_no_labs (ls : List Nat) : extract_labels (HOL.FOLDR Seq .Skip (MAP fake_move ls)) = [] := by
  induction ls with
  | nil => simp [HOL.FOLDR, extract_labels]
  | cons x xs ih => simpa [HOL.FOLDR, fake_move, extract_labels] using ih

/- HOL4: ∀ls. word_get_code_labels (FOLDR Seq Skip (MAP (λr. fake_move r) ls)) = {} -/
theorem fake_seq_get_code_labels (ls : List Nat) : word_get_code_labels (HOL.FOLDR Seq .Skip (MAP fake_move ls)) = HOL.EMPTY := by
  induction ls with
  | nil => simp [HOL.FOLDR, word_get_code_labels, get_code_labels]
  | cons x xs ih =>
      change HOL.UNION HOL.EMPTY (word_get_code_labels (HOL.FOLDR Seq .Skip (MAP fake_move xs))) = HOL.EMPTY
      rw [ih]
      funext y
      simp [HOL.UNION, HOL.EMPTY]

/- HOL4: ∀ls. word_good_handlers n (FOLDR Seq Skip (MAP (λr. fake_move r) ls)) -/
theorem fake_seq_good_handlers (n : Nat) (ls : List Nat) : word_good_handlers n (HOL.FOLDR Seq .Skip (MAP fake_move ls)) := by
  induction ls with
  | nil => simp [HOL.FOLDR, word_good_handlers, good_handlers]
  | cons x xs ih => simpa [HOL.FOLDR, fake_move, word_good_handlers, good_handlers] using ih

/- HOL4: ∀ls. flat_exp_conventions (FOLDR Seq Skip (MAP (λr. fake_move r) ls)) -/
theorem fake_seq_flat_exp_conventions (ls : List Nat) : flat_exp_conventions (HOL.FOLDR Seq .Skip (MAP fake_move ls)) := by
  induction ls with
  | nil => simp [HOL.FOLDR, flat_exp_conventions]
  | cons x xs ih => simpa [HOL.FOLDR, fake_move, flat_exp_conventions] using ih

/- HOL4: ∀ls. wf_cutsets (FOLDR Seq Skip (MAP (λr. fake_move r) ls)) -/
theorem fake_seq_wf_cutsets (ls : List Nat) : wf_cutsets (HOL.FOLDR Seq .Skip (MAP fake_move ls)) := by
  induction ls with
  | nil => simp [HOL.FOLDR, wf_cutsets]
  | cons x xs ih => simpa [HOL.FOLDR, fake_move, wf_cutsets] using ih

/- HOL4: extract_labels (ssa_reconcile cur_ssa tgt_ssa ns) = [] -/
theorem ssa_reconcile_no_labs {α : Type} (cur_ssa tgt_ssa : HOL.num_map Nat) (ns : HOL.num_map α) : extract_labels (ssa_reconcile cur_ssa tgt_ssa ns) = [] := by
  exact (Aux.M13PartB.moves_properties (Aux.M13PartB.reconcile_moves cur_ssa tgt_ssa ns) (fun _ => True) 0).1

/- HOL4: word_get_code_labels (ssa_reconcile cur_ssa tgt_ssa ns) = {} -/
theorem ssa_reconcile_get_code_labels {α : Type} (cur_ssa tgt_ssa : HOL.num_map Nat) (ns : HOL.num_map α) : word_get_code_labels (ssa_reconcile cur_ssa tgt_ssa ns) = HOL.EMPTY := by
  exact (Aux.M13PartB.moves_properties (Aux.M13PartB.reconcile_moves cur_ssa tgt_ssa ns) (fun _ => True) 0).2.1

/- HOL4: word_good_handlers n (ssa_reconcile cur_ssa tgt_ssa ns) -/
theorem ssa_reconcile_good_handlers {α : Type} (n : Nat) (cur_ssa tgt_ssa : HOL.num_map Nat) (ns : HOL.num_map α) : word_good_handlers n (ssa_reconcile cur_ssa tgt_ssa ns) := by
  exact (Aux.M13PartB.moves_properties (Aux.M13PartB.reconcile_moves cur_ssa tgt_ssa ns) (fun _ => True) n).2.2.1

/- HOL4: flat_exp_conventions (ssa_reconcile cur_ssa tgt_ssa ns) -/
theorem ssa_reconcile_flat_exp_conventions {α : Type} (cur_ssa tgt_ssa : HOL.num_map Nat) (ns : HOL.num_map α) : flat_exp_conventions (ssa_reconcile cur_ssa tgt_ssa ns) := by
  exact (Aux.M13PartB.moves_properties (Aux.M13PartB.reconcile_moves cur_ssa tgt_ssa ns) (fun _ => True) 0).2.2.2.1

/- HOL4: wf_cutsets (ssa_reconcile cur_ssa tgt_ssa ns) -/
theorem ssa_reconcile_wf_cutsets {α : Type} (cur_ssa tgt_ssa : HOL.num_map Nat) (ns : HOL.num_map α) : wf_cutsets (ssa_reconcile cur_ssa tgt_ssa ns) := by
  exact (Aux.M13PartB.moves_properties (Aux.M13PartB.reconcile_moves cur_ssa tgt_ssa ns) (fun _ => True) 0).2.2.2.2.1

/- HOL4: loop_setup names exit_names ssa na = (setup_prog,ssa',na') ⇒ extract_labels setup_prog = [] -/
theorem loop_setup_no_labs (names exit_names : HOL.num_map Unit) (ssa : HOL.num_map Nat) (na : Nat) (setup_prog : wordLang.prog) (ssa' : HOL.num_map Nat) (na' : Nat) : loop_setup names exit_names ssa na = (setup_prog,ssa',na') → extract_labels setup_prog = [] := by
  intro h
  have hp := Aux.M13PartB.loop_setup_moves names exit_names ssa na
  rw [h] at hp
  exact (Aux.M13PartB.moves_properties hp (fun _ => True) 0).1

/- HOL4: loop_setup names exit_names ssa na = (setup_prog,ssa',na') ⇒ word_get_code_labels setup_prog = {} -/
theorem loop_setup_get_code_labels (names exit_names : HOL.num_map Unit) (ssa : HOL.num_map Nat) (na : Nat) (setup_prog : wordLang.prog) (ssa' : HOL.num_map Nat) (na' : Nat) : loop_setup names exit_names ssa na = (setup_prog,ssa',na') → word_get_code_labels setup_prog = HOL.EMPTY := by
  intro h
  have hp := Aux.M13PartB.loop_setup_moves names exit_names ssa na
  rw [h] at hp
  exact (Aux.M13PartB.moves_properties hp (fun _ => True) 0).2.1

/- HOL4: loop_setup names exit_names ssa na = (setup_prog,ssa',na') ⇒ word_good_handlers n setup_prog -/
theorem loop_setup_good_handlers (n : Nat) (names exit_names : HOL.num_map Unit) (ssa : HOL.num_map Nat) (na : Nat) (setup_prog : wordLang.prog) (ssa' : HOL.num_map Nat) (na' : Nat) : loop_setup names exit_names ssa na = (setup_prog,ssa',na') → word_good_handlers n setup_prog := by
  intro h
  have hp := Aux.M13PartB.loop_setup_moves names exit_names ssa na
  rw [h] at hp
  exact (Aux.M13PartB.moves_properties hp (fun _ => True) n).2.2.1

/- HOL4: loop_setup names exit_names ssa na = (setup_prog,ssa',na') ⇒ flat_exp_conventions setup_prog -/
theorem loop_setup_flat_exp_conventions (names exit_names : HOL.num_map Unit) (ssa : HOL.num_map Nat) (na : Nat) (setup_prog : wordLang.prog) (ssa' : HOL.num_map Nat) (na' : Nat) : loop_setup names exit_names ssa na = (setup_prog,ssa',na') → flat_exp_conventions setup_prog := by
  intro h
  have hp := Aux.M13PartB.loop_setup_moves names exit_names ssa na
  rw [h] at hp
  exact (Aux.M13PartB.moves_properties hp (fun _ => True) 0).2.2.2.1

/- HOL4: loop_setup names exit_names ssa na = (setup_prog,ssa',na') ⇒ wf_cutsets setup_prog -/
theorem loop_setup_wf_cutsets (names exit_names : HOL.num_map Unit) (ssa : HOL.num_map Nat) (na : Nat) (setup_prog : wordLang.prog) (ssa' : HOL.num_map Nat) (na' : Nat) : loop_setup names exit_names ssa na = (setup_prog,ssa',na') → wf_cutsets setup_prog := by
  intro h
  have hp := Aux.M13PartB.loop_setup_moves names exit_names ssa na
  rw [h] at hp
  exact (Aux.M13PartB.moves_properties hp (fun _ => True) 0).2.2.2.2.1

/- HOL4: ∀bits prog n. extract_labels prog = extract_labels (full_ssa_cc_trans bits n prog) -/
theorem full_ssa_cc_trans_lab_pres : ∀ bits prog n, extract_labels prog = extract_labels (full_ssa_cc_trans bits n prog) := by
  intro bits prog n
  exact (Aux.M13PartB.Good.pre (Aux.M13PartB.setup_ssa_moves bits n (limit_var bits prog) prog)
    (Aux.M13PartB.ssa_good bits prog _ _ [])).1.symm

/- HOL4: ssa_cc_trans_inst bits i ssa na = (i',ssa',na') ⇒ not_created_subprogs P i' -/
theorem ssa_cc_trans_inst_not_created_subprogs (P : wordLang.prog → Prop) (bits : Nat) (i : asm.inst) (i' : wordLang.prog) (ssa ssa' : HOL.num_map Nat) (na na' : Nat) : ssa_cc_trans_inst bits i ssa na = (i',ssa',na') → not_created_subprogs P i' := by
  intro h
  have hp := Aux.M13PartB.ssa_inst_no_created P bits i ssa na
  rw [h] at hp
  exact hp

/- HOL4: fake_moves prio ls nL nR n = (prog1, prog2, n' ,ssa, ssa') ⇒ not_created_subprogs P prog1 ∧ not_created_subprogs P prog2 -/
theorem fake_moves_not_created_subprogs (P : wordLang.prog → Prop) (prio : Option (Sum Unit Unit)) (ls : List Nat) (nL nR : HOL.num_map Nat) (n : Nat) (prog1 prog2 : wordLang.prog) (n' : Nat) (ssa ssa' : HOL.num_map Nat) : fake_moves prio ls nL nR n = (prog1,prog2,n',ssa,ssa') → not_created_subprogs P prog1 ∧ not_created_subprogs P prog2 := by
  intro h
  have hp := Aux.M13PartB.fake_moves_moves prio ls nL nR n
  rw [h] at hp
  exact ⟨(Aux.M13PartB.moves_properties hp.1 P 0).2.2.2.2.2, (Aux.M13PartB.moves_properties hp.2 P 0).2.2.2.2.2⟩

/- HOL4: ∀ls. not_created_subprogs P (FOLDR Seq Skip (MAP (λr. fake_move r) ls)) -/
theorem fake_seq_not_created_subprogs (P : wordLang.prog → Prop) (ls : List Nat) : not_created_subprogs P (HOL.FOLDR Seq .Skip (MAP fake_move ls)) := by
  exact (Aux.M13PartB.moves_properties (Aux.M13PartB.fake_seq_moves ls) P 0).2.2.2.2.2

/- HOL4: loop_setup names exit_names ssa na = (setup_prog,ssa',na') ⇒ not_created_subprogs P setup_prog -/
theorem loop_setup_not_created_subprogs (P : wordLang.prog → Prop) (names exit_names : HOL.num_map Unit) (ssa : HOL.num_map Nat) (na : Nat) (setup_prog : wordLang.prog) (ssa' : HOL.num_map Nat) (na' : Nat) : loop_setup names exit_names ssa na = (setup_prog,ssa',na') → not_created_subprogs P setup_prog := by
  intro h
  have hp := Aux.M13PartB.loop_setup_moves names exit_names ssa na
  rw [h] at hp
  exact (Aux.M13PartB.moves_properties hp P 0).2.2.2.2.2

/- HOL4: not_created_subprogs P prog ∧ ssa_cc_trans bits prog ssa n lt = (prog', ssa', na)⇒ not_created_subprogs P prog' -/
theorem ssa_cc_trans_not_created_subprogs (P : wordLang.prog → Prop) (bits : Nat) (prog prog' : wordLang.prog) (ssa ssa' : HOL.num_map Nat) (n na : Nat) (lt : List (HOL.num_map Nat × HOL.num_set × HOL.num_set)) : not_created_subprogs P prog ∧ ssa_cc_trans bits prog ssa n lt = (prog',ssa',na) → not_created_subprogs P prog' := by
  intro ⟨hp, h⟩
  have hg := Aux.M13PartB.ssa_good bits prog ssa n lt
  rw [h] at hg
  exact hg.2.2.2.2.2 P hp

/- HOL4: not_created_subprogs P prog ∧ setup_ssa bits n v prog = (mov, ssa, na)⇒ not_created_subprogs P mov -/
theorem setup_ssa_not_created_subprogs (P : wordLang.prog → Prop) (bits n v : Nat) (prog mov : wordLang.prog) (ssa : HOL.num_map Nat) (na : Nat) : not_created_subprogs P prog ∧ setup_ssa bits n v prog = (mov,ssa,na) → not_created_subprogs P mov := by
  intro h
  have hp := Aux.M13PartB.setup_ssa_moves bits n v prog
  rw [h.2] at hp
  exact (Aux.M13PartB.moves_properties hp P 0).2.2.2.2.2

/- HOL4: not_created_subprogs P prog ⇒ not_created_subprogs P (full_ssa_cc_trans bits n prog) -/
theorem full_ssa_cc_trans_not_created_subprogs (P : wordLang.prog → Prop) (bits n : Nat) (prog : wordLang.prog) : not_created_subprogs P prog → not_created_subprogs P (full_ssa_cc_trans bits n prog) := by
  intro hp
  unfold full_ssa_cc_trans
  dsimp only
  generalize hs : setup_ssa bits n (limit_var bits prog) prog = q
  rcases q with ⟨mov,ssa,na⟩
  generalize ht : ssa_cc_trans bits prog ssa na [] = r
  rcases r with ⟨p,ssa',na'⟩
  have hmov := setup_ssa_not_created_subprogs P bits n (limit_var bits prog) prog mov ssa na ⟨hp,hs⟩
  have hp' := ssa_cc_trans_not_created_subprogs P bits prog p ssa ssa' na na' [] ⟨hp,ht⟩
  simpa [not_created_subprogs] using And.intro hmov hp'

/- HOL4: ∀a b c d e f g h i. fake_moves prio a b c d = (e,f,g,h,i) ⇒ word_get_code_labels e = {} ∧ word_get_code_labels f = {} -/
theorem word_get_code_labels_fake_moves (prio : Option (Sum Unit Unit)) (a : List Nat) (b c : HOL.num_map Nat) (d : Nat) (e f : wordLang.prog) (g : Nat) (h i : HOL.num_map Nat) : fake_moves prio a b c d = (e,f,g,h,i) → word_get_code_labels e = HOL.EMPTY ∧ word_get_code_labels f = HOL.EMPTY := by
  intro he
  have hp := Aux.M13PartB.fake_moves_moves prio a b c d
  rw [he] at hp
  exact ⟨(Aux.M13PartB.moves_properties hp.1 (fun _ => True) 0).2.1, (Aux.M13PartB.moves_properties hp.2 (fun _ => True) 0).2.1⟩

/- HOL4: ∀bits x y z lt a b c. ssa_cc_trans bits x y z lt = (a,b,c) ⇒ word_get_code_labels a = word_get_code_labels x -/
theorem word_get_code_labels_ssa_cc_trans (bits : Nat) (x a : wordLang.prog) (y : HOL.num_map Nat) (z : Nat) (lt : List (HOL.num_map Nat × HOL.num_set × HOL.num_set)) (b : HOL.num_map Nat) (c : Nat) : ssa_cc_trans bits x y z lt = (a,b,c) → word_get_code_labels a = word_get_code_labels x := by
  intro h
  have hg := Aux.M13PartB.ssa_good bits x y z lt
  rw [h] at hg
  exact hg.2.1

/- HOL4: ∀m p. word_get_code_labels (full_ssa_cc_trans bits m p) = word_get_code_labels p -/
theorem word_get_code_labels_full_ssa_cc_trans (bits m : Nat) (p : wordLang.prog) : word_get_code_labels (full_ssa_cc_trans bits m p) = word_get_code_labels p := by
  unfold full_ssa_cc_trans
  dsimp only
  generalize hs : setup_ssa bits m (limit_var bits p) p = q
  rcases q with ⟨mov,ssa,na⟩
  generalize ht : ssa_cc_trans bits p ssa na [] = r
  rcases r with ⟨p',ssa',na'⟩
  have h := word_get_code_labels_ssa_cc_trans bits p p' ssa na [] ssa' na' ht
  have hm : get_code_labels mov = HOL.EMPTY := by
    have hh := congrArg (fun x => get_code_labels x.1) hs
    simpa [setup_ssa, get_code_labels] using hh.symm
  change HOL.UNION (get_code_labels mov) (get_code_labels p') = get_code_labels p
  rw [hm]
  rw [show HOL.UNION HOL.EMPTY (get_code_labels p') = get_code_labels p' by
    funext x
    simp [HOL.UNION, HOL.EMPTY]]
  exact h

/- HOL4: ∀a b c d e f g h i. fake_moves prio a b c d = (e,f,g,h,i) ⇒ word_good_handlers n e ∧ word_good_handlers n f -/
theorem word_good_handlers_fake_moves (n : Nat) (prio : Option (Sum Unit Unit)) (a : List Nat) (b c : HOL.num_map Nat) (d : Nat) (e f : wordLang.prog) (g : Nat) (h i : HOL.num_map Nat) : fake_moves prio a b c d = (e,f,g,h,i) → word_good_handlers n e ∧ word_good_handlers n f := by
  intro he
  have hp := Aux.M13PartB.fake_moves_moves prio a b c d
  rw [he] at hp
  exact ⟨(Aux.M13PartB.moves_properties hp.1 (fun _ => True) n).2.2.1, (Aux.M13PartB.moves_properties hp.2 (fun _ => True) n).2.2.1⟩

/- HOL4: ∀bits x y z lt a b c. ssa_cc_trans bits x y z lt = (a,b,c) ⇒ word_good_handlers n a = word_good_handlers n x -/
theorem word_good_handlers_ssa_cc_trans (n bits : Nat) (x a : wordLang.prog) (y : HOL.num_map Nat) (z : Nat) (lt : List (HOL.num_map Nat × HOL.num_set × HOL.num_set)) (b : HOL.num_map Nat) (c : Nat) : ssa_cc_trans bits x y z lt = (a,b,c) → (word_good_handlers n a ↔ word_good_handlers n x) := by
  intro h
  have hg := Aux.M13PartB.ssa_good bits x y z lt
  rw [h] at hg
  exact hg.2.2.1 n

/- HOL4: ∀m p. word_good_handlers n (full_ssa_cc_trans bits m p) ⇔ word_good_handlers n p -/
theorem word_good_handlers_full_ssa_cc_trans (n bits m : Nat) (p : wordLang.prog) : word_good_handlers n (full_ssa_cc_trans bits m p) ↔ word_good_handlers n p := by
  unfold full_ssa_cc_trans
  dsimp only
  generalize hs : setup_ssa bits m (limit_var bits p) p = q
  rcases q with ⟨mov,ssa,na⟩
  generalize ht : ssa_cc_trans bits p ssa na [] = r
  rcases r with ⟨p',ssa',na'⟩
  have h := word_good_handlers_ssa_cc_trans n bits p p' ssa na [] ssa' na' ht
  have hm : word_good_handlers n mov := by
    have hh := congrArg (fun x => word_good_handlers n x.1) hs
    simpa [setup_ssa, good_handlers] using hh.symm
  change (word_good_handlers n mov ∧ word_good_handlers n p') ↔ word_good_handlers n p
  constructor
  · intro hx
    exact h.mp hx.2
  · intro hp
    exact ⟨hm, h.mpr hp⟩

/- HOL4: flat_exp_conventions (ShareInst op v exp) <=> ((?v c. exp = Op Add [Var v;Const c]) \/ (?v. exp = Var v)) -/
theorem flat_exp_conventions_ShareInst (op : asm.memop) (v : Nat) (exp : wordLang.exp) : flat_exp_conventions (.ShareInst op v exp) ↔ (∃ v c, exp = .Op .Add [.Var v, .Const c] ∨ ∃ v, exp = .Var v) := by
  cases exp with
  | Const x => simp [flat_exp_conventions]
  | Var x => simp [flat_exp_conventions]
  | Lookup x => simp [flat_exp_conventions]
  | Load x => simp [flat_exp_conventions]
  | Shift sh x y => simp [flat_exp_conventions]
  | Op bop es =>
    cases bop with
    | Add =>
      cases es with
      | nil => simp [flat_exp_conventions]
      | cons e es =>
        cases e with
        | Var x =>
          cases es with
          | nil => simp [flat_exp_conventions]
          | cons e es =>
            cases e with
            | Const c => cases es <;> simp [flat_exp_conventions]
            | _ => simp [flat_exp_conventions]
        | _ => simp [flat_exp_conventions]
    | _ => simp [flat_exp_conventions]

/- HOL4: ∀ls ssal ssar na l r a b c conf. fake_moves prio ls ssal ssar na = (l,r,a,b,c) ⇒ flat_exp_conventions l ∧ flat_exp_conventions r -/
theorem flat_exp_conventions_fake_moves (prio : Option (Sum Unit Unit)) (ls : List Nat) (ssal ssar : HOL.num_map Nat) (na : Nat) (l r : wordLang.prog) (a : Nat) (b c : HOL.num_map Nat) : fake_moves prio ls ssal ssar na = (l,r,a,b,c) → flat_exp_conventions l ∧ flat_exp_conventions r := by
  intro he
  have hp := Aux.M13PartB.fake_moves_moves prio ls ssal ssar na
  rw [he] at hp
  exact ⟨(Aux.M13PartB.moves_properties hp.1 (fun _ => True) 0).2.2.2.1, (Aux.M13PartB.moves_properties hp.2 (fun _ => True) 0).2.2.2.1⟩

/- HOL4: ∀bits prog ssa na lt. flat_exp_conventions prog ⇒ flat_exp_conventions (FST (ssa_cc_trans bits prog ssa na lt)) -/
theorem ssa_cc_trans_flat_exp_conventions (bits : Nat) (prog : wordLang.prog) (ssa : HOL.num_map Nat) (na : Nat) (lt : List (HOL.num_map Nat × HOL.num_set × HOL.num_set)) : flat_exp_conventions prog → flat_exp_conventions (ssa_cc_trans bits prog ssa na lt).1 := by
  exact (Aux.M13PartB.ssa_good bits prog ssa na lt).2.2.2.1

/- HOL4: ∀prog n. flat_exp_conventions prog ⇒ flat_exp_conventions (full_ssa_cc_trans bits n prog) -/
theorem full_ssa_cc_trans_flat_exp_conventions : ∀ prog n, flat_exp_conventions prog → flat_exp_conventions (full_ssa_cc_trans bits n prog) := by
  intro prog n hp
  unfold full_ssa_cc_trans
  dsimp only
  generalize hs : setup_ssa bits n (limit_var bits prog) prog = q
  rcases q with ⟨mov,ssa,na⟩
  generalize ht : ssa_cc_trans bits prog ssa na [] = r
  rcases r with ⟨p,ssa',na'⟩
  have h := ssa_cc_trans_flat_exp_conventions bits prog ssa na [] hp
  have hm : flat_exp_conventions mov := by
    have hh := congrArg (fun x => flat_exp_conventions x.1) hs
    simpa [setup_ssa, flat_exp_conventions] using hh.symm
  simpa [flat_exp_conventions] using And.intro hm (by simpa [ht] using h)

/- HOL4: ∀ls A B C L R D E G. fake_moves prio ls A B C = (L,R,D,E,G) ⇒ wf_cutsets L ∧ wf_cutsets R -/
theorem fake_moves_wf_cutsets (prio : Option (Sum Unit Unit)) (ls : List Nat) (A B : HOL.num_map Nat) (C : Nat) (L R : wordLang.prog) (D : Nat) (E G : HOL.num_map Nat) : fake_moves prio ls A B C = (L,R,D,E,G) → wf_cutsets L ∧ wf_cutsets R := by
  intro he
  have hp := Aux.M13PartB.fake_moves_moves prio ls A B C
  rw [he] at hp
  exact ⟨(Aux.M13PartB.moves_properties hp.1 (fun _ => True) 0).2.2.2.2.1, (Aux.M13PartB.moves_properties hp.2 (fun _ => True) 0).2.2.2.2.1⟩

/- HOL4: ∀bits prog ssa na lt. let (prog',ssa',na') = ssa_cc_trans bits prog ssa na lt in wf_cutsets prog' -/
theorem ssa_cc_trans_wf_cutsets (bits : Nat) (prog : wordLang.prog) (ssa : HOL.num_map Nat) (na : Nat) (lt : List (HOL.num_map Nat × HOL.num_set × HOL.num_set)) : wf_cutsets (ssa_cc_trans bits prog ssa na lt).1 := by
  exact (Aux.M13PartB.ssa_good bits prog ssa na lt).2.2.2.2.1

/- HOL4: ∀n prog. wf_cutsets (full_ssa_cc_trans bits n prog) -/
theorem full_ssa_cc_trans_wf_cutsets (bits n : Nat) (prog : wordLang.prog) : wf_cutsets (full_ssa_cc_trans bits n prog) := by
  unfold full_ssa_cc_trans
  dsimp only
  generalize hs : setup_ssa bits n (limit_var bits prog) prog = q
  rcases q with ⟨mov,ssa,na⟩
  generalize ht : ssa_cc_trans bits prog ssa na [] = r
  rcases r with ⟨p,ssa',na'⟩
  have h := ssa_cc_trans_wf_cutsets bits prog ssa na []
  have hm : wf_cutsets mov := by
    have hh := congrArg (fun x => wf_cutsets x.1) hs
    simpa [setup_ssa, wf_cutsets] using hh.symm
  simpa [wf_cutsets] using And.intro hm (by simpa [ht] using h)

/- HOL4: ∀bits prog q r lt. not_created_subprogs P prog ⇒ not_created_subprogs P (FST (remove_dead bits prog q r lt)) -/
theorem remove_dead_not_created_subprogs (P : wordLang.prog → Prop) (bits : Nat) (prog : wordLang.prog) (q : HOL.num_set) (r : List stackLang.store_name) (lt : List (HOL.num_set × HOL.num_set)) : not_created_subprogs P prog → not_created_subprogs P (remove_dead bits prog q r lt).1 := by
  exact (Aux.M13PartB.remove_dead_red _ bits prog q r lt).created P

/- HOL4: not_created_subprogs P prog ⇒ not_created_subprogs P (remove_dead_prog bits prog) -/
theorem remove_dead_prog_not_created_subprogs (P : wordLang.prog → Prop) (bits : Nat) (prog : wordLang.prog) : not_created_subprogs P prog → not_created_subprogs P (remove_dead_prog bits prog) := by
  intro hp
  unfold remove_dead_prog
  simpa [remove_dead] using remove_dead_not_created_subprogs P bits prog HOL.LN [] [] hp

/- HOL4: ∀bits p live nlive lt c k. let comp = FST (remove_dead bits p live nlive lt) in (flat_exp_conventions p ⇒ flat_exp_conventions comp) ∧ (full_inst_ok_less c p ⇒ full_inst_ok_less c comp) ∧ (pre_alloc_conventions p ⇒ pre_alloc_conventions comp) ∧ (every_inst P p ⇒ every_inst P comp) ∧ (wf_cutsets p ⇒ wf_cutsets comp) ∧ (extract_labels p = extract_labels comp) -/
theorem remove_dead_conventions (P : asm.inst → Prop) (bits : Nat) (p : wordLang.prog) (live : HOL.num_set) (nlive : List stackLang.store_name) (lt : List (HOL.num_set × HOL.num_set)) (c : asm.asm_config) (k : Nat) :
  let comp := (remove_dead bits p live nlive lt).1
  (flat_exp_conventions p → flat_exp_conventions comp) ∧ (full_inst_ok_less c p → full_inst_ok_less c comp) ∧ (pre_alloc_conventions p → pre_alloc_conventions comp) ∧ (every_inst P p → every_inst P comp) ∧ (wf_cutsets p → wf_cutsets comp) ∧ extract_labels p = extract_labels comp := by
  have h := Aux.M13PartB.remove_dead_red (sizeOf p) bits p live nlive lt
  exact ⟨h.flat, h.inst_ok c, h.pre_alloc, h.every_inst P, h.wf, h.labels.symm⟩

/- HOL4: (flat_exp_conventions p ⇒ flat_exp_conventions (remove_dead_prog bits p)) ∧ (full_inst_ok_less c p ⇒ full_inst_ok_less c (remove_dead_prog bits p)) ∧ (pre_alloc_conventions p ⇒ pre_alloc_conventions (remove_dead_prog bits p)) ∧ (every_inst P p ⇒ every_inst P (remove_dead_prog bits p)) ∧ (wf_cutsets p ⇒ wf_cutsets (remove_dead_prog bits p)) ∧ extract_labels p = extract_labels (remove_dead_prog bits p) -/
theorem remove_dead_prog_conventions : (flat_exp_conventions p → flat_exp_conventions (remove_dead_prog bits p)) ∧
  (full_inst_ok_less c p → full_inst_ok_less c (remove_dead_prog bits p)) ∧
  (pre_alloc_conventions p → pre_alloc_conventions (remove_dead_prog bits p)) ∧
  (every_inst P p → every_inst P (remove_dead_prog bits p)) ∧
  (wf_cutsets p → wf_cutsets (remove_dead_prog bits p)) ∧
  extract_labels p = extract_labels (remove_dead_prog bits p) := by
  unfold remove_dead_prog
  have h := remove_dead_conventions P bits p HOL.LN [] [] c 0
  simpa [remove_dead] using h

/- HOL4: ∀bits ps live nlive lt. word_get_code_labels (FST (remove_dead bits ps live nlive lt)) ⊆ word_get_code_labels ps -/
theorem word_get_code_labels_remove_dead (bits : Nat) (ps : wordLang.prog) (live : HOL.num_set) (nlive : List stackLang.store_name) (lt : List (HOL.num_set × HOL.num_set)) : HOL.SUBSET (word_get_code_labels (remove_dead bits ps live nlive lt).1) (word_get_code_labels ps) := by
  exact (Aux.M13PartB.remove_dead_red _ bits ps live nlive lt).code

/- HOL4: word_get_code_labels (remove_dead_prog bits ps) ⊆ word_get_code_labels ps -/
theorem word_get_code_labels_remove_dead_prog (bits : Nat) (ps : wordLang.prog) : HOL.SUBSET (word_get_code_labels (remove_dead_prog bits ps)) (word_get_code_labels ps) := by
  unfold remove_dead_prog
  simpa [remove_dead] using word_get_code_labels_remove_dead bits ps HOL.LN [] []

/- HOL4: ∀bits ps live nlive lt. word_good_handlers n (FST (remove_dead bits ps live nlive lt)) ⇔ word_good_handlers n ps -/
theorem word_good_handlers_remove_dead (n bits : Nat) (ps : wordLang.prog) (live : HOL.num_set) (nlive : List stackLang.store_name) (lt : List (HOL.num_set × HOL.num_set)) : word_good_handlers n (remove_dead bits ps live nlive lt).1 ↔ word_good_handlers n ps := by
  exact (Aux.M13PartB.remove_dead_red _ bits ps live nlive lt).handlers n

/- HOL4: word_good_handlers n (remove_dead_prog bits ps) ⇔ word_good_handlers n ps -/
theorem word_good_handlers_remove_dead_prog (n bits : Nat) (ps : wordLang.prog) : word_good_handlers n (remove_dead_prog bits ps) ↔ word_good_handlers n ps := by
  unfold remove_dead_prog
  simpa [remove_dead] using word_good_handlers_remove_dead n bits ps HOL.LN [] []

/- HOL4: ∀p d d1 p1. word_cse d p = (d1,p1) ⇒ extract_labels p1 = extract_labels p -/
theorem word_cse_extract_labels (d : word_cse.knowledge) (p : wordLang.prog) (d1 : word_cse.knowledge) (p1 : wordLang.prog) : word_cse d p = (d1,p1) → extract_labels p1 = extract_labels p := by
  intro h
  have hr := Aux.M13PartB.cse_red p d
  rw [h] at hr
  exact hr.labels

/- HOL4: extract_labels (word_common_subexp_elim p) = extract_labels p -/
theorem extract_labels_word_common_subexp_elim : extract_labels (word_common_subexp_elim p) = extract_labels p := by
  have h := word_cse_extract_labels empty_data p (word_cse empty_data p).1 (word_cse empty_data p).2 rfl
  simpa [word_common_subexp_elim] using h

/- HOL4: !env i. not_created_subprogs P (SND (word_cseInst env i)) -/
theorem word_cseInst_not_created_subprogs (P : wordLang.prog → Prop) (env : word_cse.knowledge) (i : asm.inst) : not_created_subprogs P (word_cseInst env i).2 := by
  exact (Aux.M13PartB.cseInst_red env i).created P trivial

/- HOL4: !p env. not_created_subprogs P p ==> not_created_subprogs P (SND (word_cse env p)) -/
theorem word_cse_not_created_subprogs (P : wordLang.prog → Prop) (p : wordLang.prog) (env : word_cse.knowledge) : not_created_subprogs P p → not_created_subprogs P (word_cse env p).2 := by
  exact (Aux.M13PartB.cse_red p env).created P

/- HOL4: not_created_subprogs P prog ⇒ not_created_subprogs P (word_common_subexp_elim prog) -/
theorem word_common_subexp_elim_not_created_subprogs (P : wordLang.prog → Prop) (prog : wordLang.prog) : not_created_subprogs P prog → not_created_subprogs P (word_common_subexp_elim prog) := by
  intro hp
  simpa [word_common_subexp_elim] using word_cse_not_created_subprogs P prog empty_data hp

/- HOL4: word_good_handlers q (word_common_subexp_elim p) ⇔ word_good_handlers q p -/
theorem word_good_handlers_word_common_subexp_elim (q : Nat) (p : wordLang.prog) : word_good_handlers q (word_common_subexp_elim p) ↔ word_good_handlers q p := by
  exact (Aux.M13PartB.cse_red p empty_data).handlers q

/- HOL4: ∀p data data' (q:prog). word_cse data p = (data',q) ⇒ word_get_code_labels q ⊆ word_get_code_labels p -/
theorem word_cse_get_code_labels (p : wordLang.prog) (data data' : word_cse.knowledge) (q : wordLang.prog) : word_cse data p = (data',q) → HOL.SUBSET (word_get_code_labels q) (word_get_code_labels p) := by
  intro h
  have hr := Aux.M13PartB.cse_red p data
  rw [h] at hr
  exact hr.code

/- HOL4: word_get_code_labels (word_common_subexp_elim p) ⊆ word_get_code_labels p -/
theorem word_get_code_labels_word_common_subexp_elim (p : wordLang.prog) : HOL.SUBSET (word_get_code_labels (word_common_subexp_elim p)) (word_get_code_labels p) := by
  have h := word_cse_get_code_labels p empty_data (word_cse empty_data p).1 (word_cse empty_data p).2 rfl
  simpa [word_common_subexp_elim] using h

/- HOL4: ∀p data data' (q:prog). flat_exp_conventions p ∧ word_cse data p = (data',q) ⇒ flat_exp_conventions q -/
theorem word_cse_flat_exp_conventions (p : wordLang.prog) (data data' : word_cse.knowledge) (q : wordLang.prog) : flat_exp_conventions p ∧ word_cse data p = (data',q) → flat_exp_conventions q := by
  intro ⟨hp, h⟩
  have hr := Aux.M13PartB.cse_red p data
  rw [h] at hr
  exact hr.flat hp

/- HOL4: flat_exp_conventions p ⇒ flat_exp_conventions (word_common_subexp_elim p) -/
theorem flat_exp_conventions_word_common_subexp_elim : flat_exp_conventions p → flat_exp_conventions (word_common_subexp_elim p) := by
  intro hp
  exact word_cse_flat_exp_conventions p empty_data (word_cse empty_data p).1 (word_cse empty_data p).2 ⟨hp, rfl⟩

/- HOL4: ∀p data data' (q:prog). wf_cutsets p ∧ word_cse data p = (data',q) ⇒ wf_cutsets q -/
theorem word_cse_wf_cutsets (p : wordLang.prog) (data data' : word_cse.knowledge) (q : wordLang.prog) : wf_cutsets p ∧ word_cse data p = (data',q) → wf_cutsets q := by
  intro ⟨hp, h⟩
  have hr := Aux.M13PartB.cse_red p data
  rw [h] at hr
  exact hr.wf hp

/- HOL4: wf_cutsets p ⇒ wf_cutsets (word_common_subexp_elim p) -/
theorem wf_cutsets_word_common_subexp_elim : wf_cutsets p → wf_cutsets (word_common_subexp_elim p) := by
  intro hp
  exact word_cse_wf_cutsets p empty_data (word_cse empty_data p).1 (word_cse empty_data p).2 ⟨hp, rfl⟩

/- HOL4: ∀p cs. wf_cutsets p ⇒ wf_cutsets (FST (copy_prop_prog p cs)) -/
theorem wf_cutsets_copy_prop_aux (p : wordLang.prog) (cs : word_copy.copy_state) : wf_cutsets p → wf_cutsets (copy_prop_prog p cs).1 := by
  fun_induction copy_prop_prog p cs <;>
    simp_all [copy_prop_prog, wf_cutsets]
  · cases ‹asm.inst› <;> simp [copy_prop_inst, wf_cutsets]

/- HOL4: wf_cutsets p ⇒ wf_cutsets (copy_prop p) -/
theorem wf_cutsets_copy_prop : wf_cutsets p → wf_cutsets (copy_prop p) := by
  intro hp
  simpa [copy_prop] using wf_cutsets_copy_prop_aux p empty_eq hp

/- HOL4: ∀p cs. every_inst distinct_tar_reg p ⇒ every_inst distinct_tar_reg (FST (copy_prop_prog p cs)) -/
theorem every_inst_distinct_tar_reg_copy_prop_aux (p : wordLang.prog) (cs : word_copy.copy_state) : every_inst distinct_tar_reg p → every_inst distinct_tar_reg (copy_prop_prog p cs).1 := by
  exact Aux.M13PartB.prog_distinct p cs

/- HOL4: every_inst distinct_tar_reg p ⇒ every_inst distinct_tar_reg (copy_prop p) -/
theorem every_inst_distinct_tar_reg_copy_prop : every_inst distinct_tar_reg p → every_inst distinct_tar_reg (copy_prop p) := by
  intro hp
  simpa [copy_prop] using every_inst_distinct_tar_reg_copy_prop_aux p empty_eq hp

/- HOL4: ∀p cs. extract_labels (FST (copy_prop_prog p cs)) = extract_labels p -/
theorem extract_labels_copy_prop_aux (p : wordLang.prog) (cs : word_copy.copy_state) : extract_labels (copy_prop_prog p cs).1 = extract_labels p := by
  fun_induction copy_prop_prog p cs <;>
    simp_all [copy_prop_prog, extract_labels]
  · cases ‹asm.inst› <;> simp [copy_prop_inst, extract_labels]

/- HOL4: extract_labels (copy_prop p) = extract_labels p -/
theorem extract_labels_copy_prop : extract_labels (copy_prop p) = extract_labels p := by
  simpa [copy_prop] using extract_labels_copy_prop_aux p empty_eq

/- HOL4: ∀p cs. flat_exp_conventions p ⇒ flat_exp_conventions (FST (copy_prop_prog p cs)) -/
theorem flat_exp_conventions_copy_prop_aux (p : wordLang.prog) (cs : word_copy.copy_state) : flat_exp_conventions p → flat_exp_conventions (copy_prop_prog p cs).1 := by
  fun_induction copy_prop_prog p cs <;>
    simp_all [copy_prop_prog, flat_exp_conventions]
  case case24 op v exp cs =>
    intro h
    have h' := (flat_exp_conventions_ShareInst op v exp).mp h
    rcases h' with ⟨v', c, h' | ⟨v', h'⟩⟩
    · subst exp
      simp [copy_prop_share, flat_exp_conventions]
    · subst exp
      simp [copy_prop_share, flat_exp_conventions]
  case case4 i cs =>
    cases i <;> simp [copy_prop_inst, flat_exp_conventions]

/- HOL4: flat_exp_conventions p ⇒ flat_exp_conventions (copy_prop p) -/
theorem flat_exp_conventions_copy_prop : flat_exp_conventions p → flat_exp_conventions (copy_prop p) := by
  intro hp
  simpa [copy_prop] using flat_exp_conventions_copy_prop_aux p empty_eq hp

/- HOL4: (∀x. ¬is_alloc_var x ⇒ lookup x cs.to_eq = NONE) ⇒ ¬is_alloc_var x ⇒ lookup x (remove_eq cs y).to_eq = NONE -/
theorem copy_prop_prog_not_alloc_var_aux1 (cs : word_copy.copy_state) (x y : Nat) : (∀ x, ¬ is_alloc_var x → sptree.lookup x cs.to_eq = none) → ¬ is_alloc_var x → sptree.lookup x (remove_eq cs y).to_eq = none := by
  intro h hx
  unfold remove_eq
  cases hl : sptree.lookup y cs.to_eq with
  | none => simpa [hl] using h x hx
  | some c => simp [empty_eq, sptree.lookup]

/- HOL4: ∀cs. (∀x. ¬is_alloc_var x ⇒ lookup x cs.to_eq = NONE) ⇒ ¬is_alloc_var x ⇒ lookup x (remove_eqs cs yy).to_eq = NONE -/
theorem copy_prop_prog_not_alloc_var_aux2 (cs : word_copy.copy_state) (yy : List Nat) (x : Nat) : (∀ x, ¬ is_alloc_var x → sptree.lookup x cs.to_eq = none) → ¬ is_alloc_var x → sptree.lookup x (remove_eqs cs yy).to_eq = none := by
  intro h hx
  induction yy generalizing cs with
  | nil => simpa [remove_eqs] using h x hx
  | cons y ys ih =>
    simp only [remove_eqs]
    apply ih
    exact fun z hz => by
      apply copy_prop_prog_not_alloc_var_aux1 cs z y h hz

/- HOL4: ∀p cs. (∀x. ¬(is_alloc_var x) ⇒ lookup x cs.to_eq = NONE) ⇒ (∀x. ¬(is_alloc_var x) ⇒ lookup x (SND (copy_prop_prog p cs)).to_eq = NONE) -/
theorem copy_prop_prog_not_alloc_var (p : wordLang.prog) (cs : word_copy.copy_state) : (∀ x, ¬ is_alloc_var x → sptree.lookup x cs.to_eq = none) → ∀ x, ¬ is_alloc_var x → sptree.lookup x (copy_prop_prog p cs).2.to_eq = none := by
  exact fun h => Aux.M13PartB.ao_prog p h

/- HOL4: ∀p cs. (∀x. ¬(is_alloc_var x) ⇒ lookup x cs.to_eq = NONE) ⇒ pre_alloc_conventions p ⇒ pre_alloc_conventions (FST (copy_prop_prog p cs)) -/
theorem pre_alloc_conventions_copy_prop_aux (p : wordLang.prog) (cs : word_copy.copy_state) : (∀ x, ¬ is_alloc_var x → sptree.lookup x cs.to_eq = none) → pre_alloc_conventions p → pre_alloc_conventions (copy_prop_prog p cs).1 := by
  exact fun h hp => ⟨Aux.M13PartB.prog_stack _ p cs hp.1, Aux.M13PartB.prog_args p cs h hp.2⟩

/- HOL4: pre_alloc_conventions p ⇒ pre_alloc_conventions (copy_prop p) -/
theorem pre_alloc_conventions_copy_prop : pre_alloc_conventions p → pre_alloc_conventions (copy_prop p) := by
  intro hp
  apply (pre_alloc_conventions_copy_prop_aux p empty_eq ?_ hp)
  intro x hx
  simp [empty_eq, sptree.lookup]

/- HOL4: ∀p cs. full_inst_ok_less ac p ⇒ full_inst_ok_less ac (FST (copy_prop_prog p cs)) -/
theorem full_inst_ok_less_copy_prop_aux (ac : asm.asm_config) (p : wordLang.prog) (cs : word_copy.copy_state) : full_inst_ok_less ac p → full_inst_ok_less ac (copy_prop_prog p cs).1 := by
  exact Aux.M13PartB.prog_inst_ok ac p cs

/- HOL4: full_inst_ok_less ac p ⇒ full_inst_ok_less ac (copy_prop p) -/
theorem full_inst_ok_less_copy_prop : full_inst_ok_less ac p → full_inst_ok_less ac (copy_prop p) := by
  intro hp
  simpa [copy_prop] using full_inst_ok_less_copy_prop_aux ac p empty_eq hp

/- HOL4: word_get_code_labels (copy_prop ps) = word_get_code_labels ps -/
theorem word_get_code_labels_copy_prop (p : wordLang.prog) : word_get_code_labels (copy_prop p) = word_get_code_labels p := by
  have hi : ∀ i cs, word_get_code_labels (copy_prop_inst i cs).1 = HOL.EMPTY := by
    intro i cs
    fun_cases copy_prop_inst i cs <;> simp [copy_prop_inst, get_code_labels]
  unfold copy_prop
  fun_induction copy_prop_prog p word_copy.empty_eq <;> simp_all [copy_prop_prog, get_code_labels, hi]

/- HOL4: word_good_handlers n (copy_prop ps) ⇔ word_good_handlers n ps -/
theorem word_good_handlers_copy_prop (n : Nat) (p : wordLang.prog) : word_good_handlers n (copy_prop p) ↔ word_good_handlers n p := by
  have aux : ∀ (p : wordLang.prog) (cs : copy_state), word_good_handlers n (copy_prop_prog p cs).1 ↔ word_good_handlers n p := by
    intro p cs
    fun_induction copy_prop_prog p cs <;> simp_all [copy_prop_prog, good_handlers]
    case case4 i cs => cases i <;> simp [copy_prop_inst, good_handlers]
  simpa [copy_prop] using (aux p empty_eq)

/- HOL4: not_created_subprogs P prog ⇒ not_created_subprogs P (copy_prop prog) -/
theorem copy_prop_not_created_subprogs (P : wordLang.prog → Prop) (prog : wordLang.prog) : not_created_subprogs P prog → not_created_subprogs P (copy_prop prog) := by
  intro hp
  have aux : ∀ (p : wordLang.prog) (cs : copy_state), not_created_subprogs P p → not_created_subprogs P (copy_prop_prog p cs).1 := by
    intro p cs
    fun_induction copy_prop_prog p cs <;> simp_all [copy_prop_prog, not_created_subprogs]
    case case4 i cs => cases i <;> simp [copy_prop_inst, not_created_subprogs]
  exact aux prog empty_eq hp

/- HOL4: ∀prog. extract_labels prog = extract_labels (three_to_two_reg_prog b prog) -/
theorem three_to_two_reg_prog_lab_pres : ∀ prog, extract_labels prog = extract_labels (three_to_two_reg_prog b prog) := by
  intro prog
  exact Aux.M13PartC.Cong.three_prog (Q := fun p => extract_labels prog = extract_labels p) b prog
    (fun fuel p h => h.trans (Aux.M13PartC.three_labels fuel p).symm) rfl

/- HOL4: ∀prog. not_created_subprogs P prog ⇒ not_created_subprogs P (three_to_two_reg_prog b prog) -/
theorem three_to_two_reg_prog_not_created_subprogs (P : wordLang.prog → Prop) (b : Prop) (prog : wordLang.prog) : not_created_subprogs P prog → not_created_subprogs P (three_to_two_reg_prog b prog) := by
  exact Aux.M13PartC.Cong.three_prog b prog (Aux.M13PartC.three_not_created P)

/- HOL4: ∀prog. b ⇒ every_inst two_reg_inst (three_to_two_reg_prog b prog) -/
theorem three_to_two_reg_prog_two_reg_inst : ∀ prog, b → every_inst two_reg_inst (three_to_two_reg_prog b prog) := by
  intro prog hb
  unfold three_to_two_reg_prog
  rw [if_pos hb]
  exact Aux.M13PartC.three_two_reg _ prog (Nat.le_refl _)

/- HOL4: ∀prog. wf_cutsets prog ⇒ wf_cutsets (three_to_two_reg_prog b prog) -/
theorem three_to_two_reg_prog_wf_cutsets : ∀ prog, wf_cutsets prog → wf_cutsets (three_to_two_reg_prog b prog) := by
  exact fun prog => Aux.M13PartC.Cong.three_prog b prog Aux.M13PartC.three_wf_cutsets

/- HOL4: ∀prog. pre_alloc_conventions prog ⇒ pre_alloc_conventions (three_to_two_reg_prog b prog) -/
theorem three_to_two_reg_prog_pre_alloc_conventions : ∀ prog, pre_alloc_conventions prog → pre_alloc_conventions (three_to_two_reg_prog b prog) := by
  exact fun prog h => ⟨Aux.M13PartC.Cong.three_prog b prog (Aux.M13PartC.three_stack_var _) h.1,
    Aux.M13PartC.Cong.three_prog b prog Aux.M13PartC.three_call_arg h.2⟩

/- HOL4: ∀prog. flat_exp_conventions prog ⇒ flat_exp_conventions (three_to_two_reg_prog b prog) -/
theorem three_to_two_reg_prog_flat_exp_conventions : ∀ prog, flat_exp_conventions prog → flat_exp_conventions (three_to_two_reg_prog b prog) := by
  exact fun prog => Aux.M13PartC.Cong.three_prog b prog Aux.M13PartC.three_flat_exp

/- HOL4: ∀prog. full_inst_ok_less c prog ⇒ full_inst_ok_less c (three_to_two_reg_prog b prog) -/
theorem three_to_two_reg_prog_full_inst_ok_less : ∀ prog, full_inst_ok_less c prog → full_inst_ok_less c (three_to_two_reg_prog b prog) := by
  exact fun prog => Aux.M13PartC.Cong.three_prog b prog (Aux.M13PartC.three_full_inst c)

/- HOL4: ∀ps. word_get_code_labels (three_to_two_reg_prog b ps) = word_get_code_labels ps -/
theorem word_get_code_labels_three_to_two_reg_prog (b : Prop) (p : wordLang.prog) : word_get_code_labels (three_to_two_reg_prog b p) = word_get_code_labels p := by
  unfold three_to_two_reg_prog
  split
  · exact Aux.M13PartC.three_code_labels _ p
  · rfl

/- HOL4: ∀ps. word_good_handlers n (three_to_two_reg_prog b ps) ⇔ word_good_handlers n ps -/
theorem word_good_handlers_three_to_two_reg_prog (n : Nat) (b : Prop) (p : wordLang.prog) : word_good_handlers n (three_to_two_reg_prog b p) ↔ word_good_handlers n p := by
  unfold three_to_two_reg_prog
  split
  · exact Aux.M13PartC.three_good_handlers n _ p
  · exact Iff.rfl

/- HOL4: ∀p. dest_Seq_Move p = SOME (x,y,z) ⇒ word_get_code_labels z = word_get_code_labels p -/
theorem word_get_code_labels_dest_Seq_Move (p z : wordLang.prog) (x : Nat) (y : List (Nat × Nat)) : dest_Seq_Move p = some (x,y,z) → word_get_code_labels z = word_get_code_labels p := by
  intro h
  cases p with
  | Move n l =>
      change some (n,l,.Skip) = some (x,y,z) at h
      cases Option.some.inj h
      rfl
  | Seq p q =>
      cases p with
      | Move n l =>
          change some (n,l,q) = some (x,y,z) at h
          cases Option.some.inj h
          funext k
          simp [get_code_labels, HOL.UNION, HOL.EMPTY]
      | _ => simp [dest_Seq_Move] at h
  | _ => simp [dest_Seq_Move] at h

/- HOL4: word_get_code_labels (SimpSeq p q) ⊆ word_get_code_labels p ∪ word_get_code_labels q -/
theorem word_get_code_labels_SimpSeq (p q : wordLang.prog) : HOL.SUBSET (word_get_code_labels (SimpSeq p q)) (HOL.UNION (word_get_code_labels p) (word_get_code_labels q)) := by
  unfold SimpSeq
  split
  · subst q
    intro x hx
    exact Or.inl hx
  · cases p <;> intro x hx
    case Move n l =>
      cases h : dest_Seq_Move q with
      | none =>
          simp only [h] at hx
          simp [get_code_labels, HOL.UNION, HOL.EMPTY] at hx ⊢
          exact hx
      | some z =>
          rcases z with ⟨n2,l2,rest⟩
          simp only [h] at hx
          by_cases hr : rest = .Skip
          · simp [hr, get_code_labels, HOL.UNION, HOL.EMPTY] at hx
          · simp [hr, get_code_labels, HOL.UNION, HOL.EMPTY] at hx
            have heq : get_code_labels rest = get_code_labels q := word_get_code_labels_dest_Seq_Move q rest n2 l2 h
            rw [heq] at hx
            simp [hr, get_code_labels, HOL.UNION, HOL.EMPTY] at hx ⊢
            exact hx
    all_goals simp [get_code_labels, HOL.UNION, HOL.EMPTY] at *
    all_goals assumption

/- HOL4: ∀ps qs. word_get_code_labels (Seq_assoc_right ps qs) ⊆ word_get_code_labels ps ∪ word_get_code_labels qs -/
theorem word_get_code_labels_Seq_assoc_right (ps qs : wordLang.prog) : HOL.SUBSET (word_get_code_labels (Seq_assoc_right ps qs)) (HOL.UNION (word_get_code_labels ps) (word_get_code_labels qs)) := by
  exact (Aux.M13PartC.cong_code_labels
    (HOL.UNION (word_get_code_labels ps) (word_get_code_labels qs))).assoc
      (fun _ h => Or.inl h) (fun _ h => Or.inr h)

/- HOL4: word_get_code_labels (remove_unreach ps) ⊆ word_get_code_labels ps -/
theorem word_get_code_labels_remove_unreach (ps : wordLang.prog) : HOL.SUBSET (word_get_code_labels (remove_unreach ps)) (word_get_code_labels ps) := by
  intro x hx
  have hh := (word_get_code_labels_Seq_assoc_right ps .Skip) x hx
  rcases hh with hh | hh
  · simpa [remove_unreach] using hh
  · simp [get_code_labels, HOL.EMPTY] at hh

/- HOL4: word_good_handlers n ps /\ word_good_handlers n qs ⇒ word_good_handlers n (SimpSeq ps qs) -/
theorem word_good_handlers_SimpSeq (n : Nat) (ps qs : wordLang.prog) : word_good_handlers n ps ∧ word_good_handlers n qs → word_good_handlers n (SimpSeq ps qs) := by
  intro h
  unfold SimpSeq
  split
  · subst qs
    exact h.1
  · cases ps <;> simp_all [good_handlers]
    case Move n l =>
      cases hh : dest_Seq_Move qs with
      | none => simp_all [good_handlers]
      | some z =>
        rcases z with ⟨n2,l2,rest⟩
        by_cases hr : rest = .Skip
        · simp [hr, good_handlers]
        · simp [hr, good_handlers]
          cases qs with
          | Move n l => simp_all [dest_Seq_Move, good_handlers]
          | Seq p q =>
            cases p with
            | Move n l => simp_all [dest_Seq_Move, good_handlers]
            | _ => simp_all [dest_Seq_Move, good_handlers]
          | _ => simp_all [dest_Seq_Move, good_handlers]

/- HOL4: word_good_handlers n ps /\ word_good_handlers n qs ⇒ word_good_handlers n (Seq_assoc_right ps qs) -/
theorem word_good_handlers_Seq_assoc_right (n : Nat) (ps qs : wordLang.prog) : word_good_handlers n ps ∧ word_good_handlers n qs → word_good_handlers n (Seq_assoc_right ps qs) := by
  intro hp
  have aux : ∀ (fuel : Nat) (p acc : wordLang.prog), word_good_handlers n p → word_good_handlers n acc → word_good_handlers n (Seq_assoc_right_fuel fuel p acc) := by
    intro fuel p acc
    fun_induction Seq_assoc_right_fuel fuel p acc <;> simp_all [Seq_assoc_right_fuel, good_handlers]
    case case4 fuel0 v n0 r q1 q2 acc ih2 ih1 =>
      intro h1 h2 ha
      apply word_good_handlers_SimpSeq
      constructor
      · simp [good_handlers, ih2 h1, ih1 h2]
      · exact ha
    case case5 fuel0 q acc ih1 =>
      intro hq ha
      apply word_good_handlers_SimpSeq
      constructor
      · simpa [good_handlers] using ih1 hq
      · exact ha
    case case7 fuel0 dest args handler acc x1 x2 q1 x3 x4 ih1 =>
      intro hc ha
      apply word_good_handlers_SimpSeq
      constructor
      · cases handler
        · simp [good_handlers] at hc ⊢
          exact ih1 _ hc
        · rename_i val
          simp [good_handlers] at hc ⊢
          exact ⟨ih1 _ hc.1, hc.2.1, ih1 _ hc.2.2⟩
      · exact ha
    case case8 fuel0 names body exits acc ih1 =>
      intro hq ha
      apply word_good_handlers_SimpSeq
      constructor
      · simpa [good_handlers] using ih1 hq
      · exact ha
    case case9 t p acc h0 h1 h2 h3 h4 h5 h6 =>
      intro hp ha
      apply word_good_handlers_SimpSeq
      exact ⟨by simpa [good_handlers] using hp, ha⟩
  simpa [Seq_assoc_right] using aux (sizeOf ps) ps qs hp.1 hp.2

/- HOL4: word_good_handlers n ps ⇒ word_good_handlers n (remove_unreach ps) -/
theorem word_good_handlers_remove_unreach (n : Nat) (ps : wordLang.prog) : word_good_handlers n ps → word_good_handlers n (remove_unreach ps) := by
  intro h
  have hs : word_good_handlers n (.Skip : wordLang.prog) := by simp [word_good_handlers, good_handlers]
  simpa [remove_unreach] using (word_good_handlers_Seq_assoc_right n ps .Skip ⟨h,hs⟩)

/- HOL4: not_created_subprogs P ps /\ not_created_subprogs P qs ⇒ not_created_subprogs P (SimpSeq ps qs) -/
theorem SimpSeq_not_created_subprogs (P : wordLang.prog → Prop) (ps qs : wordLang.prog) : not_created_subprogs P ps ∧ not_created_subprogs P qs → not_created_subprogs P (SimpSeq ps qs) := by
  intro h
  unfold SimpSeq
  split
  · subst qs
    exact h.1
  · cases ps <;> simp_all [not_created_subprogs]
    case Move n l =>
      cases hh : dest_Seq_Move qs with
      | none => simp_all [not_created_subprogs]
      | some z =>
        rcases z with ⟨n2,l2,rest⟩
        by_cases hr : rest = .Skip
        · simp [hr, not_created_subprogs]
        · simp [hr, not_created_subprogs]
          cases qs with
          | Move n l => simp_all [dest_Seq_Move, not_created_subprogs]
          | Seq p q =>
            cases p with
            | Move n l => simp_all [dest_Seq_Move, not_created_subprogs]
            | _ => simp_all [dest_Seq_Move, not_created_subprogs]
          | _ => simp_all [dest_Seq_Move, not_created_subprogs]

/- HOL4: not_created_subprogs P ps /\ not_created_subprogs P qs ⇒ not_created_subprogs P (Seq_assoc_right ps qs) -/
theorem Seq_assoc_right_not_created_subprogs (P : wordLang.prog → Prop) (ps qs : wordLang.prog) : not_created_subprogs P ps ∧ not_created_subprogs P qs → not_created_subprogs P (Seq_assoc_right ps qs) := by
  exact fun h => (Aux.M13PartC.cong_not_created P).assoc h.1 h.2

/- HOL4: not_created_subprogs P prog ⇒ not_created_subprogs P (remove_unreach prog) -/
theorem remove_unreach_not_created_subprogs (P : wordLang.prog → Prop) (prog : wordLang.prog) : not_created_subprogs P prog → not_created_subprogs P (remove_unreach prog) := by
  intro h
  have hs : not_created_subprogs P (.Skip : wordLang.prog) := by simp [not_created_subprogs]
  simpa [remove_unreach] using (Seq_assoc_right_not_created_subprogs P prog .Skip ⟨h,hs⟩)

/- HOL4: set (extract_labels (SimpSeq p1 p2)) ⊆  set (extract_labels (Seq p1 p2)) -/
theorem extract_labels_SimpSeq (p1 p2 : wordLang.prog) : HOL.SUBSET (HOL.LIST_TO_SET (extract_labels (SimpSeq p1 p2))) (HOL.LIST_TO_SET (extract_labels (Seq p1 p2))) := by
  unfold SimpSeq
  split
  · subst p2
    simp [extract_labels, HOL.LIST_TO_SET, HOL.SUBSET]
  · cases p1 <;> simp_all [extract_labels, HOL.LIST_TO_SET, HOL.SUBSET]
    case Move n l =>
      cases hh : dest_Seq_Move p2 with
      | none => simp_all [extract_labels, HOL.LIST_TO_SET, HOL.SUBSET]
      | some z =>
        rcases z with ⟨n2,l2,rest⟩
        by_cases hr : rest = .Skip
        · simp [hr, extract_labels, HOL.LIST_TO_SET, HOL.SUBSET]
        · simp [hr, extract_labels, HOL.LIST_TO_SET, HOL.SUBSET]
          cases p2 with
          | Move n l => simp_all [dest_Seq_Move, extract_labels, HOL.LIST_TO_SET, HOL.SUBSET]
          | Seq p q =>
            cases p with
            | Move n l => simp_all [dest_Seq_Move, extract_labels, HOL.LIST_TO_SET, HOL.SUBSET]
            | _ => simp_all [dest_Seq_Move, extract_labels, HOL.LIST_TO_SET, HOL.SUBSET]
          | _ => simp_all [dest_Seq_Move, extract_labels, HOL.LIST_TO_SET, HOL.SUBSET]

/- HOL4: ∀p1 p2. set (extract_labels (Seq_assoc_right p1 p2)) ⊆ set (extract_labels p1) ∪ set (extract_labels p2) -/
theorem extract_labels_Seq_assoc_right_lemma (p1 p2 : wordLang.prog) : HOL.SUBSET (HOL.LIST_TO_SET (extract_labels (Seq_assoc_right p1 p2))) (HOL.UNION (HOL.LIST_TO_SET (extract_labels p1)) (HOL.LIST_TO_SET (extract_labels p2))) := by
  intro x hx
  exact List.mem_append.1 ((Aux.M13PartC.labels_assoc p1 p2).subset hx)

/- HOL4: set (extract_labels (remove_unreach p)) ⊆ set (extract_labels p) -/
theorem extract_labels_remove_unreach (p : wordLang.prog) : HOL.SUBSET (HOL.LIST_TO_SET (extract_labels (remove_unreach p))) (HOL.LIST_TO_SET (extract_labels p)) := by
  intro x hx
  have hh := (extract_labels_Seq_assoc_right_lemma p .Skip) x hx
  rcases hh with hh | hh
  · simpa [remove_unreach] using hh
  · simp [extract_labels, HOL.LIST_TO_SET, HOL.EMPTY] at hh

/- HOL4: ∀p1 p2 x. MEM x (extract_labels (Seq_assoc_right p1 p2)) ⇒ MEM x (extract_labels p1) ∨ MEM x (extract_labels p2) -/
theorem MEM_extract_labels_Seq_assoc_right_lemma (p1 p2 : wordLang.prog) (x : Nat × Nat) : MEM x (extract_labels (Seq_assoc_right p1 p2)) → MEM x (extract_labels p1) ∨ MEM x (extract_labels p2) := by
  intro hx
  have hx' : x ∈ HOL.LIST_TO_SET (extract_labels (Seq_assoc_right p1 p2)) := by
    simpa [HOL.LIST_TO_SET] using hx
  have hsub := extract_labels_Seq_assoc_right_lemma p1 p2 x hx'
  rcases hsub with hsub | hsub
  · left
    simpa [HOL.LIST_TO_SET] using hsub
  · right
    simpa [HOL.LIST_TO_SET] using hsub

/- HOL4: ¬ MEM x (extract_labels p1) ∧ ¬ MEM x (extract_labels p2) ⇒ ¬ MEM x (extract_labels (Seq_assoc_right p1 p2)) -/
theorem helper (p1 p2 : wordLang.prog) (x : Nat × Nat) : ¬ MEM x (extract_labels p1) ∧ ¬ MEM x (extract_labels p2) → ¬ MEM x (extract_labels (Seq_assoc_right p1 p2)) := by
  intro h hm
  rcases MEM_extract_labels_Seq_assoc_right_lemma p1 p2 x hm with hm | hm
  · exact h.1 hm
  · exact h.2 hm

/- HOL4: ∀p1 p2. ALL_DISTINCT ((extract_labels p1) ++ (extract_labels p2)) ⇒ ALL_DISTINCT (extract_labels (Seq_assoc_right p1 p2)) -/
theorem ALL_DISTINCT_extract_labels_Seq_assoc_right_lemma (p1 p2 : wordLang.prog) : ALL_DISTINCT (extract_labels p1 ++ extract_labels p2) → ALL_DISTINCT (extract_labels (Seq_assoc_right p1 p2)) := by
  simp only [Aux.M12PartF.distinct_iff]
  exact fun h => h.sublist (Aux.M13PartC.labels_assoc p1 p2)

/- HOL4: ALL_DISTINCT (extract_labels p) ⇒ ALL_DISTINCT (extract_labels (remove_unreach p)) -/
theorem ALL_DISTINCT_extract_labels_remove_unreach (p : wordLang.prog) : ALL_DISTINCT (extract_labels p) → ALL_DISTINCT (extract_labels (remove_unreach p)) := by
  intro h
  apply ALL_DISTINCT_extract_labels_Seq_assoc_right_lemma p .Skip
  simpa [extract_labels] using h

/- HOL4: labels_rel (extract_labels q) (extract_labels (remove_unreach q)) -/
theorem labels_rel_remove_unreach : labels_rel (extract_labels q) (extract_labels (remove_unreach q)) := by
  unfold labels_rel
  constructor
  · exact ALL_DISTINCT_extract_labels_remove_unreach q
  · exact extract_labels_remove_unreach q

/- HOL4: ∀p1 p2. call_arg_convention p1 ∧ call_arg_convention p2 ⇒ call_arg_convention (Seq_assoc_right p1 p2) -/
theorem call_arg_convention_Seq_assoc_right_lemma (p1 p2 : wordLang.prog) : call_arg_convention p1 ∧ call_arg_convention p2 → call_arg_convention (Seq_assoc_right p1 p2) := by
  exact fun h => Aux.M13PartC.cong_call_arg.assoc h.1 h.2

/- HOL4: call_arg_convention p ⇒ call_arg_convention (remove_unreach p) -/
theorem call_arg_convention_remove_unreach (p : wordLang.prog) : call_arg_convention p → call_arg_convention (remove_unreach p) := by
  intro h
  have hs : call_arg_convention (.Skip : wordLang.prog) := by simp [call_arg_convention]
  simpa [remove_unreach] using (call_arg_convention_Seq_assoc_right_lemma p .Skip ⟨h,hs⟩)

/- HOL4: ∀p1 p2. every_stack_var is_stack_var p1 ∧ every_stack_var is_stack_var p2 ⇒ every_stack_var is_stack_var (Seq_assoc_right p1 p2) -/
theorem every_stack_var_is_stack_var_Seq_assoc_right_lemma (p1 p2 : wordLang.prog) : every_stack_var is_stack_var p1 ∧ every_stack_var is_stack_var p2 → every_stack_var is_stack_var (Seq_assoc_right p1 p2) := by
  exact fun h => (Aux.M13PartC.cong_stack_var is_stack_var).assoc h.1 h.2

/- HOL4: every_stack_var is_stack_var p ⇒ every_stack_var is_stack_var (remove_unreach p) -/
theorem every_stack_var_is_stack_var_remove_unreach (p : wordLang.prog) : every_stack_var is_stack_var p → every_stack_var is_stack_var (remove_unreach p) := by
  intro h
  have hs : every_stack_var is_stack_var (.Skip : wordLang.prog) := by simp [every_stack_var]
  simpa [remove_unreach] using (every_stack_var_is_stack_var_Seq_assoc_right_lemma p .Skip ⟨h,hs⟩)

/- HOL4: pre_alloc_conventions p ⇒ pre_alloc_conventions (remove_unreach p) -/
theorem pre_alloc_conventions_remove_unreach : pre_alloc_conventions p → pre_alloc_conventions (remove_unreach p) := by
  intro h
  exact ⟨every_stack_var_is_stack_var_remove_unreach p h.1, call_arg_convention_remove_unreach p h.2⟩

/- HOL4: ∀p1 p2. full_inst_ok_less ac p1 ∧ full_inst_ok_less ac p2 ⇒ full_inst_ok_less ac (Seq_assoc_right p1 p2) -/
theorem full_inst_ok_less_Seq_assoc_right_lemma (ac : asm.asm_config) (p1 p2 : wordLang.prog) : full_inst_ok_less ac p1 ∧ full_inst_ok_less ac p2 → full_inst_ok_less ac (Seq_assoc_right p1 p2) := by
  exact fun h => (Aux.M13PartC.cong_full_inst ac).assoc h.1 h.2

/- HOL4: full_inst_ok_less ac p ⇒ full_inst_ok_less ac (remove_unreach p) -/
theorem full_inst_ok_less_remove_unreach (ac : asm.asm_config) (p : wordLang.prog) : full_inst_ok_less ac p → full_inst_ok_less ac (remove_unreach p) := by
  intro h
  have hs : full_inst_ok_less ac (.Skip : wordLang.prog) := by simp [full_inst_ok_less]
  simpa [remove_unreach] using (full_inst_ok_less_Seq_assoc_right_lemma ac p .Skip ⟨h,hs⟩)

/- HOL4: wf_cutsets p1 ∧ wf_cutsets p2 ⇒ wf_cutsets (SimpSeq p1 p2) -/
theorem wf_cutsets_SimpSeq (p1 p2 : wordLang.prog) : wf_cutsets p1 ∧ wf_cutsets p2 → wf_cutsets (SimpSeq p1 p2) := by
  intro h
  unfold SimpSeq
  split
  · subst p2
    exact h.1
  · cases p1 <;> simp_all [wf_cutsets]
    case Move n l =>
      cases hh : dest_Seq_Move p2 with
      | none => simp_all [wf_cutsets]
      | some z =>
        rcases z with ⟨n2,l2,rest⟩
        by_cases hr : rest = .Skip
        · simp [hr, wf_cutsets]
        · simp [hr, wf_cutsets]
          cases p2 with
          | Move n l => simp_all [dest_Seq_Move, wf_cutsets]
          | Seq p q =>
            cases p with
            | Move n l => simp_all [dest_Seq_Move, wf_cutsets]
            | _ => simp_all [dest_Seq_Move, wf_cutsets]
          | _ => simp_all [dest_Seq_Move, wf_cutsets]

/- HOL4: ∀p1 p2. wf_cutsets p1 ∧ wf_cutsets p2 ⇒ wf_cutsets (Seq_assoc_right p1 p2) -/
theorem wf_cutsets_Seq_assoc_right_lemma (p1 p2 : wordLang.prog) : wf_cutsets p1 ∧ wf_cutsets p2 → wf_cutsets (Seq_assoc_right p1 p2) := by
  exact fun h => Aux.M13PartC.cong_wf_cutsets.assoc h.1 h.2

/- HOL4: wf_cutsets p ⇒ wf_cutsets (remove_unreach p) -/
theorem wf_cutsets_remove_unreach (p : wordLang.prog) : wf_cutsets p → wf_cutsets (remove_unreach p) := by
  intro h
  have hs : wf_cutsets (.Skip : wordLang.prog) := by simp [wf_cutsets]
  simpa [remove_unreach] using (wf_cutsets_Seq_assoc_right_lemma p .Skip ⟨h,hs⟩)

/- HOL4: every_inst P p1 ∧ every_inst P p2 ⇒ every_inst P (SimpSeq p1 p2) -/
theorem every_inst_SimpSeq (P : asm.inst → Prop) (p1 p2 : wordLang.prog) : every_inst P p1 ∧ every_inst P p2 → every_inst P (SimpSeq p1 p2) := by
  intro h
  unfold SimpSeq
  split
  · subst p2
    exact h.1
  · cases p1 <;> simp_all [every_inst]
    case Move n l =>
      cases hh : dest_Seq_Move p2 with
      | none => simp_all [every_inst]
      | some z =>
        rcases z with ⟨n2,l2,rest⟩
        by_cases hr : rest = .Skip
        · simp [hr, every_inst]
        · simp [hr, every_inst]
          cases p2 with
          | Move n l => simp_all [dest_Seq_Move, every_inst]
          | Seq p q =>
            cases p with
            | Move n l => simp_all [dest_Seq_Move, every_inst]
            | _ => simp_all [dest_Seq_Move, every_inst]
          | _ => simp_all [dest_Seq_Move, every_inst]

/- HOL4: ∀p1 p2. every_inst P p1 ∧ every_inst P p2 ⇒ every_inst P (Seq_assoc_right p1 p2) -/
theorem every_inst_Seq_assoc_right_lemma (P : asm.inst → Prop) (p1 p2 : wordLang.prog) : every_inst P p1 ∧ every_inst P p2 → every_inst P (Seq_assoc_right p1 p2) := by
  exact fun h => (Aux.M13PartC.cong_every_inst P).assoc h.1 h.2

/- HOL4: every_inst P p ⇒ every_inst P (remove_unreach p) -/
theorem every_inst_remove_unreach (P : asm.inst → Prop) (p : wordLang.prog) : every_inst P p → every_inst P (remove_unreach p) := by
  intro h
  have hs : every_inst P (.Skip : wordLang.prog) := by simp [every_inst]
  simpa [remove_unreach] using (every_inst_Seq_assoc_right_lemma P p .Skip ⟨h,hs⟩)

/- HOL4: flat_exp_conventions p1 ∧ flat_exp_conventions p2 ⇒ flat_exp_conventions (SimpSeq p1 p2) -/
theorem flat_exp_conventions_SimpSeq (p1 p2 : wordLang.prog) : flat_exp_conventions p1 ∧ flat_exp_conventions p2 → flat_exp_conventions (SimpSeq p1 p2) := by
  intro h
  unfold SimpSeq
  split
  · subst p2
    exact h.1
  · cases p1 <;> simp_all [flat_exp_conventions]
    case Move n l =>
      cases hh : dest_Seq_Move p2 with
      | none => simp_all [flat_exp_conventions]
      | some z =>
        rcases z with ⟨n2,l2,rest⟩
        by_cases hr : rest = .Skip
        · simp [hr, flat_exp_conventions]
        · simp [hr, flat_exp_conventions]
          cases p2 with
          | Move n l => simp_all [dest_Seq_Move, flat_exp_conventions]
          | Seq p q =>
            cases p with
            | Move n l => simp_all [dest_Seq_Move, flat_exp_conventions]
            | _ => simp_all [dest_Seq_Move, flat_exp_conventions]
          | _ => simp_all [dest_Seq_Move, flat_exp_conventions]

/- HOL4: ∀p1 p2. flat_exp_conventions p1 ∧ flat_exp_conventions p2 ⇒ flat_exp_conventions (Seq_assoc_right p1 p2) -/
theorem flat_exp_conventions_Seq_assoc_right_lemma (p1 p2 : wordLang.prog) : flat_exp_conventions p1 ∧ flat_exp_conventions p2 → flat_exp_conventions (Seq_assoc_right p1 p2) := by
  exact fun h => Aux.M13PartC.cong_flat_exp.assoc h.1 h.2

/- HOL4: flat_exp_conventions p ⇒ flat_exp_conventions (remove_unreach p) -/
theorem flat_exp_conventions_remove_unreach (p : wordLang.prog) : flat_exp_conventions p → flat_exp_conventions (remove_unreach p) := by
  intro h
  have hs : flat_exp_conventions (.Skip : wordLang.prog) := by simp [flat_exp_conventions]
  simpa [remove_unreach] using (flat_exp_conventions_Seq_assoc_right_lemma p .Skip ⟨h,hs⟩)

/- HOL4: ∀col prog. extract_labels prog = extract_labels (apply_colour col prog) -/
theorem apply_colour_lab_pres (col : Nat → Nat) (prog : wordLang.prog) : extract_labels prog = extract_labels (apply_colour col prog) := by
  exact (Aux.M13PartC.colour_labels col _ prog).symm

/- HOL4: extract_labels prog = extract_labels (word_alloc bits fc c alg k prog col_opt) -/
theorem word_alloc_lab_pres (bits fc : Nat) (c : asm.asm_config) (alg k : Nat) (prog : wordLang.prog) (col_opt : Option (HOL.num_map Nat)) :
  extract_labels prog = extract_labels (word_alloc bits fc c alg k prog col_opt) := by
  rcases Aux.M13PartC.word_alloc_cases bits fc c alg k prog col_opt with h | ⟨f, h⟩ <;> rw [h]
  exact apply_colour_lab_pres f prog

/- HOL4: ∀f prog. flat_exp_conventions prog ⇒ flat_exp_conventions (apply_colour f prog) -/
theorem word_alloc_flat_exp_conventions_lem (f : Nat → Nat) (prog : wordLang.prog) : flat_exp_conventions prog → flat_exp_conventions (apply_colour f prog) := by
  exact Aux.M13PartC.colour_flat_exp f _ prog

/- HOL4: ∀fc c alg k prog col_opt. flat_exp_conventions prog ⇒ flat_exp_conventions (word_alloc bits fc c alg k prog col_opt) -/
theorem word_alloc_flat_exp_conventions (bits fc : Nat) (c : asm.asm_config) (alg k : Nat) (prog : wordLang.prog) (col_opt : Option (HOL.num_map Nat)) : flat_exp_conventions prog → flat_exp_conventions (word_alloc bits fc c alg k prog col_opt) := by
  intro hp
  rcases Aux.M13PartC.word_alloc_cases bits fc c alg k prog col_opt with h | ⟨f, h⟩ <;> rw [h]
  · exact hp
  · exact word_alloc_flat_exp_conventions_lem f prog hp

/- HOL4: ∀f prog. every_inst two_reg_inst prog ⇒ every_inst two_reg_inst (apply_colour f prog) -/
theorem word_alloc_two_reg_inst_lem (f : Nat → Nat) (prog : wordLang.prog) : every_inst two_reg_inst prog → every_inst two_reg_inst (apply_colour f prog) := by
  exact Aux.M13PartC.colour_two_reg f _ prog

/- HOL4: ∀fc c alg k prog col_opt. every_inst two_reg_inst prog ⇒ every_inst two_reg_inst (word_alloc bits fc c alg k prog col_opt) -/
theorem word_alloc_two_reg_inst (bits fc : Nat) (c : asm.asm_config) (alg k : Nat) (prog : wordLang.prog) (col_opt : Option (HOL.num_map Nat)) : every_inst two_reg_inst prog → every_inst two_reg_inst (word_alloc bits fc c alg k prog col_opt) := by
  intro hp
  rcases Aux.M13PartC.word_alloc_cases bits fc c alg k prog col_opt with h | ⟨f, h⟩ <;> rw [h]
  · exact hp
  · exact word_alloc_two_reg_inst_lem f prog hp

/- HOL4: not_created_subprogs P prog ⇒ not_created_subprogs P (apply_colour f prog) -/
theorem apply_colour_not_created_subprogs (P : wordLang.prog → Prop) (f : Nat → Nat) (prog : wordLang.prog) : not_created_subprogs P prog → not_created_subprogs P (apply_colour f prog) := by
  exact (Aux.M13PartC.colour_not_created P f _ prog).2

/- HOL4: not_created_subprogs P prog ⇒ not_created_subprogs P (word_alloc bits n c a r prog cl) -/
theorem word_alloc_not_created_subprogs (P : wordLang.prog → Prop) (bits n : Nat) (c : asm.asm_config) (a r : Nat) (prog : wordLang.prog) (cl : Option (HOL.num_map Nat)) : not_created_subprogs P prog → not_created_subprogs P (word_alloc bits n c a r prog cl) := by
  intro hp
  rcases Aux.M13PartC.word_alloc_cases bits n c a r prog cl with h | ⟨f, h⟩ <;> rw [h]
  · exact hp
  · exact apply_colour_not_created_subprogs P f prog hp

/- HOL4: ∀col ps. word_get_code_labels (apply_colour col ps) = word_get_code_labels ps -/
theorem word_get_code_labels_apply_colour (col : Nat → Nat) (ps : wordLang.prog) : word_get_code_labels (apply_colour col ps) = word_get_code_labels ps := by
  exact Aux.M13PartC.colour_code_labels col _ ps

/- HOL4: ∀col ps. word_good_handlers n (apply_colour col ps) ⇔ word_good_handlers n ps -/
theorem word_good_handlers_apply_colour (n : Nat) (col : Nat → Nat) (ps : wordLang.prog) : word_good_handlers n (apply_colour col ps) ↔ word_good_handlers n ps := by
  have aux : ∀ fuel (p : wordLang.prog), word_good_handlers n (apply_colour_fuel fuel col p) ↔ word_good_handlers n p := by
    intro fuel p
    fun_induction apply_colour_fuel <;> try simp_all [apply_colour_fuel, good_handlers]
    case case8 fuel0 ret dest args h ret' h' ih1 =>
      rcases ret with _ | ⟨v, cuts, rh, l1, l2⟩ <;>
        rcases h with _ | ⟨hv, hp, hl1, hl2⟩ <;>
        simp [ret', h', good_handlers]
      all_goals try simp [ret', h', good_handlers, ih1]
  simpa [apply_colour] using aux (sizeOf ps) ps

/- HOL4: word_get_code_labels (word_alloc bits fc c alg k prog col_opt) = word_get_code_labels prog -/
theorem word_get_code_labels_word_alloc (bits fc : Nat) (c : asm.asm_config) (alg k : Nat) (prog : wordLang.prog) (col_opt : Option (HOL.num_map Nat)) : word_get_code_labels (word_alloc bits fc c alg k prog col_opt) = word_get_code_labels prog := by
  rcases Aux.M13PartC.word_alloc_cases bits fc c alg k prog col_opt with h | ⟨f, h⟩ <;> rw [h]
  exact word_get_code_labels_apply_colour f prog

/- HOL4: word_good_handlers n (word_alloc bits fc c alg k prog col_opt) ⇔ word_good_handlers n prog -/
theorem word_good_handlers_word_alloc (n bits fc : Nat) (c : asm.asm_config) (alg k : Nat) (prog : wordLang.prog) (col_opt : Option (HOL.num_map Nat)) : word_good_handlers n (word_alloc bits fc c alg k prog col_opt) ↔ word_good_handlers n prog := by
  rcases Aux.M13PartC.word_alloc_cases bits fc c alg k prog col_opt with h | ⟨f, h⟩ <;> rw [h]
  exact word_good_handlers_apply_colour n f prog

/- HOL4: ∀p c k. let comp = remove_must_terminate p in (flat_exp_conventions p ⇒ flat_exp_conventions comp) ∧ (full_inst_ok_less c p ⇒ full_inst_ok_less c comp) ∧ (post_alloc_conventions bits k p ⇒ post_alloc_conventions bits k comp) ∧ (every_inst P p ⇒ every_inst P comp) ∧ (extract_labels p = extract_labels comp) -/
theorem remove_must_terminate_conventions (bits : Nat) (P : asm.inst → Prop) (p : wordLang.prog) (c : asm.asm_config) (k : Nat) :
  let comp := remove_must_terminate p
  (flat_exp_conventions p → flat_exp_conventions comp) ∧
  (full_inst_ok_less c p → full_inst_ok_less c comp) ∧
  (post_alloc_conventions bits k p → post_alloc_conventions bits k comp) ∧
  (every_inst P p → every_inst P comp) ∧
  extract_labels p = extract_labels comp := by
  intro comp
  exact ⟨(Aux.M13PartC.remove_flat_exp _ p).2, (Aux.M13PartC.remove_full_inst c _ p).2,
    fun h => ⟨(Aux.M13PartC.remove_every_var bits _ _ p).2 h.1,
      (Aux.M13PartC.remove_stack_var _ _ p).2 h.2.1, (Aux.M13PartC.remove_call_arg _ p).2 h.2.2⟩,
    (Aux.M13PartC.remove_every_inst P _ p).2, (Aux.M13PartC.remove_labels _ p).symm⟩

/- HOL4: ∀ps. word_get_code_labels (remove_must_terminate ps) = word_get_code_labels ps -/
theorem word_get_code_labels_remove_must_terminate (ps : wordLang.prog) : word_get_code_labels (remove_must_terminate ps) = word_get_code_labels ps := by
  exact Aux.M13PartC.remove_code_labels _ ps

/- HOL4: ∀ps. word_good_handlers n (remove_must_terminate ps) ⇔ word_good_handlers n ps -/
theorem word_good_handlers_remove_must_terminate (n : Nat) (ps : wordLang.prog) : word_good_handlers n (remove_must_terminate ps) ↔ word_good_handlers n ps := by
  have aux : ∀ fuel (p : wordLang.prog), word_good_handlers n (remove_must_terminate_fuel fuel p) ↔ word_good_handlers n p := by
    intro fuel p
    fun_induction remove_must_terminate_fuel <;> try simp_all [remove_must_terminate_fuel, good_handlers]
    case case5 fuel0 ret dest args h ret' h' ih1 =>
      rcases ret with _ | ⟨v, cuts, rh, l1, l2⟩ <;>
        rcases h with _ | ⟨hv, hp, hl1, hl2⟩ <;>
        simp [good_handlers]
      all_goals try simp [ret', h', good_handlers, ih1]
  simpa [remove_must_terminate] using aux (sizeOf ps) ps

/- HOL4: not_created_subprogs P (FST (SND (SND (FST prog_opt)))) ==> not_created_subprogs P (FST (SND (SND (compile_single bits two_reg_arith reg_count alg c prog_opt)))) -/
theorem compile_single_not_created_subprogs {α : Type} (P : wordLang.prog → Prop) (prog_opt : (Nat × Nat × wordLang.prog × α) × Option (HOL.num_map Nat)) (bits : Nat) (two_reg_arith : Prop) (reg_count alg : Nat) (c : asm.asm_config) :
  not_created_subprogs P prog_opt.1.2.2.1 →
  not_created_subprogs P ((compile_single bits two_reg_arith reg_count alg c prog_opt).2.2.1) := by
  intro h
  unfold compile_single
  dsimp only
  apply word_alloc_not_created_subprogs
  apply remove_dead_prog_not_created_subprogs
  apply remove_unreach_not_created_subprogs
  apply three_to_two_reg_prog_not_created_subprogs
  apply copy_prop_not_created_subprogs
  apply word_common_subexp_elim_not_created_subprogs
  apply remove_dead_prog_not_created_subprogs
  apply full_ssa_cc_trans_not_created_subprogs
  apply inst_select_not_created_subprogs
  apply compile_exp_not_created_subprogs
  exact h

/- HOL4: ∀oracles. LENGTH progs = LENGTH oracles ⇒ EVERY (λ(n,m,pp,md). word_good_handlers n pp) progs ⇒ EVERY (λ(n,m,pp,md). word_good_handlers n pp) (MAP (full_compile_single bits tra reg_count1 ralg asm_c) (ZIP (progs,oracles))) -/
theorem word_good_handlers_word_to_word_incr_helper {α : Type} (progs : List (Nat × Nat × wordLang.prog × α)) (oracles : List (Option (HOL.num_map Nat))) (bits : Nat) (tra : Prop) (reg_count1 ralg : Nat) (asm_c : asm.asm_config) : progs.length = oracles.length → EVERY (fun t => word_good_handlers t.1 t.2.2.1) progs → EVERY (fun t => word_good_handlers t.1 t.2.2.1) (MAP (full_compile_single bits tra reg_count1 ralg asm_c) (List.zip progs oracles)) := by
  intro hlen hp
  induction progs generalizing oracles with
  | nil => simp [EVERY]
  | cons t ts ih =>
      cases oracles with
      | nil => simp at hlen
      | cons o os =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simp only [List.zip_cons_cons, MAP, List.map_cons, EVERY] at hp ⊢
          constructor
          · dsimp [full_compile_single, compile_single]
            rw [word_good_handlers_remove_must_terminate,
              word_good_handlers_word_alloc, word_good_handlers_remove_dead_prog]
            apply word_good_handlers_remove_unreach
            rw [word_good_handlers_three_to_two_reg_prog,
              word_good_handlers_copy_prop,
              word_good_handlers_word_common_subexp_elim,
              word_good_handlers_remove_dead_prog,
              word_good_handlers_full_ssa_cc_trans,
              word_good_handlers_inst_select]
            apply word_good_handlers_word_simp
            exact hp.1
          · exact ih os hlen hp.2

/- HOL4: EVERY (λ(n,m,pp,md). word_good_handlers n pp) progs ⇒ EVERY (λ(n,m,pp,md). word_good_handlers n pp) (MAP (\p. full_compile_single bits tra reg_count1 ralg asm_c (p, NONE)) progs) -/
theorem word_good_handlers_word_to_word_incr {α : Type} (progs : List (Nat × Nat × wordLang.prog × α)) (bits : Nat) (tra : Prop) (reg_count1 ralg : Nat) (asm_c : asm.asm_config) :
  EVERY (fun t => word_good_handlers t.1 t.2.2.1) progs →
  EVERY (fun t => word_good_handlers t.1 t.2.2.1)
    (MAP (fun p => full_compile_single bits tra reg_count1 ralg asm_c (p, none)) progs) := by
  intro hp
  have hz : List.zip progs (List.replicate progs.length (none : Option (HOL.num_map Nat))) =
      progs.map (fun p => (p, (none : Option (HOL.num_map Nat)))) := by
    induction progs with
    | nil => simp
    | cons p ps ih =>
        simp only [List.length_cons]
        rw [List.replicate_succ]
        have hps : EVERY (fun t => word_good_handlers t.1 t.2.2.1) ps := by
          exact hp.2
        simp [ih hps]
  have h := word_good_handlers_word_to_word_incr_helper progs (List.replicate progs.length none)
    bits tra reg_count1 ralg asm_c (by simp) hp
  rw [hz] at h
  simpa using h

/- HOL4: EVERY (λ(n,m,pp,md). word_good_handlers n pp) progs ⇒ EVERY (λ(n,m,pp,md). word_good_handlers n pp) (SND (compile wc ac progs)) -/
theorem word_good_handlers_word_to_word {α : Type} (progs : List (Nat × Nat × wordLang.prog × α)) (wc : word_to_word.config) (ac : asm.asm_config) :
  EVERY (fun t => word_good_handlers t.1 t.2.2.1) progs →
  EVERY (fun t => word_good_handlers t.1 t.2.2.1) ((compile wc ac progs).2) := by
  intro hp
  unfold compile
  generalize ho : next_n_oracle progs.length wc.col_oracle = pair
  rcases pair with ⟨os,col⟩
  dsimp only
  have hlen := Aux.M12PartH.next_oracle_length progs.length wc.col_oracle
  rw [ho] at hlen
  exact word_good_handlers_word_to_word_incr_helper progs os (asm.isa_bits ac)
    ac.two_reg_arith (ac.reg_count - (5 + ac.avoid_regs.length)) wc.reg_alg ac hlen.symm hp

/- HOL4: ∀oracles. LENGTH progs = LENGTH oracles ⇒ word_good_code_labels progs elabs ⇒ word_good_code_labels (MAP (full_compile_single bits tra reg_count1 ralg asm_c) (ZIP (progs,oracles))) elabs -/
theorem word_good_code_labels_word_to_word_incr_helper {α : Type} (progs : List (Nat × Nat × wordLang.prog × α)) (oracles : List (Option (HOL.num_map Nat))) (elabs : HOL.set Nat) (bits : Nat) (tra : Prop) (reg_count1 ralg : Nat) (asm_c : asm.asm_config) : progs.length = oracles.length → word_good_code_labels progs elabs → word_good_code_labels (MAP (full_compile_single bits tra reg_count1 ralg asm_c) (List.zip progs oracles)) elabs := by
  rintro hlen ⟨hh, hl⟩
  refine ⟨word_good_handlers_word_to_word_incr_helper progs oracles bits tra reg_count1 ralg asm_c
    hlen hh, ?_⟩
  have one : ∀ q : (Nat × Nat × wordLang.prog × α) × Option (HOL.num_map Nat),
      ∀ x, word_get_code_labels (full_compile_single bits tra reg_count1 ralg asm_c q).2.2.1 x →
        word_get_code_labels q.1.2.2.1 x := by
    rintro ⟨⟨n,a,p,md⟩,o⟩ x hx
    dsimp only [full_compile_single, compile_single] at hx ⊢
    rw [word_get_code_labels_remove_must_terminate, word_get_code_labels_word_alloc] at hx
    replace hx := word_get_code_labels_remove_unreach _ x
      (word_get_code_labels_remove_dead_prog _ _ x hx)
    rw [word_get_code_labels_three_to_two_reg_prog, word_get_code_labels_copy_prop] at hx
    replace hx := word_get_code_labels_remove_dead_prog _ _ x
      (word_get_code_labels_word_common_subexp_elim _ x hx)
    rw [word_get_code_labels_full_ssa_cc_trans, word_get_code_labels_inst_select] at hx
    exact word_get_code_labels_word_simp _ _ x hx
  have hfst : ((List.zip progs oracles).map (full_compile_single bits tra reg_count1 ralg asm_c)).map
      (fun t => t.1) = progs.map (fun t => t.1) := by
    have hc : ((fun t : Nat × Nat × wordLang.prog × α => t.1) ∘
        full_compile_single bits tra reg_count1 ralg asm_c) = (fun t => t.1) ∘ Prod.fst := rfl
    rw [List.map_map, hc, ← List.map_map, List.map_fst_zip (by omega)]
  rintro x ⟨s, hs, hx⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
  obtain ⟨⟨t', o⟩, hq, rfl⟩ := List.mem_map.1 ht
  have h := hl x ⟨_, List.mem_map.2 ⟨t', (List.of_mem_zip hq).1, rfl⟩, one _ x hx⟩
  rw [← hfst] at h
  exact h

/- HOL4: word_good_code_labels progs elabs ⇒ word_good_code_labels (MAP (\p. full_compile_single bits tra reg_count1 ralg asm_c (p, NONE)) progs) elabs -/
theorem word_good_code_labels_word_to_word_incr {α : Type} (progs : List (Nat × Nat × wordLang.prog × α)) (elabs : HOL.set Nat) (bits : Nat) (tra : Prop) (reg_count1 ralg : Nat) (asm_c : asm.asm_config) :
  word_good_code_labels progs elabs →
  word_good_code_labels (MAP (fun p => full_compile_single bits tra reg_count1 ralg asm_c (p, none)) progs) elabs := by
  intro hp
  have hz : ∀ ps : List (Nat × Nat × wordLang.prog × α),
      List.zip ps (List.replicate ps.length (none : Option (HOL.num_map Nat))) =
        ps.map (fun p => (p, none)) := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p ps ih => simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, ih,
        List.map_cons]
  have h := word_good_code_labels_word_to_word_incr_helper progs
    (List.replicate progs.length none) elabs bits tra reg_count1 ralg asm_c (by simp) hp
  rw [hz, MAP, List.map_map] at h
  exact h

/- HOL4: word_good_code_labels progs elabs ⇒ word_good_code_labels (SND (compile wc ac progs)) elabs -/
theorem word_good_code_labels_word_to_word {α : Type} (progs : List (Nat × Nat × wordLang.prog × α)) (elabs : HOL.set Nat) (wc : word_to_word.config) (ac : asm.asm_config) :
  word_good_code_labels progs elabs → word_good_code_labels ((compile wc ac progs).2) elabs := by
  intro hp
  unfold compile
  generalize ho : next_n_oracle progs.length wc.col_oracle = pair
  rcases pair with ⟨os,col⟩
  dsimp only
  have hlen := Aux.M12PartH.next_oracle_length progs.length wc.col_oracle
  rw [ho] at hlen
  exact word_good_code_labels_word_to_word_incr_helper progs os elabs (asm.isa_bits ac)
    ac.two_reg_arith (ac.reg_count - (5 + ac.avoid_regs.length)) wc.reg_alg ac hlen.symm hp
