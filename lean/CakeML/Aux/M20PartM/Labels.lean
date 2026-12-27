import CakeML.Aux.M20PartM.Lines

noncomputable section
namespace Aux.M20PartM
open Classical HOL stackProps stack_to_lab labProps
open labLang hiding prog
open misc (append app_list)
open stackLang (prog)
open backend_common (metadata)
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false


def refs (x : Nat × Nat) (ls : List line) :=
  BIGUNION (IMAGE line_get_labels (LIST_TO_SET ls)) x

def defs (n : Nat) (x : Nat × Nat) (ls : List line) :=
  IMAGE (fun k => (n,k)) (BIGUNION (IMAGE line_get_code_labels (LIST_TO_SET ls))) x

theorem occurrences {α β : Type} (f : α → β → Prop) (xs : List α) (x : β) :
    BIGUNION (IMAGE f (LIST_TO_SET xs)) x ↔ ∃ y ∈ xs, f y x := by
  constructor
  · rintro ⟨_,⟨y,rfl,h⟩,hy⟩
    exact ⟨y,h,hy⟩
  · rintro ⟨y,h,hy⟩
    exact ⟨_,⟨y,rfl,h⟩,hy⟩

theorem defsOcc (n : Nat) (x : Nat × Nat) (ls : List line) :
    defs n x ls ↔ x.1 = n ∧ ∃ y ∈ ls, line_get_code_labels y x.2 := by
  constructor
  · rintro ⟨k,rfl,h⟩
    exact ⟨rfl,(occurrences _ _ _).mp h⟩
  · rintro ⟨e,h⟩
    exact ⟨x.2, Prod.ext e rfl,(occurrences _ _ _).mpr h⟩

theorem refsApp (x : Nat × Nat) (l r : List line) :
    refs x (l ++ r) ↔ refs x l ∨ refs x r := by
  simp [refs, occurrences, or_and_right, exists_or]

theorem defsApp (n : Nat) (x : Nat × Nat) (l r : List line) :
    defs n x (l ++ r) ↔ defs n x l ∨ defs n x r := by
  simp [defsOcc, or_and_right, exists_or, and_or_left]

theorem refsCons (x : Nat × Nat) (a : line) (l : List line) :
    refs x (a :: l) ↔ line_get_labels a x ∨ refs x l := by
  simp [refs, occurrences]

theorem defsCons (n : Nat) (x : Nat × Nat) (a : line) (l : List line) :
    defs n x (a :: l) ↔ (x.1 = n ∧ line_get_code_labels a x.2) ∨ defs n x l := by
  simp [defsOcc, and_or_left]

theorem defsNil (n : Nat) (x : Nat × Nat) : ¬defs n x [] := by simp [defsOcc]
theorem refsNil (x : Nat × Nat) : ¬refs x [] := by simp [refs, occurrences]

theorem findMem (k : Nat) (xs : List Nat) : find_lab k xs = 0 ∨ find_lab k xs ∈ xs := by
  induction xs generalizing k with
  | nil => cases k <;> exact .inl rfl
  | cons x xs ih =>
    cases k with
    | zero => exact .inr (.head _)
    | succ k =>
      rcases ih k with h | h
      · exact .inl h
      · exact .inr (.tail _ h)

def used (loose : Prop) : prog → Nat × Nat → Prop
  | .Seq p q | .If _ _ _ p q => UNION (used loose p) (used loose q)
  | .Loop p => used loose p
  | .JumpLower _ _ l => INSERT (l,0) EMPTY
  | .RawCall l => INSERT (l,1) EMPTY
  | .LocValue _ i j => INSERT (i,j) EMPTY
  | .Call ret dest exc => UNION
      (match dest with | .inl i => INSERT (i,0) EMPTY | .inr _ => EMPTY)
      (match ret with
       | none => EMPTY
       | some (p,_,i,j) => UNION (fun x => loose ∧ x = (i,j))
           (UNION (used loose p) (match exc with
             | none => EMPTY
             | some (q,_,_) => used loose q)))
  | _ => EMPTY

theorem usedStrict (p : prog) (x : Nat × Nat) :
    used False p x → stackProps.get_code_labels p x := by
  induction p using progInd
  all_goals try cases ‹Nat ⊕ Nat›
  all_goals simp [used, stackProps.get_code_labels, UNION, INSERT, EMPTY] <;> grind only

theorem bound (x : Nat × Nat) (n : Nat) (loose t : Prop) (p : prog) (m : Nat) (cs bs : List Nat) :
    let ls := append (flatten t p n m cs bs).1
    (loose ∨ EVERY (sec_label_ok n) ls) → refs x ls →
    x = (n,0) ∨ (x.1 = n ∧ (x.2 ∈ cs ∨ x.2 ∈ bs)) ∨ defs n x ls ∨ used loose p x := by
  induction p using progInd generalizing t m cs bs
  case cBreak k => have h := findMem k bs; simp [flatten, appList, refsCons, refsNil,
    line_get_labels, labs_of, INSERT, EMPTY]; grind only
  case cContinue k => have h := findMem k cs; simp [flatten, appList, refsCons, refsNil,
    line_get_labels, labs_of, INSERT, EMPTY]; grind only
  case' cSeq p q i j | cIf _ _ _ p q i j | Handle p _ _ _ _ q _ _ i j =>
    specialize i False m cs bs
    specialize j False (flatten False p n m cs bs).2.2 cs bs
  case' cLoop p i =>
    specialize i False (m+2) (m::cs) ((m+1)::bs)
  case' Ret p _ _ _ _ i =>
    specialize i False m cs bs
  all_goals
    first | cases ‹Nat ⊕ Nat› | skip
    all_goals
      simp only [flatten]
      repeat' split
      all_goals
        simp only [app, appList, refsApp, refsCons, refsNil, defsApp, defsCons, defsNil,
          everyApp, EVERY, sec_label_ok, line_get_labels, line_get_code_labels, labs_of,
          compile_jump, used, UNION, INSERT, EMPTY, List.mem_cons, and_true, true_and,
          or_false, false_or, false_and, and_false] at *
        <;> grind only

theorem handlerIf (k n l : Nat) (x : Nat × Nat) :
    (if k = n then INSERT (k,l) EMPTY else EMPTY) x ↔ k = n ∧ x = (k,l) := by
  split <;> simp_all [INSERT, EMPTY]

theorem handlers (x : Nat × Nat) (n : Nat) (t : Prop) (p : prog) (m : Nat) (cs bs : List Nat) :
    stack_get_handler_labels n p x → defs n x (append (flatten t p n m cs bs).1) := by
  induction p using progInd generalizing t m cs bs
  case' cSeq p q i j | cIf _ _ _ p q i j | Handle p _ _ _ _ q _ _ i j =>
    specialize i False m cs bs
    specialize j False (flatten False p n m cs bs).2.2 cs bs
  case' cLoop p i =>
    specialize i False (m+2) (m::cs) ((m+1)::bs)
  case' Ret p _ _ _ _ i =>
    specialize i False m cs bs
  all_goals
    first | cases ‹Nat ⊕ Nat› | skip
    all_goals
      simp only [flatten]
      repeat' split
      all_goals
        simp only [app, appList, defsApp, defsCons, defsNil, line_get_code_labels, compile_jump,
          stack_get_handler_labels, handlerIf, UNION, INSERT, EMPTY, or_false, false_or, and_false] at *
        <;> (have hh : ¬stack_get_handler_labels n .Skip x := by simp [stack_get_handler_labels, EMPTY]
             grind only)

theorem entryOne (n : Nat) (p : prog) (md : metadata) :
    sec_get_code_labels (prog_to_section (n,p,md)) (n,1) := by
  simp only [prog_to_section, sec_get_code_labels, app, appList]
  right
  apply (defsOcc _ _ _).mpr
  refine ⟨rfl, Label n 1 0, ?_, Or.inl rfl⟩
  by_cases h : is_Seq p
  · cases p <;> simp [is_Seq] at h
    simp [flatten, app, appList, line_get_code_labels, INSERT]
  · simp [h, line_get_code_labels, INSERT]

end Aux.M20PartM
