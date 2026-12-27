import CakeML.Compiler.Backend.Semantics.StackProps
import CakeML.Compiler.Backend.StackNames
import CakeML.Prelude.M16Library

noncomputable section
namespace Aux.M20PartP
open Classical HOL stackLang stackSem stack_names misc
open backend_common (metadata)
open wordSem (word_loc)

theorem codeLookup (f : spt Nat) (code : spt (prog × metadata)) (n : Nat) :
    sptree.lookup n (sptree.fromAList (compile f (sptree.toAList code))) =
      (sptree.lookup n code).map (fun v => (comp f v.1, v.2)) := by
  rw [Aux.lookup_fromAList, ← Aux.M12PartC.alookup_toAList code n]
  unfold compile
  generalize sptree.toAList code = l
  induction l with
  | nil => simp [ALOOKUP]
  | cons a l ih =>
    rcases a with ⟨k,v⟩
    by_cases e : k = n <;> simp [ALOOKUP, e, ih, prog_comp]

@[simp] theorem lookupProgMap (f : spt Nat) (l : List (Nat × prog × metadata)) (n : Nat) :
    ALOOKUP (List.map (prog_comp f) l) n =
      (ALOOKUP l n).map (fun v => (comp f v.1, v.2)) := by
  induction l with
  | nil => simp [ALOOKUP]
  | cons a l ih =>
    rcases a with ⟨k,v⟩
    by_cases e : k = n <;> simp [ALOOKUP, e, ih, prog_comp]

@[simp] theorem mapCodeOption (f : spt Nat) (v : Option (prog × metadata)) :
    OPTION_MAP (PAIR_MAP (comp f) I) v = v.map (fun x => (comp f x.1, x.2)) := rfl

@[simp] theorem mapCodeIf (f : spt Nat) (p : Prop) [Decidable p] (u v : Option (prog × metadata)) :
    (if p then u else v).map (fun x => (comp f x.1, x.2)) =
    if p then u.map (fun x => (comp f x.1, x.2)) else v.map (fun x => (comp f x.1, x.2)) := by
  split <;> rfl

end Aux.M20PartP
