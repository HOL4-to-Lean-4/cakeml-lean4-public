import CakeML.Prelude.Words
import CakeML.Prelude.Ieee
import CakeML.Prelude.Cv
import CakeML.Prelude.PredSet
import CakeML.Misc.Misc
import CakeML.Translator.MlTranslator
import CakeML.Translator.StdPrelude
/-! Library parts of HOL4 that milestone 16 needs and that earlier milestones did not use. Written by hand. -/
noncomputable section
open Classical
namespace HOL

instance : Nonempty rounding := ⟨.roundTiesToEven⟩
instance : Nonempty float_compare_t := ⟨.LT⟩
instance : Nonempty flags := ⟨clear_flags⟩

/- HOL4: fcp$FCP ($FCP): `FCP i. f i` is the array whose element i is `f i` for i < dimindex(:'b). Here for arrays of truth values,
   which are the words. -/
def FCP {α : Type} (f : Nat → Prop) : word α := (BitVec.iunfoldr (fun (i : Fin (dimindex α)) (_ : Unit) => ((), decide (f i))) ()).2

/- HOL4: fcp$FCP_BETA: ∀i. i < dimindex (:β) ⇒ $FCP g ' i = g i -/
theorem FCP_BETA {α : Type} (g : Nat → Prop) (i : Nat) (h : i < dimindex α) : fcp_index (FCP g : word α) i = g i := by
  have := (BitVec.iunfoldr_getLsbD (w := dimindex α) (f := fun i (_ : Unit) => ((), decide (g i))) (fun _ => ()) ⟨i, h⟩ (fun _ => rfl))
  simp only [fcp_index, FCP, h, if_true]
  simpa using congrArg (· = true) this


/-! ### Termination of recursion through lists -/

theorem prod_sizeOf {α β : Type} [SizeOf α] [SizeOf β] (p : α × β) : sizeOf p = 1 + sizeOf p.1 + sizeOf p.2 := by cases p; rfl

/-- an element of a list, and the parts of a tuple in a list, are smaller than the list -/
theorem mem_sizeOf {α : Type} [SizeOf α] {l : List α} {x : α} (h : x ∈ l) : sizeOf x < sizeOf l := List.sizeOf_lt_of_mem h
theorem mem_sizeOf_pair {α β : Type} [SizeOf α] [SizeOf β] {l : List (α × β)} {x : α × β} (h : x ∈ l) :
    sizeOf x.1 < sizeOf l ∧ sizeOf x.2 < sizeOf l := by
  have := mem_sizeOf h; have := prod_sizeOf x; omega
theorem mem_sizeOf_triple {α β γ : Type} [SizeOf α] [SizeOf β] [SizeOf γ] {l : List (α × β × γ)} {x : α × β × γ} (h : x ∈ l) :
    sizeOf x.2.1 < sizeOf l ∧ sizeOf x.2.2 < sizeOf l := by
  have := mem_sizeOf h; have := prod_sizeOf x; have := prod_sizeOf x.2; omega

@[wf_preprocess] theorem list_size_wfParam {α : Type} {xs : List α} {f : α → Nat} :
    list_size f (wfParam xs) = list_size f xs.attach.unattach := by simp [wfParam]
@[wf_preprocess] theorem list_size_unattach {α : Type} {Q : α → Prop} {xs : List (Subtype Q)} {f : α → Nat} :
    list_size f xs.unattach = list_size (fun ⟨x, h⟩ => binderNameHint x f <| binderNameHint h () <| f (wfParam x)) xs := by
  simp only [wfParam, binderNameHint]
  induction xs with
  | nil => rfl
  | cons a l ih => simp [list_size, ih]

theorem EVERY_forall {α : Type} {P : α → Prop} {l : List α} : EVERY P l ↔ ∀ x, x ∈ l → P x := by
  induction l with
  | nil => simp [EVERY]
  | cons a l ih => simp [EVERY, ih]
@[wf_preprocess] theorem EVERY_map {α β : Type} {xs : List α} {f : α → β} {P : β → Prop} :
    EVERY P (List.map f xs) = EVERY (fun x => P (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons a l ih => simp [EVERY, ih]
@[wf_preprocess] theorem EXISTS_map {α β : Type} {xs : List α} {f : α → β} {P : β → Prop} :
    EXISTS P (List.map f xs) = EXISTS (fun x => P (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons a l ih => simp [EXISTS, ih]

theorem drop_sizeOf {α : Type} [SizeOf α] (n : Nat) (l : List α) : sizeOf (List.drop n l) ≤ sizeOf l := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih => cases n with
    | zero => simp
    | succ n => have := ih n; simp; omega
theorem mem_toList_sizeOf {α : Type} [SizeOf α] {o : Option α} {x : α} (h : x ∈ o.toList) : sizeOf x < sizeOf o := by
  cases o <;> simp at h; subst h; simp
@[wf_preprocess] theorem TL_wfParam {α : Type} {xs : List α} : TL (wfParam xs) = wfParam (TL xs) := rfl
theorem mem_TL {α : Type} {xs : List α} {x : α} (h : x ∈ TL xs) : x ∈ xs := by
  cases xs with
  | nil => simp [TL] at h
  | cons a l => exact List.mem_cons_of_mem _ h

theorem dimindex_ne_zero (α : Type) : ¬dimindex α = 0 := by unfold dimindex; split <;> omega
theorem w2n_pred_lt {α : Type} (n : word α) (h : ¬n = n2w 0) : w2n (word_sub n (n2w 1)) < w2n n := by
  have hd := dimindex_ne_zero α
  have hn : 0 < n.toNat := by
    rcases Nat.eq_zero_or_pos n.toNat with h0 | h0
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa [n2w] using h0)) h
    · exact h0
  have h1 : 1 < 2 ^ dimindex α := Nat.one_lt_two_pow (by omega)
  simp [w2n, word_sub, n2w, BitVec.toNat_sub]
  have := n.isLt
  rw [Nat.mod_eq_of_lt h1, show 2 ^ dimindex α - 1 + n.toNat = (n.toNat - 1) + 2 ^ dimindex α by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]
  omega
theorem w2n_lsr_lt {α : Type} (w : word α) (h : ¬w = n2w 0) : w2n (word_lsr w 1) < w2n w := by
  have hn : 0 < w.toNat := by
    rcases Nat.eq_zero_or_pos w.toNat with h0 | h0
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa [n2w] using h0)) h
    · exact h0
  simp [w2n, word_lsr, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

@[wf_preprocess] theorem cv_if_wf (c x y : cv) : cv_if c x y = if c2b c then x else y := rfl
theorem cv_snd_lt {v : cv} (h : c2b (cv_ispair v)) : sizeOf (cv_snd v) < sizeOf v := by
  cases v with
  | Num n => simp [cv_ispair, c2b] at h
  | Pair a b => simp [cv_snd]; omega

/-! The relations between HOL4 values and CakeML values recurse through lists and pairs. -/
@[wf_preprocess] theorem LIST_TYPE_wfParam {α : Type} {xs : List α} {f : α → semanticPrimitives.v → Prop} :
    ml_translator.LIST_TYPE f (wfParam xs) = ml_translator.LIST_TYPE f xs.attach.unattach := by simp [wfParam]
@[wf_preprocess] theorem LIST_TYPE_unattach {α : Type} {Q : α → Prop} {xs : List (Subtype Q)} {f : α → semanticPrimitives.v → Prop} :
    ml_translator.LIST_TYPE f xs.unattach = ml_translator.LIST_TYPE (fun ⟨x, h⟩ v => binderNameHint x f <| binderNameHint h () <| f (wfParam x) v) xs := by
  simp only [wfParam, binderNameHint]
  induction xs with
  | nil => funext v; simp [ml_translator.LIST_TYPE]
  | cons a l ih => funext v; simp [ml_translator.LIST_TYPE, ih]
@[wf_preprocess] theorem PAIR_TYPE_wfParam {α β : Type} {p : α × β} {f : α → semanticPrimitives.v → Prop} {g : β → semanticPrimitives.v → Prop} {v : semanticPrimitives.v} :
    ml_translator.PAIR_TYPE f g (wfParam p) v = ∃ x y, v = semanticPrimitives.v.Conv none [x, y] ∧ f (wfParam p.1) x ∧ g (wfParam p.2) y := rfl

@[wf_preprocess] theorem OPTION_TYPE_wfParam {α : Type} {o : Option α} {f : α → semanticPrimitives.v → Prop} :
    std_prelude.OPTION_TYPE f (wfParam o) = std_prelude.OPTION_TYPE f o.attach.unattach := by simp [wfParam]
@[wf_preprocess] theorem OPTION_TYPE_unattach {α : Type} {Q : α → Prop} {o : Option (Subtype Q)} {f : α → semanticPrimitives.v → Prop} :
    std_prelude.OPTION_TYPE f o.unattach = std_prelude.OPTION_TYPE (fun ⟨x, h⟩ v => binderNameHint x f <| binderNameHint h () <| f (wfParam x) v) o := by
  cases o <;> (funext v; simp [std_prelude.OPTION_TYPE, wfParam, binderNameHint])
@[wf_preprocess] theorem EVERY_wfParam {α : Type} {xs : List α} {P : α → Prop} :
    EVERY P (wfParam xs) = EVERY P xs.attach.unattach := by simp [wfParam]
@[wf_preprocess] theorem EVERY_unattach {α : Type} {Q : α → Prop} {xs : List (Subtype Q)} {P : α → Prop} :
    EVERY P xs.unattach = EVERY (fun ⟨x, h⟩ => binderNameHint x P <| binderNameHint h () <| P (wfParam x)) xs := by
  simp only [wfParam, binderNameHint]
  induction xs with
  | nil => rfl
  | cons a l ih => simp [EVERY, ih]
@[wf_preprocess] theorem anub_wfParam {α β : Type} {xs : List (α × β)} {acc : List α} :
    misc.anub (wfParam xs) acc = wfParam (misc.anub xs acc) := rfl

theorem mem_IN {α : Type} {x : α} {l : List α} (h : IN x (LIST_TO_SET l)) : x ∈ l := h
theorem rev_sizeOf {α : Type} [SizeOf α] (l : List α) : sizeOf l.reverse = sizeOf l := by
  have h : ∀ (l r : List α), sizeOf (l.reverse ++ r) + 1 = sizeOf l + sizeOf r := by
    intro l
    induction l with
    | nil => intro r; simp; omega
    | cons a l ih => intro r; have := ih (a :: r); simp at this ⊢; omega
  have := h l []; simp at this; omega
theorem map_snd_sizeOf {α β : Type} [SizeOf α] [SizeOf β] (l : List (α × β)) : sizeOf (List.map Prod.snd l) ≤ sizeOf l := by
  induction l with
  | nil => simp
  | cons a l ih => cases a; simp; omega
theorem list_sizeOf_pos {α : Type} [SizeOf α] (l : List α) : 1 ≤ sizeOf l := by cases l <;> simp <;> omega
theorem EL_sizeOf {α : Type} [SizeOf α] [Nonempty α] (n : Nat) (l : List α) (h : n < LENGTH l) : sizeOf (EL n l) < sizeOf l := by
  induction l generalizing n with
  | nil => simp [LENGTH] at h
  | cons a l ih => cases n with
    | zero => simp [EL, HD]; omega
    | succ n => have := ih n (by simpa [LENGTH] using h); simp [EL, TL] at this ⊢; omega
theorem mem_anub {α β : Type} {x : α × β} : ∀ {l : List (α × β)} {acc : List α}, x ∈ misc.anub l acc → x ∈ l
  | [], _, h => by simp [misc.anub] at h
  | (k, v) :: l, acc, h => by
    unfold misc.anub at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_anub h)
    · rcases List.mem_cons.mp h with h | h
      · exact h ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_anub h)

/-- the recursive call is on a smaller part of the argument, possibly on an element of a list in it -/
macro "hol_decreasing" : tactic => `(tactic| first
  | (decreasing_tactic; done)
  | (simp_wf; omega)
  | (simp_wf; simp_all; omega)
  | (subst_vars; simp_wf; omega)
  | (simp_wf; try simp only [rev_sizeOf]
     grind [→ mem_IN, → mem_anub, → mem_sizeOf, → mem_sizeOf_pair, rev_sizeOf, map_snd_sizeOf, list_sizeOf_pos, EL_sizeOf])
  | (simp_wf; try simp only [List.mem_map, Function.comp] at *
     grind [→ mem_sizeOf, → mem_sizeOf_pair, → mem_sizeOf_triple, → mem_TL, → mem_toList_sizeOf, drop_sizeOf]))

/-- a premise of an inductive rule is one of the parts of HOL4's premise -/
syntax "hol_rule" ident : tactic
macro_rules
  | `(tactic| hol_rule $h) => `(tactic| first | (set_option smartUnfolding false in exact $h) | (set_option smartUnfolding false in exact And.left $h) | (replace $h := And.right $h; hol_rule $h))

end HOL
