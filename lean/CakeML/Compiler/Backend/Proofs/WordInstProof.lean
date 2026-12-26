import CakeML.Compiler.Backend.WordLang
import CakeML.Compiler.Backend.WordInst
import CakeML.Compiler.Backend.Semantics.WordSem
import CakeML.Compiler.Backend.Semantics.WordProps
import CakeML.Aux.M12PartE.Basic
import CakeML.Aux.M13PartI.Exp
import CakeML.Aux.M13PartI.Exec
import CakeML.Aux.M13PartI.Sel

open Classical
noncomputable section

namespace word_instProof
open HOL wordLang word_inst wordSem word_simp wordConvs
open Aux.M12PartC
open wordProps

/- HOL4: pull_ops_simp op [] = []; pull_ops_simp op (x::xs) = case x of Op op' ls => if op = op' then ls ++ pull_ops_simp op xs else x::pull_ops_simp op xs | _ => x::pull_ops_simp op xs -/
def pull_ops_simp (op : asm.binop) : List wordLang.exp → List wordLang.exp
  | [] => []
  | x :: xs =>
      match x with
      | .Op op' ls => if op = op' then ls ++ pull_ops_simp op xs else x :: pull_ops_simp op xs
      | _ => x :: pull_ops_simp op xs

/- HOL4: binary_branch_exp equations for Sub, the other binary operations, Load, Shift, and the default case -/
def binary_branch_exp_fuel : Nat → wordLang.exp → Prop
  | 0, _ => True
  | n + 1, .Op .Sub exps => ∀ x ∈ exps, binary_branch_exp_fuel n x
  | n + 1, .Op _ xs => xs.length = 2 ∧ ∀ x ∈ xs, binary_branch_exp_fuel n x
  | n + 1, .Load e => binary_branch_exp_fuel n e
  | n + 1, .Shift _ e nexp => binary_branch_exp_fuel n e ∧ binary_branch_exp_fuel n nexp
  | _ + 1, _ => True

def binary_branch_exp (e : wordLang.exp) : Prop :=
  binary_branch_exp_fuel (sizeOf e + 1) e

/- HOL4: Num_int_unsigned_i2w -/
theorem Num_int_unsigned_i2w {α : Type} (i : Int) : HOL.Num (int_unsigned (dimindex α) i) = HOL.w2n (HOL.i2w i : HOL.word α) := by
  rw [Aux.M12PartF.num_natAbs, word_simpProof.int_unsigned_i2w (α := α)]
  exact Int.natAbs_natCast _
/- HOL4: PERM_SWAP_SIMP -/
theorem PERM_SWAP_SIMP {α : Type} (A C : List α) (B : α) : HOL.PERM (A ++ (B :: C)) (B :: (A ++ C)) := by
  rw [Aux.PERM_iff]
  have h : A ++ [B] |>.Perm (B :: A) := by
    induction A with
    | nil => simp
    | cons a A ih =>
      exact (List.Perm.cons a ih).trans (List.Perm.swap a B A).symm
  simpa [List.append_assoc] using h.append (List.Perm.refl C)
/- HOL4: EL_FILTER -/
theorem EL_FILTER {α : Type} [Nonempty α] (P : α → Prop) (ls : List α) (x : Nat) : x < (HOL.FILTER P ls).length → P (HOL.EL x (HOL.FILTER P ls)) := by
  induction ls generalizing x with
  | nil => simp [HOL.FILTER]
  | cons a ls ih =>
    unfold HOL.FILTER
    split
    · rename_i ha
      cases x with
      | zero => simp [HOL.EL, HOL.HD, ha]
      | succ x =>
        intro h
        simp only [List.length_cons] at h
        apply ih x
        simpa [HOL.EL, HOL.TL, ha] using h
    · rename_i ha
      intro h
      apply ih x
      simpa [HOL.EL, HOL.TL, ha] using h
/- HOL4: PERM_SWAP -/
theorem PERM_SWAP {α : Type} (A B C : List α) : HOL.PERM (A ++ B ++ C) (B ++ A ++ C) := by
  rw [Aux.PERM_iff]
  simpa [List.append_assoc] using (List.perm_append_comm (l₁ := A) (l₂ := B)).append (List.Perm.refl C)
/- HOL4: convert_sub_ok -/
theorem convert_sub_ok {α C F : Type} (s : wordSem.state α C F) (ls : List wordLang.exp) : wordSem.word_exp s (convert_sub ls) = wordSem.word_exp s (.Op .Sub ls) := by
  unfold word_inst.convert_sub
  split
  · rename_i w1 w2
    simp only [word_exp, List.map_cons, List.map_nil, the_words, word_op, Option.map_some,
      word_simpProof.i2w_sub]
  · rename_i x w _
    have e : ∀ a : HOL.word α, HOL.i2w (-w) + a = a - HOL.i2w w := by
      intro a
      have : (HOL.i2w (-w) : HOL.word α) = HOL.i2w 0 - HOL.i2w w := by
        rw [← word_simpProof.i2w_sub, Int.zero_sub]
      rw [this, Aux.M13PartI.i2w_zero, BitVec.add_comm]
      simp [BitVec.sub_eq_add_neg]
    simp only [word_exp, List.map_cons, List.map_nil]
    cases word_exp s x with
    | none => rfl
    | some v =>
      cases v with
      | Loc a b => rfl
      | Word a =>
        simp only [the_words, word_op, Option.map_some]
        rw [← e a]
        simp
  · rfl
/- HOL4: op ≠ Sub ⇒ ∀ls ls'. PERM ls ls' ⇒ word_exp s (Op op ls) = word_exp s (Op op ls') -/
theorem word_exp_op_permute_lem {α C F : Type} (s : wordSem.state α C F) (op : asm.binop)
    (ls ls' : List wordLang.exp) : op ≠ .Sub → HOL.PERM ls ls' →
      wordSem.word_exp s (.Op op ls) = wordSem.word_exp s (.Op op ls') := by
  intro h hp
  exact (Aux.M13PartI.Vv_eq h).mpr (Aux.M13PartI.Vv_perm s op h ((Aux.PERM_iff _ _).mp hp))
/- HOL4: ∀ls x. PERM (pull_ops op ls x) ((pull_ops_simp op ls)++x) -/
theorem pull_ops_simp_pull_ops_perm (op : asm.binop) (ls x : List wordLang.exp) :
    HOL.PERM (word_inst.pull_ops op ls x) (pull_ops_simp op ls ++ x) := by
  rw [Aux.PERM_iff]
  induction ls generalizing x with
  | nil => exact List.Perm.refl _
  | cons e ls ih =>
    have step : (word_inst.pull_ops op ls (e :: x)).Perm (e :: pull_ops_simp op ls ++ x) :=
      (ih _).trans List.perm_middle
    cases e with
    | Op op' es =>
      simp only [word_inst.pull_ops, pull_ops_simp]
      split
      · refine (ih _).trans ?_
        rw [← List.append_assoc]
        exact List.perm_append_comm.append_right x
      · exact step
    | _ => exact step
/- HOL4: op ≠ Sub ⇒ word_exp s (Op op (pull_ops op ls [])) = word_exp s (Op op (pull_ops_simp op ls)) -/
theorem pull_ops_simp_pull_ops_word_exp {α C F : Type} (s : wordSem.state α C F)
    (op : asm.binop) (ls : List wordLang.exp) : op ≠ .Sub →
      wordSem.word_exp s (.Op op (word_inst.pull_ops op ls [])) =
      wordSem.word_exp s (.Op op (pull_ops_simp op ls)) := by
  intro h
  have := pull_ops_simp_pull_ops_perm op ls []
  rw [List.append_nil] at this
  exact word_exp_op_permute_lem s op _ _ h this
/- HOL4: op ≠ Sub ⇒ word_exp s (Op op ls) = word_exp s (Op op ls') ⇒ word_exp s (Op op (x::ls)) = word_exp s (Op op (x::ls')) -/
theorem word_exp_op_mono {α C F : Type} (s : wordSem.state α C F) (op : asm.binop)
    (ls ls' : List wordLang.exp) (x : wordLang.exp) : op ≠ .Sub →
      wordSem.word_exp s (.Op op ls) = wordSem.word_exp s (.Op op ls') →
      wordSem.word_exp s (.Op op (x :: ls)) = wordSem.word_exp s (.Op op (x :: ls')) := by
  intro h e
  rw [Aux.M13PartI.Vv_eq h] at e ⊢
  rw [Aux.M13PartI.Vv_cons, Aux.M13PartI.Vv_cons, e]
/- HOL4: the_words_append -/
theorem the_words_append {α : Type} (ls ls' : List (Option (wordSem.word_loc α))) : wordSem.the_words (ls ++ ls') = match wordSem.the_words ls with | none => none | some w => match wordSem.the_words ls' with | none => none | some w' => some (w ++ w') := by
  induction ls with
  | nil => cases h : wordSem.the_words ls' <;> simp [wordSem.the_words, h]
  | cons a ls ih =>
    cases a with
    | none => simp [wordSem.the_words]
    | some v =>
      cases v with
      | Loc l n => simp [wordSem.the_words]
      | Word w =>
        cases h : wordSem.the_words ls with
        | none => rw [List.cons_append]; simp only [wordSem.the_words]; rw [ih, h]
        | some ys =>
          cases h' : wordSem.the_words ls' with
          | none => rw [List.cons_append]; simp only [wordSem.the_words]; rw [ih, h, h']
          | some zs => rw [List.cons_append]; simp only [wordSem.the_words]; rw [ih, h, h']; simp
/- HOL4: op ≠ Sub ⇒ ∀ls ls'. word_exp s (Op op ls) = word_exp s (Op op ls') ⇒ word_exp s (Op op (l ++ ls)) = word_exp s (Op op ((Op op l)::ls')) -/
theorem word_exp_op_op {α C F : Type} (s : wordSem.state α C F) (op : asm.binop)
    (ls ls' l : List wordLang.exp) : op ≠ .Sub →
      wordSem.word_exp s (.Op op ls) = wordSem.word_exp s (.Op op ls') →
      wordSem.word_exp s (.Op op (l ++ ls)) = wordSem.word_exp s (.Op op (.Op op l :: ls')) := by
  intro h e
  rw [Aux.M13PartI.Vv_eq h] at e ⊢
  rw [Aux.M13PartI.Vv_cons, Aux.M13PartI.Vv_append s op h, Aux.M13PartI.Wv_Op s op h, e]
/- HOL4: op ≠ Sub ⇒ ∀ls. word_exp s (Op op (pull_ops op ls [])) = word_exp s (Op op ls) -/
theorem pull_ops_ok {α C F : Type} (s : wordSem.state α C F) (op : asm.binop)
    (ls : List wordLang.exp) : op ≠ .Sub →
      wordSem.word_exp s (.Op op (word_inst.pull_ops op ls [])) = wordSem.word_exp s (.Op op ls) := by
  intro h
  rw [Aux.M13PartI.Vv_eq h, Aux.M13PartI.pull_ops_V s op h, Aux.M13PartI.Vv_nil,
    Aux.M13PartI.oc_unit op h]
/- HOL4: ∀B. op ≠ Sub ⇒ word_exp s (Op op A) = SOME (Word (i2w w)) ⇒ word_exp s (Op op (B++A)) = word_exp s (Op op (Const w::B)) -/
theorem word_exp_swap_head {α C F : Type} (s : wordSem.state α C F) (op : asm.binop)
    (A B : List wordLang.exp) (w : Int) : op ≠ .Sub →
      wordSem.word_exp s (.Op op A) = some (.Word (HOL.i2w w)) →
      wordSem.word_exp s (.Op op (B ++ A)) = wordSem.word_exp s (.Op op (.Const w :: B)) := by
  intro h e
  have e' := Aux.M13PartI.Wv_some.mpr e
  rw [Aux.M13PartI.Wv_Op s op h] at e'
  rw [Aux.M13PartI.Vv_eq h, Aux.M13PartI.Vv_cons, Aux.M13PartI.Vv_append s op h, e',
    Aux.M13PartI.Wv_Const, Aux.M13PartI.oc_comm op h]
/- HOL4: EVERY_is_const_word_exp -/
theorem EVERY_is_const_word_exp {α C F : Type} (s : wordSem.state α C F) (ls : List wordLang.exp) : EVERY is_const ls → EVERY HOL.IS_SOME (ls.map (wordSem.word_exp s)) := by
  induction ls with
  | nil => simp [HOL.EVERY]
  | cons e es ih =>
    intro h
    simp only [HOL.EVERY, List.map_cons] at h ⊢
    constructor
    · cases e <;> simp [word_inst.is_const, wordSem.word_exp, HOL.IS_SOME] at h ⊢
    · exact ih h.2
/- HOL4: op ≠ Sub ⇒ ∀ls. EVERY is_const ls ⇒ word_exp s (Op op ls) = SOME (Word (i2w (THE (int_op op (MAP rm_const ls))))) -/
theorem all_consts_simp {α C F : Type} (s : wordSem.state α C F) (op : asm.binop)
    (ls : List wordLang.exp) : op ≠ .Sub → EVERY is_const ls →
      wordSem.word_exp s (.Op op ls) = some (.Word (HOL.i2w (HOL.THE (word_simp.int_op op (ls.map rm_const))))) := by
  intro h hc
  rw [Aux.M13PartI.word_exp_Op s op h, Aux.M13PartI.Vv_consts s op h ls hc]
  rfl
/- HOL4: word_exp s (Op op (Const w :: rest)) = SOME x ⇒ word_exp s (Op op (reduce_const op w rest)) = SOME x -/
theorem word_exp_reduce_const {α C F : Type} (s : wordSem.state α C F) (op : asm.binop)
    (w : Int) (rest : List wordLang.exp) (x : wordSem.word_loc α) :
    wordSem.word_exp s (.Op op (.Const w :: rest)) = some x →
      wordSem.word_exp s (word_inst.reduce_const op w rest) = some x := by
  intro hx
  unfold word_inst.reduce_const
  split
  · rename_i hw
    subst hw
    split
    · rename_i ho
      have h : op ≠ .Sub := by rintro rfl; simp at ho
      obtain ⟨r, rfl, hr⟩ := Aux.M13PartI.Op_some h hx
      rw [Aux.M13PartI.Vv_cons, Aux.M13PartI.Wv_Const, Aux.M13PartI.i2w_zero] at hr
      have hrest : Aux.M13PartI.Vv s op rest = some r := by
        cases hv : Aux.M13PartI.Vv s op rest with
        | none => rw [hv] at hr; simp [Aux.M13PartI.oc] at hr
        | some y =>
          rw [hv] at hr
          simp only [Aux.M13PartI.oc, Aux.M13PartI.bf_zero op ho] at hr
          exact hr
      split
      · rw [Aux.M13PartI.Vv_nil] at hrest
        simp only [word_exp, Aux.M13PartI.i2w_zero]
        rcases ho with rfl | rfl | rfl <;> simpa [Aux.M13PartI.bu] using hrest
      · rw [Aux.M13PartI.Vv_cons, Aux.M13PartI.Vv_nil, Aux.M13PartI.oc_unit op h] at hrest
        exact Aux.M13PartI.Wv_some.mp hrest
      · rw [Aux.M13PartI.word_exp_Op s op h, hrest]; rfl
    · split
      · rename_i ho
        subst ho
        have h : asm.binop.And ≠ .Sub := by simp
        obtain ⟨r, rfl, hr⟩ := Aux.M13PartI.Op_some h hx
        rw [Aux.M13PartI.Vv_cons, Aux.M13PartI.Wv_Const, Aux.M13PartI.i2w_zero] at hr
        obtain ⟨a, b, ha, -, rfl⟩ := Aux.M13PartI.oc_some hr
        cases ha
        simp [word_exp, Aux.M13PartI.i2w_zero, Aux.M13PartI.bf]
      · exact hx
  · exact hx
/- HOL4: op ≠ Sub ∧ word_exp s (Op op ls) = SOME x ⇒ word_exp s (Op op (optimize_consts op ls)) = SOME x -/
theorem optimize_consts_ok {α C F : Type} (s : wordSem.state α C F) (op : asm.binop)
    (ls : List wordLang.exp) (x : wordSem.word_loc α) : op ≠ .Sub ∧
      wordSem.word_exp s (.Op op ls) = some x →
      wordSem.word_exp s (word_inst.optimize_consts op ls) = some x := by
  rintro ⟨h, hx⟩
  have hp : ls.Perm ((PARTITION is_const ls).1 ++ (PARTITION is_const ls).2) :=
    (Aux.PERM_iff _ _).mp (misc.PERM_PARTITION is_const ls _ _ rfl)
  have hc : EVERY is_const (PARTITION is_const ls).1 := by
    rw [Aux.EVERY_iff]
    intro y hy
    exact ((Aux.M12PartE.mem_PARTITION is_const y ls).1.mp hy).2
  rw [Aux.M13PartI.word_exp_Op s op h, Aux.M13PartI.Vv_perm s op h hp,
    Aux.M13PartI.Vv_append s op h] at hx
  unfold word_inst.optimize_consts
  generalize PARTITION is_const ls = q at hx hc
  obtain ⟨c, nc⟩ := q
  dsimp only at hx hc ⊢
  split
  · rw [Aux.M13PartI.Vv_nil, Aux.M13PartI.oc_unit' op h] at hx
    rw [Aux.M13PartI.word_exp_Op s op h, hx]
  · apply word_exp_reduce_const
    rw [Aux.M13PartI.word_exp_Op s op h, Aux.M13PartI.Vv_cons, Aux.M13PartI.Wv_Const,
      ← Aux.M13PartI.Vv_consts s op h c hc]
    exact hx
/-- the value of the constant that replaces an empty operation -/
theorem _root_.Aux.M13PartI.op_consts_ok {α C F : Type} (s : wordSem.state α C F) (op : asm.binop)
    (h : op ≠ .Sub) : word_exp s (op_consts op) = word_exp s (.Op op []) := by
  rw [Aux.M13PartI.word_exp_Op s op h, Aux.M13PartI.Vv_nil]
  have e : (HOL.i2w (-1) : HOL.word α) = HOL.n2w 0 - 1 := by
    rw [Aux.M12PartF.i2w_ofInt, show (-1 : Int) = -((1 : Nat) : Int) from rfl, BitVec.ofInt_neg,
      BitVec.ofInt_natCast]
    simp
  cases op with
  | Sub => exact (h rfl).elim
  | And => simp only [op_consts, word_exp, Aux.M13PartI.bu, Option.map_some, e]
  | _ => simp only [op_consts, word_exp, Aux.M13PartI.bu, Option.map_some, Aux.M13PartI.i2w_zero]
/-- an operation with one argument is that argument, when it has a value -/
theorem _root_.Aux.M13PartI.single_ok {α C F : Type} {s : wordSem.state α C F} {op : asm.binop}
    (h : op ≠ .Sub) {e : wordLang.exp} {v : wordSem.word_loc α}
    (hv : word_exp s (.Op op [e]) = some v) : word_exp s e = some v := by
  obtain ⟨w, rfl, hw⟩ := Aux.M13PartI.Op_some h hv
  rw [Aux.M13PartI.Vv_cons, Aux.M13PartI.Vv_nil, Aux.M13PartI.oc_unit op h] at hw
  exact Aux.M13PartI.Wv_some.mp hw
theorem _root_.Aux.M13PartI.Load_mono {α C F : Type} {s : wordSem.state α C F}
    {e e' : wordLang.exp} (h : ∀ x, word_exp s e = some x → word_exp s e' = some x)
    (x : wordSem.word_loc α) (hx : word_exp s (.Load e) = some x) :
    word_exp s (.Load e') = some x := by
  simp only [word_exp] at hx ⊢
  cases he : word_exp s e with
  | none => rw [he] at hx; simp at hx
  | some v => rw [h v he]; rw [he] at hx; exact hx
theorem _root_.Aux.M13PartI.Shift_mono {α C F : Type} {s : wordSem.state α C F} (sh : ast.shift)
    {e e' f f' : wordLang.exp} (h : ∀ x, word_exp s e = some x → word_exp s e' = some x)
    (h' : ∀ x, word_exp s f = some x → word_exp s f' = some x)
    (x : wordSem.word_loc α) (hx : word_exp s (.Shift sh e f) = some x) :
    word_exp s (.Shift sh e' f') = some x := by
  simp only [word_exp] at hx ⊢
  cases he : word_exp s e with
  | none => rw [he] at hx; simp at hx
  | some v =>
    cases hf : word_exp s f with
    | none => rw [he, hf] at hx; simp at hx
    | some v' => rw [h v he, h' v' hf]; rw [he, hf] at hx; exact hx
/- HOL4: ∀exp s x. word_exp s exp = SOME x ⇒ word_exp s (pull_exp exp) = SOME x -/
theorem pull_exp_ok {α C F : Type} (exp : wordLang.exp) (s : wordSem.state α C F)
    (x : wordSem.word_loc α) : wordSem.word_exp s exp = some x →
      wordSem.word_exp s (word_inst.pull_exp exp) = some x := by
  induction exp using word_inst.pull_exp.induct generalizing x with
  | case1 ls ih =>
    intro hx
    rw [word_inst.pull_exp, convert_sub_ok]
    exact Aux.M13PartI.word_exp_Op_mono s .Sub pull_exp ls ih x hx
  | case2 op h =>
    intro hx
    rw [word_inst.pull_exp, Aux.M13PartI.op_consts_ok s op h]
    · exact hx
    · exact h
  | case3 op e h ih =>
    intro hx
    rw [word_inst.pull_exp]
    · exact ih x (Aux.M13PartI.single_ok h hx)
    · exact h
  | case4 op ls h h1 h2 ih =>
    intro hx
    rw [word_inst.pull_exp]
    · apply optimize_consts_ok
      refine ⟨h, ?_⟩
      rw [pull_ops_ok s op _ h]
      exact Aux.M13PartI.word_exp_Op_mono s op pull_exp ls ih x hx
    all_goals assumption
  | case5 e ih =>
    intro hx
    rw [word_inst.pull_exp]
    exact Aux.M13PartI.Load_mono ih x hx
  | case6 sh e f ih1 ih2 =>
    intro hx
    rw [word_inst.pull_exp]
    exact Aux.M13PartI.Shift_mono sh ih1 ih2 x hx
  | case7 e h1 h2 h3 h4 h5 h6 =>
    intro hx
    rw [word_inst.pull_exp]
    · exact hx
    all_goals assumption
/- HOL4: ∀ls. (∀x. MEM x ls ⇒ every_var_exp P x) ⇒ every_var_exp P (convert_sub ls) -/
theorem convert_sub_every_var_exp (P : Nat → Prop) (ls : List wordLang.exp) :
    (∀ x, List.Mem x ls → wordLang.every_var_exp P x) →
      wordLang.every_var_exp P (word_inst.convert_sub ls) := by
  intro h
  cases ls with
  | nil => simp [word_inst.convert_sub, wordLang.every_var_exp]
  | cons a ls =>
    cases ls with
    | nil => simpa [word_inst.convert_sub, wordLang.every_var_exp] using h a (List.Mem.head _)
    | cons b ls =>
      cases ls with
      | nil =>
        have ha := h a (List.Mem.head _)
        have hb := h b (List.Mem.tail _ (List.Mem.head _))
        cases a <;> cases b <;> simp [word_inst.convert_sub, wordLang.every_var_exp] at * <;> simp_all
      | cons c ls =>
        have hall : wordLang.every_var_exp P a ∧ wordLang.every_var_exp P b ∧
            wordLang.every_var_exp P c ∧ (∀ e, List.Mem e ls → wordLang.every_var_exp P e) := by
          refine ⟨h a (List.Mem.head _), h b (List.Mem.tail _ (List.Mem.head _)),
            h c (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), ?_⟩
          intro e he
          exact h e (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ he)))
        simpa [word_inst.convert_sub, wordLang.every_var_exp] using hall
/- HOL4: ∀ls. (∀x. MEM x ls ⇒ every_var_exp P x) ⇒ every_var_exp P (optimize_consts op ls) -/
theorem optimize_consts_every_var_exp (P : Nat → Prop) (op : asm.binop) (ls : List wordLang.exp) :
    (∀ x, List.Mem x ls → wordLang.every_var_exp P x) →
      wordLang.every_var_exp P (word_inst.optimize_consts op ls) := by
  intro h
  have hn : ∀ y ∈ (PARTITION is_const ls).2, every_var_exp P y := fun y hy =>
    h y ((Aux.M12PartE.mem_PARTITION is_const y ls).2.mp hy).1
  unfold word_inst.optimize_consts
  generalize PARTITION is_const ls = q at hn
  obtain ⟨c, nc⟩ := q
  dsimp only at hn ⊢
  split
  · simpa only [every_var_exp] using hn
  · generalize HOL.THE (int_op op (c.map rm_const)) = k
    have hk : every_var_exp P (.Op op (.Const k :: nc)) := by
      simp only [every_var_exp, List.mem_cons]
      rintro e (rfl | he)
      · simp only [every_var_exp]
      · exact hn e he
    unfold word_inst.reduce_const
    split
    · split
      · split
        · simp only [every_var_exp]
        · exact hn _ (List.mem_cons_self ..)
        · simpa only [every_var_exp] using hn
      · split
        · simp only [every_var_exp]
        · exact hk
    · exact hk
theorem _root_.Aux.M13PartI.pull_ops_every (P : Nat → Prop) (op : asm.binop)
    (ls acc : List wordLang.exp) (h : ∀ e ∈ ls, every_var_exp P e)
    (ha : ∀ e ∈ acc, every_var_exp P e) : ∀ e ∈ pull_ops op ls acc, every_var_exp P e := by
  induction ls generalizing acc with
  | nil => exact ha
  | cons x ls ih =>
    have hx := h x (List.mem_cons_self ..)
    have hr : ∀ e ∈ ls, every_var_exp P e := fun e he => h e (List.mem_cons_of_mem _ he)
    have step : ∀ e ∈ pull_ops op ls (x :: acc), every_var_exp P e := by
      apply ih _ hr
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hx
      · exact ha e he
    cases x with
    | Op op' es =>
      simp only [word_inst.pull_ops]
      split
      · apply ih _ hr
        intro e he
        rcases List.mem_append.mp he with he | he
        · simp only [every_var_exp] at hx
          exact hx e he
        · exact ha e he
      · exact step
    | _ => exact step
theorem _root_.Aux.M13PartI.op_consts_every (P : Nat → Prop) (op : asm.binop) :
    every_var_exp P (op_consts op) := by
  cases op <;> simp only [op_consts, every_var_exp]
/- HOL4: ∀exp. every_var_exp P exp ⇒ every_var_exp P (pull_exp exp) -/
theorem pull_exp_every_var_exp (P : Nat → Prop) (exp : wordLang.exp) :
    wordLang.every_var_exp P exp → wordLang.every_var_exp P (word_inst.pull_exp exp) := by
  induction exp using word_inst.pull_exp.induct with
  | case1 ls ih =>
    intro hx
    simp only [every_var_exp] at hx
    rw [word_inst.pull_exp]
    apply convert_sub_every_var_exp
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (show y ∈ ls.map pull_exp from hy)
    exact ih z hz (hx z hz)
  | case2 op h =>
    intro _
    rw [word_inst.pull_exp]
    · exact Aux.M13PartI.op_consts_every P op
    · exact h
  | case3 op e h ih =>
    intro hx
    simp only [every_var_exp] at hx
    rw [word_inst.pull_exp]
    · exact ih (hx e (List.mem_cons_self ..))
    · exact h
  | case4 op ls h h1 h2 ih =>
    intro hx
    simp only [every_var_exp] at hx
    rw [word_inst.pull_exp]
    · apply optimize_consts_every_var_exp
      apply Aux.M13PartI.pull_ops_every
      · intro y hy
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        exact ih z hz (hx z hz)
      · intro e he; cases he
    all_goals assumption
  | case5 e ih =>
    intro hx
    rw [word_inst.pull_exp]
    simp only [every_var_exp] at hx ⊢
    exact ih hx
  | case6 sh e f ih1 ih2 =>
    intro hx
    rw [word_inst.pull_exp]
    simp only [every_var_exp] at hx ⊢
    exact ⟨ih1 hx.1, ih2 hx.2⟩
  | case7 e h1 h2 h3 h4 h5 h6 =>
    intro hx
    rw [word_inst.pull_exp]
    · exact hx
    all_goals assumption
/- HOL4: ∀exp s x. word_exp s exp = SOME x ⇒ word_exp s (flatten_exp exp) = SOME x -/
theorem flatten_exp_ok {α C F : Type} (exp : wordLang.exp) (s : wordSem.state α C F)
    (x : wordSem.word_loc α) : wordSem.word_exp s exp = some x →
      wordSem.word_exp s (word_inst.flatten_exp exp) = some x := by
  induction exp using word_inst.flatten_exp.induct generalizing x with
  | case1 ls ih =>
    intro hx
    rw [word_inst.flatten_exp]
    exact Aux.M13PartI.word_exp_Op_mono s .Sub flatten_exp ls ih x hx
  | case2 op h =>
    intro hx
    rw [word_inst.flatten_exp, Aux.M13PartI.op_consts_ok s op h]
    · exact hx
    · exact h
  | case3 op e h ih =>
    intro hx
    rw [word_inst.flatten_exp]
    · exact ih x (Aux.M13PartI.single_ok h hx)
    · exact h
  | case4 op e es h h1 ih1 ih2 =>
    intro hx
    rw [word_inst.flatten_exp]
    · obtain ⟨w, rfl, hw⟩ := Aux.M13PartI.Op_some h hx
      rw [Aux.M13PartI.Vv_cons] at hw
      obtain ⟨a, b, ha, hb, rfl⟩ := Aux.M13PartI.oc_some hw
      have hb' := ih1 (.Word b) (by rw [Aux.M13PartI.word_exp_Op s op h, hb]; rfl)
      have ha' := ih2 (.Word a) (Aux.M13PartI.Wv_some.mp ha)
      rw [Aux.M13PartI.word_exp_Op s op h, Aux.M13PartI.Vv_cons, Aux.M13PartI.Vv_cons,
        Aux.M13PartI.Vv_nil, Aux.M13PartI.oc_unit op h, Aux.M13PartI.Wv_some.mpr ha',
        Aux.M13PartI.Wv_some.mpr hb', Aux.M13PartI.oc_comm op h]
      rfl
    all_goals assumption
  | case5 e ih =>
    intro hx
    rw [word_inst.flatten_exp]
    exact Aux.M13PartI.Load_mono ih x hx
  | case6 sh e f ih1 ih2 =>
    intro hx
    rw [word_inst.flatten_exp]
    exact Aux.M13PartI.Shift_mono sh ih1 ih2 x hx
  | case7 e h1 h2 h3 h4 h5 h6 =>
    intro hx
    rw [word_inst.flatten_exp]
    · exact hx
    all_goals assumption
theorem _root_.Aux.M13PartI.bb_fuel (f g : Nat) (e : wordLang.exp) (hf : sizeOf e ≤ f)
    (hg : sizeOf e ≤ g) : binary_branch_exp_fuel f e ↔ binary_branch_exp_fuel g e := by
  induction f generalizing g e with
  | zero => cases e <;> simp at hf
  | succ f ih =>
    cases g with
    | zero => cases e <;> simp at hg
    | succ g =>
      cases e with
      | Op op es =>
        have k : (∀ x ∈ es, binary_branch_exp_fuel f x) ↔ (∀ x ∈ es, binary_branch_exp_fuel g x) := by
          have k' : ∀ x ∈ es, (binary_branch_exp_fuel f x ↔ binary_branch_exp_fuel g x) := by
            intro x hx
            have := List.sizeOf_lt_of_mem hx
            simp at hf hg
            exact ih g x (by omega) (by omega)
          exact ⟨fun h x hx => (k' x hx).mp (h x hx), fun h x hx => (k' x hx).mpr (h x hx)⟩
        cases op <;> simp only [binary_branch_exp_fuel, k]
      | Load e =>
        simp at hf hg
        simp only [binary_branch_exp_fuel]
        exact ih g e (by omega) (by omega)
      | Shift sh a b =>
        simp at hf hg
        simp only [binary_branch_exp_fuel]
        rw [ih g a (by omega) (by omega), ih g b (by omega) (by omega)]
      | _ => simp only [binary_branch_exp_fuel]
theorem _root_.Aux.M13PartI.bb_eq {f : Nat} {e : wordLang.exp} (h : sizeOf e ≤ f) :
    binary_branch_exp_fuel f e ↔ binary_branch_exp e :=
  Aux.M13PartI.bb_fuel _ _ e h (Nat.le_succ _)
theorem _root_.Aux.M13PartI.bb_all (op : asm.binop) (es : List wordLang.exp) :
    (∀ x ∈ es, binary_branch_exp_fuel (sizeOf (wordLang.exp.Op op es)) x) ↔
      ∀ x ∈ es, binary_branch_exp x := by
  have k' : ∀ x ∈ es, (binary_branch_exp_fuel (sizeOf (wordLang.exp.Op op es)) x ↔
      binary_branch_exp x) := by
    intro x hx
    have := List.sizeOf_lt_of_mem hx
    apply Aux.M13PartI.bb_eq
    simp
    omega
  exact ⟨fun h x hx => (k' x hx).mp (h x hx), fun h x hx => (k' x hx).mpr (h x hx)⟩
theorem _root_.Aux.M13PartI.bb_Sub (es : List wordLang.exp) :
    binary_branch_exp (.Op .Sub es) ↔ ∀ x ∈ es, binary_branch_exp x := by
  rw [← Aux.M13PartI.bb_all .Sub es]
  conv => lhs; rw [binary_branch_exp, binary_branch_exp_fuel]
theorem _root_.Aux.M13PartI.bb_Op (op : asm.binop) (h : op ≠ .Sub) (es : List wordLang.exp) :
    binary_branch_exp (.Op op es) ↔ es.length = 2 ∧ ∀ x ∈ es, binary_branch_exp x := by
  rw [← Aux.M13PartI.bb_all op es]
  conv => lhs; rw [binary_branch_exp]
  cases op with
  | Sub => exact (h rfl).elim
  | _ => rw [binary_branch_exp_fuel]; try simp
theorem _root_.Aux.M13PartI.bb_mem {op : asm.binop} {es : List wordLang.exp}
    (h : binary_branch_exp (.Op op es)) : ∀ x ∈ es, binary_branch_exp x := by
  by_cases ho : op = .Sub
  · subst ho; exact (Aux.M13PartI.bb_Sub es).mp h
  · exact ((Aux.M13PartI.bb_Op op ho es).mp h).2
theorem _root_.Aux.M13PartI.bb_Load (e : wordLang.exp) :
    binary_branch_exp (.Load e) ↔ binary_branch_exp e := by
  conv => lhs; rw [binary_branch_exp, binary_branch_exp_fuel]
  exact Aux.M13PartI.bb_eq (by simp)
theorem _root_.Aux.M13PartI.bb_Shift (sh : ast.shift) (e f : wordLang.exp) :
    binary_branch_exp (.Shift sh e f) ↔ binary_branch_exp e ∧ binary_branch_exp f := by
  conv => lhs; rw [binary_branch_exp, binary_branch_exp_fuel]
  rw [Aux.M13PartI.bb_eq (by simp; omega), Aux.M13PartI.bb_eq (by simp)]
/- HOL4: flatten_exp_binary_branch_exp -/
theorem flatten_exp_binary_branch_exp (exp : wordLang.exp) : binary_branch_exp (flatten_exp exp) := by
  induction exp using word_inst.flatten_exp.induct with
  | case1 ls ih =>
    rw [word_inst.flatten_exp, Aux.M13PartI.bb_Sub]
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact ih z hz
  | case2 op h =>
    rw [word_inst.flatten_exp]
    · cases op <;> simp only [op_consts, binary_branch_exp, binary_branch_exp_fuel]
    · exact h
  | case3 op e h ih =>
    rw [word_inst.flatten_exp]
    · exact ih
    · exact h
  | case4 op e es h h1 ih1 ih2 =>
    rw [word_inst.flatten_exp]
    · rw [Aux.M13PartI.bb_Op op h]
      refine ⟨rfl, ?_⟩
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact ih1
      · exact ih2
    all_goals assumption
  | case5 e ih =>
    rw [word_inst.flatten_exp, Aux.M13PartI.bb_Load]
    exact ih
  | case6 sh e f ih1 ih2 =>
    rw [word_inst.flatten_exp, Aux.M13PartI.bb_Shift]
    exact ⟨ih1, ih2⟩
  | case7 e h1 h2 h3 h4 h5 h6 =>
    rw [word_inst.flatten_exp]
    · cases e with
      | Op op es =>
        cases es with
        | nil => exact (h2 op rfl).elim
        | cons a es => exact (h4 op a es rfl).elim
      | Load e => exact (h5 e rfl).elim
      | Shift sh a b => exact (h6 sh a b rfl).elim
      | _ => simp only [binary_branch_exp, binary_branch_exp_fuel]
    all_goals assumption
/- HOL4: flatten_exp_every_var_exp -/
theorem flatten_exp_every_var_exp (P : Nat → Prop) (exp : wordLang.exp) : wordLang.every_var_exp P exp → wordLang.every_var_exp P (flatten_exp exp) := by
  induction exp using word_inst.flatten_exp.induct with
  | case1 ls ih =>
    intro hx
    rw [word_inst.flatten_exp]
    simp only [every_var_exp] at hx ⊢
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact ih z hz (hx z hz)
  | case2 op h =>
    intro _
    rw [word_inst.flatten_exp]
    · exact Aux.M13PartI.op_consts_every P op
    · exact h
  | case3 op e h ih =>
    intro hx
    simp only [every_var_exp] at hx
    rw [word_inst.flatten_exp]
    · exact ih (hx e (List.mem_cons_self ..))
    · exact h
  | case4 op e es h h1 ih1 ih2 =>
    intro hx
    simp only [every_var_exp] at hx
    rw [word_inst.flatten_exp]
    · simp only [every_var_exp, List.mem_cons, List.not_mem_nil, or_false]
      rintro y (rfl | rfl)
      · apply ih1
        simp only [every_var_exp]
        exact fun z hz => hx z (List.mem_cons_of_mem _ hz)
      · exact ih2 (hx e (List.mem_cons_self ..))
    all_goals assumption
  | case5 e ih =>
    intro hx
    rw [word_inst.flatten_exp]
    simp only [every_var_exp] at hx ⊢
    exact ih hx
  | case6 sh e f ih1 ih2 =>
    intro hx
    rw [word_inst.flatten_exp]
    simp only [every_var_exp] at hx ⊢
    exact ⟨ih1 hx.1, ih2 hx.2⟩
  | case7 e h1 h2 h3 h4 h5 h6 =>
    intro hx
    rw [word_inst.flatten_exp]
    · exact hx
    all_goals assumption
open Aux.M13PartI in
theorem _root_.Aux.M13PartI.sel_exp {α C F : Type} (c : asm.asm_config) : ∀ (n : Nat)
    (e : wordLang.exp), sizeOf e < n → ∀ (tar temp : Nat) (s : wordSem.state α C F)
    (v : wordSem.word_loc α) (loc : HOL.num_map (wordSem.word_loc α)), binary_branch_exp e →
    every_var_exp (fun x => x < temp) e → LR temp s.locals loc → word_exp s e = some v →
    SE temp tar s loc (inst_select_exp (dimindex α) c tar temp e) v := by
  intro n
  induction n with
  | zero => intro e h; omega
  | succ n ih =>
  intro e hn tar temp s v loc hb hv hl he
  have IH1 : ∀ e', sizeOf e' < sizeOf e → binary_branch_exp e' →
      every_var_exp (fun x => x < temp) e' → ∀ v', word_exp s e' = some v' →
      SE temp temp s loc (inst_select_exp (dimindex α) c temp temp e') v' :=
    fun e' h1 h2 h3 v' h4 => ih e' (by omega) temp temp s v' loc h2 h3 hl h4
  have IH2 : ∀ e', sizeOf e' < sizeOf e → binary_branch_exp e' →
      every_var_exp (fun x => x < temp) e' → ∀ v', word_exp s e' = some v' →
      ∀ loc1, LR temp s.locals loc1 →
      SE (temp + 1) (temp + 1) { s with locals := loc1 } loc1
        (inst_select_exp (dimindex α) c (temp + 1) (temp + 1) e') v' :=
    fun e' h1 h2 h3 v' h4 loc1 h5 => ih e' (by omega) _ _ _ v' loc1 h2
      (every_mono (fun x hx => Nat.lt_succ_of_lt hx) e' h3) (fun _ _ => rfl)
      (by rw [LR_exp h5 e' h3]; exact h4)
  clear ih
  cases e with
  | Const w =>
    rw [inst_select_exp_pmatch]
    refine SE_assign hl (.Const w) rfl ?_
    rw [const_loc] at he ⊢
    exact he
  | Var k =>
    rw [inst_select_exp_pmatch]
    simp only [every_var_exp] at hv
    simp only [word_exp] at he
    exact SE_move hl ((hl k hv).symm.trans he)
  | Lookup k =>
    rw [inst_select_exp_pmatch]
    simp only [word_exp] at he
    apply SE_ins hl
    have he' : get_store k { s with locals := loc } = some v := he
    simp only [evaluate, he']
  | Load e =>
    obtain ⟨a, ha, hm⟩ := Load_some he
    have hb' := (bb_Load e).mp hb
    have hv' : every_var_exp (fun x => x < temp) e := by simpa only [every_var_exp] using hv
    have gen : SE temp tar s loc (.Seq (inst_select_exp (dimindex α) c temp temp e)
        (.Inst (.Mem .Load tar (.Addr temp 0)))) v :=
      SE_seq (IH1 e (by simp) hb' hv' _ ha)
        (fun loc1 hl1 ht => SE_load 0 hl1 (add_zero_off (var_loc ht)) hm)
    by_cases hc : ∃ e' w, e = .Op .Add [e', .Const w]
    · obtain ⟨e', w, rfl⟩ := hc
      rw [inst_select_exp_pmatch]
      dsimp only
      split
      · obtain ⟨x, y, r, h1, h2, h3, h4⟩ := (op2 _ _ _ _ _).mp ha
        cases h4
        simp only [every_var_exp] at hv'
        refine SE_seq (IH1 e' (by simp; omega) (bb_mem hb' e' (List.mem_cons_self ..))
          (hv' e' (List.mem_cons_self ..)) _ h1) ?_
        intro loc1 hl1 ht
        refine SE_load w hl1 ((op2 _ _ _ _ _).mpr ⟨x, y, a, var_loc ht, ?_, h3, rfl⟩) hm
        rw [const_loc] at h2 ⊢
        exact h2
      · exact gen
    · rw [sel_Load _ _ _ _ _ (fun e' w hh => hc ⟨e', w, hh⟩)]
      exact gen
  | Op op es =>
    have hlen : es.length = 2 := by
      by_cases ho : op = .Sub
      · subst ho; exact Sub_len he
      · exact ((bb_Op op ho es).mp hb).1
    obtain ⟨e1, e2, rfl⟩ : ∃ a b, es = [a, b] := by
      match es, hlen with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    have hv' := hv
    simp only [every_var_exp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hv'
    obtain ⟨v1, v2⟩ := hv'
    have b1 := bb_mem hb e1 (by simp)
    have b2 := bb_mem hb e2 (by simp)
    have z1 : sizeOf e1 < sizeOf (wordLang.exp.Op op [e1, e2]) := by simp; omega
    have z2 : sizeOf e2 < sizeOf (wordLang.exp.Op op [e1, e2]) := by simp; omega
    obtain ⟨x, y, r, h1, h2, h3, rfl⟩ := (op2 _ _ _ _ _).mp he
    have S1 := IH1 e1 z1 b1 v1 _ h1
    have gen : SE temp tar s loc (.Seq (inst_select_exp (dimindex α) c temp temp e1)
        (.Seq (inst_select_exp (dimindex α) c (temp + 1) (temp + 1) e2)
          (.Inst (.Arith (.Binop op tar temp (.Reg (temp + 1))))))) (.Word r) :=
      SE_seq S1 fun loc1 hl1 ht => SE_seq2 hl1 ht (IH2 e2 z2 b2 v2 _ h2 loc1 hl1)
        fun loc2 hl2 ht2 ht3 => SE_assign hl2 (.Op op [.Var temp, .Var (temp + 1)]) rfl
          ((op2 _ _ _ _ _).mpr ⟨x, y, r, var_loc ht2, var_loc ht3, h3, rfl⟩)
    rw [inst_select_exp_pmatch]
    dsimp only
    split
    · rename_i hh
      have := is_curr hh
      subst this
      exact SE_seq S1 fun loc1 hl1 ht => SE_heap op hl1
        ((op2 _ _ _ _ _).mpr ⟨x, y, r, var_loc ht, (lookup_heap s loc1).trans h2, h3, rfl⟩)
    · split
      · rename_i hh
        obtain ⟨hh, ho⟩ := hh
        have := is_curr hh
        subst this
        rw [op_swap s op ho] at he
        obtain ⟨x', y', r', h1', h2', h3', h4'⟩ := (op2 _ _ _ _ _).mp he
        exact SE_seq (IH1 e2 z2 b2 v2 _ h1') fun loc1 hl1 ht => SE_heap op hl1
          ((op2 _ _ _ _ _).mpr
            ⟨x', y', r', var_loc ht, (lookup_heap s loc1).trans h2', h3', h4'⟩)
      · cases e2 with
        | Const w =>
          have hy : y = HOL.i2w w := by
            rw [const_loc] at h2
            cases h2
            rfl
          subst hy
          dsimp only
          split
          · exact SE_seq S1 fun loc1 hl1 ht => SE_assign hl1 (.Op op [.Var temp, .Const w]) rfl
              ((op2 _ _ _ _ _).mpr ⟨x, _, r, var_loc ht, const_loc _ w, h3, rfl⟩)
          · split
            · rename_i hh
              obtain ⟨rfl, -⟩ := hh
              exact SE_seq S1 fun loc1 hl1 ht =>
                SE_assign hl1 (.Op .Sub [.Var temp, .Const (-w)]) rfl
                  ((op2 _ _ _ _ _).mpr
                    ⟨x, _, r, var_loc ht, const_loc _ (-w), add_as_sub x w r h3, rfl⟩)
            · refine SE_seq S1 fun loc1 hl1 ht => SE_seq2 (v2 := .Word (HOL.i2w w)) hl1 ht ?_
                fun loc2 hl2 ht2 ht3 => SE_assign hl2 (.Op op [.Var temp, .Var (temp + 1)]) rfl
                  ((op2 _ _ _ _ _).mpr ⟨x, _, r, var_loc ht2, var_loc ht3, h3, rfl⟩)
              exact SE_assign (fun _ _ => rfl) (.Const w) rfl (const_loc _ w)
        | _ => exact gen
  | Shift sh e1 e2 =>
    have hv' := hv
    simp only [every_var_exp] at hv'
    obtain ⟨v1, v2⟩ := hv'
    obtain ⟨b1, b2⟩ := (bb_Shift sh e1 e2).mp hb
    have z1 : sizeOf e1 < sizeOf (wordLang.exp.Shift sh e1 e2) := by simp; omega
    have z2 : sizeOf e2 < sizeOf (wordLang.exp.Shift sh e1 e2) := by simp; omega
    obtain ⟨x, y, r, h1, h2, h3, rfl⟩ := (shift2 _ _ _ _ _).mp he
    have S1 := IH1 e1 z1 b1 v1 _ h1
    have gen : SE temp tar s loc (.Seq (inst_select_exp (dimindex α) c temp temp e1)
        (.Seq (inst_select_exp (dimindex α) c (temp + 1) (temp + 1) e2)
          (.Inst (.Arith (.Shift sh tar temp (.Reg (temp + 1))))))) (.Word r) :=
      SE_seq S1 fun loc1 hl1 ht => SE_seq2 hl1 ht (IH2 e2 z2 b2 v2 _ h2 loc1 hl1)
        fun loc2 hl2 ht2 ht3 => SE_assign hl2 (.Shift sh (.Var temp) (.Var (temp + 1))) rfl
          ((shift2 _ _ _ _ _).mpr ⟨x, y, r, var_loc ht2, var_loc ht3, h3, rfl⟩)
    rw [inst_select_exp_pmatch]
    cases e2 with
    | Const z =>
      have hy : y = HOL.i2w z := by
        rw [const_loc] at h2
        cases h2
        rfl
      subst hy
      dsimp only
      rw [num_unsigned (α := α)]
      split
      · split
        · rename_i h0
          rw [h0, word_sh_zero] at h3
          cases h3
          exact SE_seq S1 fun loc1 hl1 ht => SE_move hl1 ht
        · refine SE_seq S1 fun loc1 hl1 ht => SE_assign hl1
            (.Shift sh (.Var temp) (.Const (Int.ofNat (HOL.w2n (HOL.i2w z : HOL.word α))))) rfl
            ((shift2 _ _ _ _ _).mpr ⟨x, _, r, var_loc ht, ?_, h3, rfl⟩)
          rw [const_loc, i2w_w2n]
      · rename_i hk
        exfalso
        have hp := Aux.dimindex_pos α
        unfold word_sh at h3
        rw [if_pos ⟨by omega, by omega⟩] at h3
        cases h3
    | _ => exact gen
/- HOL4: ∀c tar temp exp s w loc. binary_branch_exp exp ∧ every_var_exp (λx. x < temp) exp ∧ locals_rel temp s.locals loc ∧ word_exp s exp = SOME w ⇒ ∃loc'. evaluate ((inst_select_exp (dimindex (:α)) c tar temp exp),s with locals:=loc) = (NONE,s with locals:=loc') ∧ ∀x. if x=tar then lookup x loc'=SOME w else if x<temp then lookup x loc'=lookup x s.locals else T -/
theorem inst_select_exp_thm {α C F : Type} (c : asm.asm_config) (tar temp : Nat)
    (exp : wordLang.exp) (s : wordSem.state α C F) (w : wordSem.word_loc α)
    (loc : HOL.num_map (wordSem.word_loc α)) :
    binary_branch_exp exp ∧ wordLang.every_var_exp (fun x => x < temp) exp ∧
      locals_rel temp s.locals loc ∧ wordSem.word_exp s exp = some w →
      ∃ loc', wordSem.evaluate (word_inst.inst_select_exp (dimindex α) c tar temp exp,
          {s with locals := loc}) = (none, {s with locals := loc'}) ∧
        ∀ x, if x = tar then sptree.lookup x loc' = some w
        else if x < temp then sptree.lookup x loc' = sptree.lookup x s.locals else True := by
  rintro ⟨hb, hv, hl, he⟩
  exact Aux.M13PartI.sel_exp c _ exp (Nat.lt_succ_self _) tar temp s w loc hb hv hl he
/- HOL4: locals_rm -/
theorem locals_rm {α C F : Type} (D : wordSem.state α C F) : {D with locals := D.locals} = D := by
  cases D
  rfl
/-- after the address or value is in `temp`, the rest of the program runs -/
theorem _root_.Aux.M13PartI.Lc_run {α C F : Type} {temp : Nat} {s : wordSem.state α C F}
    {loc : HOL.num_map (wordSem.word_loc α)} {p q : wordLang.prog} {v : wordSem.word_loc α}
    {X : Option (wordSem.result α) × wordSem.state α C F} (h : Aux.M13PartI.SE temp temp s loc p v)
    (hq : ∀ loc1, LR temp s.locals loc1 → sptree.lookup temp loc1 = some v →
      Lc temp X (evaluate (q, { s with locals := loc1 }))) :
    Lc temp X (evaluate (.Seq p q, { s with locals := loc })) := by
  obtain ⟨loc1, h1, h2⟩ := h
  rw [ev_Seq, h1, if_pos rfl]
  apply hq loc1
  · intro x hx
    have := h2 x
    rw [if_neg (by omega), if_pos hx] at this
    exact this.symm
  · have := h2 temp
    rwa [if_pos rfl] at this
open Aux.M13PartI in
/-- the two ways in which an address is computed for `Store` and `ShareInst` -/
theorem _root_.Aux.M13PartI.Lc_addr {α C F : Type} (c : asm.asm_config) {temp : Nat}
    {s : wordSem.state α C F} {loc : HOL.num_map (wordSem.word_loc α)} (e : wordLang.exp)
    (hv : every_var_exp (fun x => x < temp) e) (hl : LR temp s.locals loc) (a : HOL.word α)
    (he : word_exp s e = some (.Word a))
    {X : Option (wordSem.result α) × wordSem.state α C F} :
    (∀ q, (∀ loc1, LR temp s.locals loc1 → sptree.lookup temp loc1 = some (.Word a) →
        Lc temp X (evaluate (q, { s with locals := loc1 }))) →
      Lc temp X (evaluate (.Seq (inst_select_exp (dimindex α) c temp temp (flatten_exp (pull_exp e))) q,
        { s with locals := loc }))) ∧
    (∀ e' w, flatten_exp (pull_exp e) = .Op .Add [e', .Const w] →
      ∀ q, (∀ loc1, LR temp s.locals loc1 →
        word_exp { s with locals := loc1 } (.Op .Add [.Var temp, .Const w]) = some (.Word a) →
        Lc temp X (evaluate (q, { s with locals := loc1 }))) →
      Lc temp X (evaluate (.Seq (inst_select_exp (dimindex α) c temp temp e') q,
        { s with locals := loc }))) := by
  have hE := flatten_exp_ok _ s _ (pull_exp_ok e s _ he)
  have hb := flatten_exp_binary_branch_exp (pull_exp e)
  have hvE := flatten_exp_every_var_exp _ _ (pull_exp_every_var_exp _ e hv)
  generalize flatten_exp (pull_exp e) = E at hE hb hvE
  constructor
  · intro q hq
    exact Lc_run (sel_exp c _ E (Nat.lt_succ_self _) temp temp s _ loc hb hvE hl hE) hq
  · rintro e' w rfl q hq
    obtain ⟨x, y, r, h1, h2, h3, h4⟩ := (op2 _ _ _ _ _).mp hE
    cases h4
    simp only [every_var_exp] at hvE
    refine Lc_run (sel_exp c _ e' (Nat.lt_succ_self _) temp temp s _ loc
      (bb_mem hb e' (List.mem_cons_self ..)) (hvE e' (List.mem_cons_self ..)) hl h1) ?_
    intro loc1 hl1 ht
    apply hq loc1 hl1
    refine (op2 _ _ _ _ _).mpr ⟨x, y, a, var_loc ht, ?_, h3, rfl⟩
    rw [const_loc] at h2 ⊢
    exact h2
open Aux.M13PartI in
theorem _root_.Aux.M13PartI.Lc_store {α C F : Type} {temp : Nat}
    {s : wordSem.state α C F} {loc : HOL.num_map (wordSem.word_loc α)} (e : wordLang.exp) (v : Nat)
    (hv : v < temp) (hl : LR temp s.locals loc) (a : HOL.word α)
    (he : word_exp s e = some (.Word a)) (off : Int)
    (ha : word_exp { s with locals := loc } (.Op .Add [.Var temp, .Const off]) = some (.Word a)) :
    Lc temp (evaluate (.Store e v, s))
      (evaluate (.Inst (.Mem .Store v (.Addr temp off)), { s with locals := loc })) := by
  simp only [evaluate, inst, he, ha, LR_get hl hv]
  cases get_var v s with
  | none => exact Or.inl rfl
  | some w =>
    simp only [mem_store]
    by_cases hd : s.mdomain a
    · simp only [if_pos hd]
      exact Lc_none _ rfl hl
    · simp only [if_neg hd]
      exact Or.inl rfl
theorem _root_.Aux.M13PartI.Lc_shareinst {α C F : Type} {temp : Nat}
    {s : wordSem.state α C F} {loc : HOL.num_map (wordSem.word_loc α)} (op : asm.memop)
    (e e' : wordLang.exp) (v : Nat)
    (hv : v < temp) (hl : LR temp s.locals loc) (a : HOL.word α)
    (he : word_exp s e = some (.Word a))
    (ha : word_exp { s with locals := loc } e' = some (.Word a)) :
    Lc temp (evaluate (.ShareInst op v e, s))
      (evaluate (.ShareInst op v e', { s with locals := loc })) := by
  simp only [evaluate, he, ha]
  exact Lc_share hl op v hv a
open Aux.M13PartI in
theorem _root_.Aux.M13PartI.sel_all {α C F : Type} (c : asm.asm_config) (temp : Nat) : ∀ (n : Nat)
    (p : wordLang.prog), sizeOf p < n → every_var (dimindex α) (fun x => x < temp) p →
    ∀ (s : wordSem.state α C F) (loc : HOL.num_map (wordSem.word_loc α)), LR temp s.locals loc →
    Lc temp (evaluate (p, s))
      (evaluate (inst_select (dimindex α) c temp p, { s with locals := loc })) := by
  intro n
  induction n with
  | zero => intro p h; omega
  | succ n ih =>
  intro p hn hv s loc hl
  cases p with
  | Assign v e =>
    simp only [every_var] at hv
    rw [inst_select_pmatch]
    cases he : word_exp s e with
    | none => left; simp only [evaluate, he]
    | some w =>
      have hE := flatten_exp_ok _ s _ (pull_exp_ok e s _ he)
      have hb := flatten_exp_binary_branch_exp (pull_exp e)
      have hvE := flatten_exp_every_var_exp _ _ (pull_exp_every_var_exp _ e hv.2)
      obtain ⟨loc', h1, h2⟩ := sel_exp c _ _ (Nat.lt_succ_self _) v temp s _ loc hb hvE hl hE
      have e1 : evaluate (.Assign v e, s) = (none, set_var v w s) := by simp only [evaluate, he]
      rw [e1]
      refine Or.inr ⟨loc', h1, ?_, fun hb => (hb trivial).elim⟩
      intro x hx
      have := h2 x
      show sptree.lookup x (sptree.insert v w s.locals) = _
      rw [Aux.lookup_insert]
      split
      · rename_i hxv
        rw [if_pos hxv] at this
        exact this.symm
      · rename_i hxv
        rw [if_neg hxv, if_pos hx] at this
        exact this.symm
  | Set k e =>
    simp only [every_var] at hv
    rw [inst_select_pmatch]
    dsimp only [Function.comp]
    by_cases hk : k = .Handler ∨ k = .BitmapBase
    · left; simp only [evaluate, if_pos hk]
    · cases he : word_exp s e with
      | none => left; simp only [evaluate, if_neg hk, he]
      | some w =>
        have hE := flatten_exp_ok _ s _ (pull_exp_ok e s _ he)
        have hb := flatten_exp_binary_branch_exp (pull_exp e)
        have hvE := flatten_exp_every_var_exp _ _ (pull_exp_every_var_exp _ e hv)
        refine Lc_run (sel_exp c _ _ (Nat.lt_succ_self _) temp temp s _ loc hb hvE hl hE) ?_
        intro loc1 hl1 ht
        simp only [evaluate, if_neg hk, he, var_loc ht]
        exact Lc_none _ rfl hl1
  | Store e v =>
    simp only [every_var] at hv
    rw [inst_select_pmatch]
    dsimp only [Function.comp]
    cases he : word_exp s e with
    | none => left; simp only [evaluate, he]
    | some w =>
      cases w with
      | Loc a b => left; simp only [evaluate, he]
      | Word a =>
        obtain ⟨g1, g2⟩ := Lc_addr c (X := evaluate (.Store e v, s)) e hv.2 hl a he
        have g3 := g1 (.Inst (.Mem .Store v (.Addr temp 0))) fun loc1 hl1 ht =>
          Lc_store e v hv.1 hl1 a he 0 (add_zero_off (var_loc ht))
        generalize flatten_exp (pull_exp e) = E at g2 g3
        split
        · split
          · exact g2 _ _ rfl _ fun loc1 hl1 ht => Lc_store e v hv.1 hl1 a he _ ht
          · exact g3
        · exact g3
  | ShareInst op v e =>
    simp only [every_var] at hv
    rw [inst_select_pmatch]
    dsimp only [Function.comp]
    cases he : word_exp s e with
    | none => left; simp only [evaluate, he]
    | some w =>
      cases w with
      | Loc a b => left; simp only [evaluate, he]
      | Word a =>
        obtain ⟨g1, g2⟩ := Lc_addr c (X := evaluate (.ShareInst op v e, s)) e hv.2 hl a he
        have g3 := g1 (.ShareInst op v (.Var temp)) fun loc1 hl1 ht =>
          Lc_shareinst op e _ v hv.1 hl1 a he (var_loc ht)
        generalize flatten_exp (pull_exp e) = E at g2 g3
        split
        · split
          · exact g2 _ _ rfl _ fun loc1 hl1 ht => Lc_shareinst op e _ v hv.1 hl1 a he ht
          · exact g3
        · exact g3
  | Seq p q =>
    simp only [every_var] at hv
    rw [inst_select_pmatch]
    simp at hn
    exact Lc_seq _ _ _ _ (ih p (by omega) hv.1) (ih q (by omega) hv.2) s loc hl
  | MustTerminate p =>
    simp only [every_var] at hv
    rw [inst_select_pmatch]
    simp at hn
    exact Lc_mt _ _ (ih p (by omega) hv) s loc hl
  | If cmp r ri p q =>
    simp only [every_var] at hv
    rw [inst_select_pmatch]
    simp at hn
    dsimp only
    rw [ev_If, ev_If, LR_get hl hv.1, LR_imm hl hv.2.1]
    split
    · split
      · split
        · exact ih p (by omega) hv.2.2.1 s loc hl
        · exact ih q (by omega) hv.2.2.2 s loc hl
      · exact Or.inl rfl
    · exact Or.inl rfl
  | Loop names p exits =>
    simp only [every_var] at hv
    rw [inst_select_pmatch]
    simp at hn
    exact loop_sel temp _ _ (ih p (by omega) hv.2.1) names exits ⟨hv.1, trivial⟩
      ⟨hv.2.2, trivial⟩ _ s loc rfl hl
  | Call ret dest args handler =>
    rw [inst_select_pmatch]
    unfold every_var at hv
    have hg := LR_gets hl ((Aux.EVERY_iff _ _).1 hv.1)
    have self : ∀ (q : wordLang.prog), sizeOf q < n → every_var (dimindex α) (fun x => x < temp) q →
        ∀ (st : wordSem.state α C F), Lc temp (evaluate (q, st))
          (evaluate (inst_select (dimindex α) c temp q, st)) :=
      fun q h1 h2 st => ih q h1 h2 st st.locals (fun _ _ => rfl)
    rcases ret with _ | ⟨ns, names, rh, l1, l2⟩
    · exact call_none_cong (Lc temp) Lc_refl (fun _ _ h => Or.inl h) dest args _ _
        (fun h => by subst h; rfl) s loc hg
    · dsimp only at hv ⊢
      have hc := (LR_cut hl hv.2.2.1).symm
      rcases handler with _ | ⟨k, h, a, b⟩
      · simp at hn
        exact call_cong (Lc temp) Lc_refl (fun _ _ h => Or.inl h) ns names _ _
          (self rh (by omega) hv.2.2.2.1) l1 l2 dest args _ _ (by exact trivial) s loc hg hc
      · simp at hn
        exact call_cong (Lc temp) Lc_refl (fun _ _ h => Or.inl h) ns names _ _
          (self rh (by omega) hv.2.2.2.1) l1 l2 dest args _ _
          (by exact ⟨rfl, rfl, rfl, self h (by omega) hv.2.2.2.2.2⟩) s loc hg hc
  | _ =>
    rw [inst_select_pmatch]
    exact Lc_all temp _ s loc hl hv
/- HOL4: ∀bits c temp prog st res rst loc. bits = dimindex (:α) ∧ evaluate (prog,st) = (res,rst) ∧ every_var bits (λx. x < temp) prog ∧ res ≠ SOME Error ∧ locals_rel temp st.locals loc ⇒ ∃loc'. evaluate (inst_select bits c temp prog,st with locals:=loc) = (res,rst with locals:=loc') ∧ case res of NONE => locals_rel temp rst.locals loc' | SOME (Break _) => locals_rel temp rst.locals loc' | SOME (Continue _) => locals_rel temp rst.locals loc' | SOME _ => rst.locals = loc' -/
theorem inst_select_thm {α C F : Type} (bits : Nat) (c : asm.asm_config) (temp : Nat)
    (prog : wordLang.prog) (st : wordSem.state α C F) (res : Option (wordSem.result α))
    (rst : wordSem.state α C F) (loc : HOL.num_map (wordSem.word_loc α)) :
    bits = dimindex α ∧ wordSem.evaluate (prog, st) = (res, rst) ∧
      wordLang.every_var bits (fun x => x < temp) prog ∧ res ≠ some .Error ∧
      locals_rel temp st.locals loc →
      ∃ loc', wordSem.evaluate (word_inst.inst_select bits c temp prog, {st with locals := loc}) =
        (res, {rst with locals := loc'}) ∧
        (match res with
         | none => locals_rel temp rst.locals loc'
         | some (.Break _) => locals_rel temp rst.locals loc'
         | some (.Continue _) => locals_rel temp rst.locals loc'
         | some _ => rst.locals = loc') := by
  rintro ⟨rfl, he, hv, hr, hl⟩
  obtain ⟨loc', h1, h2⟩ := Aux.M13PartI.Lc_out
    (Aux.M13PartI.sel_all c temp _ prog (Nat.lt_succ_self _) hv st loc hl) he hr
  refine ⟨loc', h1, ?_⟩
  cases res with
  | none => exact h2
  | some r => cases r <;> exact h2
/- HOL4: locals_rel temp loc loc' ∧ every_name (λx. x < temp) names ∧ cut_envs names loc = SOME x ⇒ cut_envs names loc' = SOME x -/
theorem locals_rel_cut_envs_local {α : Type} (temp : Nat) (loc loc' : HOL.num_map (wordSem.word_loc α))
    (names : wordLang.cutsets) (x : HOL.num_map (wordSem.word_loc α) × HOL.num_map (wordSem.word_loc α)) :
    locals_rel temp loc loc' ∧ wordLang.every_name (fun x => x < temp) names ∧
      wordSem.cut_envs names loc = some x → wordSem.cut_envs names loc' = some x := by
  rintro ⟨h, hn, hx⟩
  rw [← LR_cut (show LR temp loc loc' from h) hn]
  exact hx
/- HOL4: ∀s names prog exit_names res rst c temp loc. (...) ⇒ ∃loc'. ... -/
theorem inst_select_Loop_helper {α C F : Type} (s : wordSem.state α C F)
    (names exit_names : HOL.num_set) (prog : wordLang.prog) (res : Option (wordSem.result α))
    (rst : wordSem.state α C F) (c : asm.asm_config) (temp : Nat)
    (loc : HOL.num_map (wordSem.word_loc α)) :
    ((∀ (st : wordSem.state α C F) (res : Option (wordSem.result α)) (rst : wordSem.state α C F)
        (loc : HOL.num_map (wordSem.word_loc α)), wordSem.evaluate (prog, st) = (res, rst) ∧ res ≠ some .Error ∧
      locals_rel temp st.locals loc → ∃ loc',
        wordSem.evaluate (word_inst.inst_select (dimindex α) c temp prog, {st with locals := loc}) =
          (res, {rst with locals := loc'}) ∧
        (match res with
          | none => locals_rel temp rst.locals loc'
          | some (.Break _) => locals_rel temp rst.locals loc'
          | some (.Continue _) => locals_rel temp rst.locals loc'
          | some _ => rst.locals = loc')) ∧
      wordSem.evaluate (wordLang.Loop names prog exit_names, s) = (res, rst) ∧ res ≠ some .Error ∧
      wordLang.every_var (dimindex α) (fun x => x < temp) prog ∧
      wordLang.every_name (fun x => x < temp) (names, HOL.LN) ∧ wordLang.every_name (fun x => x < temp) (exit_names, HOL.LN) ∧
      locals_rel temp s.locals loc →
      ∃ loc', wordSem.evaluate (wordLang.Loop names (word_inst.inst_select (dimindex α) c temp prog) exit_names,
        {s with locals := loc}) = (res, {rst with locals := loc'}) ∧
        (match res with
          | none => locals_rel temp rst.locals loc'
          | some (.Break _) => locals_rel temp rst.locals loc'
          | some (.Continue _) => locals_rel temp rst.locals loc'
          | some _ => rst.locals = loc')) := by
  rintro ⟨hp, he, hr, -, hn, hx, hl⟩
  have hb : ∀ (st : wordSem.state α C F) loc, LR temp st.locals loc →
      Lc temp (evaluate (prog, st))
        (evaluate (inst_select (dimindex α) c temp prog, { st with locals := loc })) := by
    intro st loc h
    apply Aux.M13PartI.Lc_in
    intro hne
    obtain ⟨loc', h1, h2⟩ := hp st _ _ loc ⟨rfl, hne, h⟩
    refine ⟨loc', h1, ?_⟩
    clear h1 hne
    generalize (evaluate (prog, st)).1 = r at h2 ⊢
    cases r with
    | none => exact h2
    | some r => cases r <;> exact h2
  obtain ⟨loc', h1, h2⟩ := Aux.M13PartI.Lc_out
    (Aux.M13PartI.loop_sel temp prog _ hb names exit_names hn hx _ s loc rfl hl) he hr
  refine ⟨loc', h1, ?_⟩
  cases res with
  | none => exact h2
  | some r => cases r <;> exact h2
/- HOL4: ∀s names prog exit_names res s'. (...) ∧ evaluate (Loop names prog exit_names,s) = ... ⇒ evaluate (Loop names (three_to_two_reg prog) exit_names,s) = ... -/
theorem three_to_two_reg_Loop {α C F : Type} (s : wordSem.state α C F)
    (names exit_names : HOL.num_set) (prog : wordLang.prog) (res : Option (wordSem.result α))
    (s' : wordSem.state α C F) :
    (∀ (v : wordSem.state α C F) (res : Option (wordSem.result α)) (s' : wordSem.state α C F),
      wordSem.evaluate (prog, v) = (res, s') ∧ res ≠ some .Error →
      wordSem.evaluate (word_inst.three_to_two_reg prog, v) = (res, s')) ∧
      wordSem.evaluate (wordLang.Loop names prog exit_names, s) = (res, s') ∧ res ≠ some .Error →
      wordSem.evaluate (wordLang.Loop names (word_inst.three_to_two_reg prog) exit_names, s) = (res, s') := by
  rintro ⟨hp, he, hr⟩
  have hb : ∀ st : wordSem.state α C F, Aux.M13PartI.Te (evaluate (prog, st))
      (evaluate (three_to_two_reg prog, st)) := by
    intro st
    by_cases h : (evaluate (prog, st)).1 = some .Error
    · exact Or.inl h
    · exact Or.inr (hp st _ _ ⟨rfl, h⟩)
  rcases Aux.M13PartI.loop_eq prog _ hb names exit_names _ s rfl with h | h
  · rw [he] at h; exact (hr h).elim
  · rw [h, he]
theorem _root_.Aux.M13PartI.ev_move1 {α C F : Type} (r1 r2 : Nat) (q : wordLang.prog)
    (s : wordSem.state α C F) (v : wordSem.word_loc α) (h : get_var r2 s = some v) :
    evaluate (.Seq (.Move 0 [(r1, r2)]) q, s) = evaluate (q, set_var r1 v s) := by
  have hg : get_vars [r2] s = some [v] := by simp only [get_vars, h]
  have hd : HOL.ALL_DISTINCT [r1] := (Aux.ALL_DISTINCT_iff _).mpr (by simp)
  have e : evaluate (.Move 0 [(r1, r2)], s) = (none, set_var r1 v s) := by
    simp only [evaluate, List.map_cons, List.map_nil, hg, if_pos hd]
    rfl
  rw [ev_Seq, e, if_pos rfl]
theorem _root_.Aux.M13PartI.set_set {α C F : Type} (r : Nat) (v w : wordSem.word_loc α)
    (s : wordSem.state α C F) : set_var r w (set_var r v s) = set_var r w s := by
  simp only [set_var, Aux.M13PartI.insert_shadow]
theorem _root_.Aux.M13PartI.get_set_ne {α C F : Type} (r k : Nat) (h : r ≠ k)
    (v : wordSem.word_loc α) (s : wordSem.state α C F) : get_var k (set_var r v s) = get_var k s := by
  simp only [get_var, set_var]
  rw [Aux.lookup_insert, if_neg (Ne.symm h)]
theorem _root_.Aux.M13PartI.get_set {α C F : Type} (r : Nat)
    (v : wordSem.word_loc α) (s : wordSem.state α C F) : get_var r (set_var r v s) = some v := by
  simp only [get_var, set_var]
  rw [Aux.lookup_insert, if_pos rfl]
/-- the two register form of a program that assigns the value of an expression -/
theorem _root_.Aux.M13PartI.two_assign {α C F : Type} (p p' : wordLang.prog) (r1 r2 : Nat)
    (e e' : wordLang.exp) (s : wordSem.state α C F)
    (hp : evaluate (p, s) = match word_exp s e with
      | some w => (none, set_var r1 w s) | none => (some .Error, s))
    (hp' : ∀ t : wordSem.state α C F, evaluate (p', t) = match word_exp t e' with
      | some w => (none, set_var r1 w t) | none => (some .Error, t))
    (hn : get_var r2 s = none → word_exp s e = none)
    (he : ∀ v, get_var r2 s = some v → word_exp (set_var r1 v s) e' = word_exp s e) :
    Aux.M13PartI.Te (evaluate (p, s)) (evaluate (.Seq (.Move 0 [(r1, r2)]) p', s)) := by
  cases hv : get_var r2 s with
  | none => left; rw [hp, hn hv]
  | some v =>
    rw [Aux.M13PartI.ev_move1 r1 r2 p' s v hv, hp, hp', he v hv]
    cases word_exp s e with
    | none => exact Or.inl rfl
    | some w => right; simp only [Aux.M13PartI.set_set]
/-- the two register form of an instruction that reads a list of registers -/
theorem _root_.Aux.M13PartI.two_inst {α C F : Type} (i i' : asm.inst) (r1 r2 : Nat)
    (s : wordSem.state α C F) (hn : get_var r2 s = none → inst i s = none)
    (he : ∀ v s1, get_var r2 s = some v → inst i s = some s1 →
      inst i' (set_var r1 v s) = some s1) :
    Aux.M13PartI.Te (evaluate (.Inst i, s)) (evaluate (.Seq (.Move 0 [(r1, r2)]) (.Inst i'), s)) := by
  cases hi : inst i s with
  | none => left; simp only [evaluate, hi]
  | some s1 =>
    cases hv : get_var r2 s with
    | none => rw [hn hv] at hi; cases hi
    | some v =>
      right
      rw [Aux.M13PartI.ev_move1 r1 r2 _ s v hv]
      simp only [evaluate, hi, he v s1 hv hi]
theorem _root_.Aux.M13PartI.ev_assign {α C F : Type} (i : asm.inst) (r : Nat) (e : wordLang.exp)
    (s : wordSem.state α C F) (h : inst i s = assign r e s) :
    evaluate (.Inst i, s) = match word_exp s e with
      | some w => (none, set_var r w s) | none => (some .Error, s) := by
  simp only [evaluate, h, assign]
  cases word_exp s e <;> rfl
theorem _root_.Aux.M13PartI.op_congr2 {α C F : Type} (s t : wordSem.state α C F) (op : asm.binop)
    (a b a' b' : wordLang.exp) (h1 : word_exp s a = word_exp t a') (h2 : word_exp s b = word_exp t b') :
    word_exp s (.Op op [a, b]) = word_exp t (.Op op [a', b']) := by
  rw [word_exp, word_exp]
  simp only [List.map_cons, List.map_nil, h1, h2]
theorem _root_.Aux.M13PartI.shift_congr2 {α C F : Type} (s t : wordSem.state α C F) (sh : ast.shift)
    (a b a' b' : wordLang.exp) (h1 : word_exp s a = word_exp t a') (h2 : word_exp s b = word_exp t b') :
    word_exp s (.Shift sh a b) = word_exp t (.Shift sh a' b') := by
  rw [word_exp, word_exp]
  simp only [h1, h2]
theorem _root_.Aux.M13PartI.var_set {α C F : Type} (r1 r2 : Nat) (s : wordSem.state α C F)
    (v : wordSem.word_loc α) (h : get_var r2 s = some v) :
    word_exp (set_var r1 v s) (.Var r1) = word_exp s (.Var r2) := by
  simp only [word_exp]
  rw [h, Aux.M13PartI.get_set]
/-- the expression for a register or immediate operand -/
def _root_.Aux.M13PartI.riExp : asm.reg_imm → wordLang.exp
  | .Reg r => .Var r
  | .Imm i => .Const i
theorem _root_.Aux.M13PartI.ri_set {α C F : Type} (r1 : Nat) (ri : asm.reg_imm)
    (s : wordSem.state α C F) (v : wordSem.word_loc α) (h : ri ≠ .Reg r1) :
    word_exp (set_var r1 v s) (Aux.M13PartI.riExp ri) = word_exp s (Aux.M13PartI.riExp ri) := by
  cases ri with
  | Imm i => simp only [Aux.M13PartI.riExp, word_exp]
  | Reg r =>
    simp only [Aux.M13PartI.riExp, word_exp]
    exact Aux.M13PartI.get_set_ne r1 r (fun e => h (by rw [e])) v s
open Aux.M13PartI in
theorem _root_.Aux.M13PartI.two_all {α C F : Type} : ∀ (n : Nat)
    (p : wordLang.prog), sizeOf p < n → every_inst distinct_tar_reg p →
    ∀ (s : wordSem.state α C F), Te (evaluate (p, s)) (evaluate (three_to_two_reg p, s)) := by
  intro n
  induction n with
  | zero => intro p h; omega
  | succ n ih =>
  intro p hn hd s
  cases p with
  | Inst i =>
    simp only [every_inst] at hd
    cases i with
    | Arith a =>
      cases a with
      | Binop op r1 r2 ri =>
        simp only [distinct_tar_reg] at hd
        rw [three_to_two_reg_pmatch]
        refine two_assign _ _ r1 r2 (.Op op [.Var r2, riExp ri]) (.Op op [.Var r1, riExp ri]) s
          (ev_assign _ _ _ _ (by cases ri <;> rfl))
          (fun t => ev_assign _ _ _ _ (by cases ri <;> rfl)) ?_ ?_
        · intro h
          simp only [word_exp, List.map_cons, h, the_words]
        · intro v h
          exact op_congr2 _ _ _ _ _ _ _ (var_set r1 r2 s v h) (ri_set r1 ri s v hd)
      | Shift sh r1 r2 ri =>
        simp only [distinct_tar_reg] at hd
        rw [three_to_two_reg_pmatch]
        refine two_assign _ _ r1 r2 (.Shift sh (.Var r2) (riExp ri)) (.Shift sh (.Var r1) (riExp ri)) s
          (ev_assign _ _ _ _ (by cases ri <;> rfl))
          (fun t => ev_assign _ _ _ _ (by cases ri <;> rfl)) ?_ ?_
        · intro h
          simp only [word_exp, h]
        · intro v h
          exact shift_congr2 _ _ _ _ _ _ _ (var_set r1 r2 s v h) (ri_set r1 ri s v hd)
      | AddCarry r1 r2 r3 r4 =>
        simp only [distinct_tar_reg] at hd
        rw [three_to_two_reg_pmatch]
        apply two_inst
        · intro h
          simp only [inst, get_vars, h]
        · intro v s1 h hi
          have hg : get_vars [r1, r3, r4] (set_var r1 v s) = get_vars [r2, r3, r4] s := by
            simp only [get_vars, h, get_set, get_set_ne r1 r3 hd.1, get_set_ne r1 r4 hd.2]
          simp only [inst, hg] at hi ⊢
          split at hi
          · simp only [set_set]
            exact hi
          · cases hi
      | AddOverflow r1 r2 r3 r4 =>
        simp only [distinct_tar_reg] at hd
        rw [three_to_two_reg_pmatch]
        apply two_inst
        · intro h
          simp only [inst, get_vars, h]
        · intro v s1 h hi
          have hg : get_vars [r1, r3] (set_var r1 v s) = get_vars [r2, r3] s := by
            simp only [get_vars, h, get_set, get_set_ne r1 r3 hd]
          simp only [inst, hg] at hi ⊢
          split at hi
          · simp only [set_set]
            exact hi
          · cases hi
      | SubOverflow r1 r2 r3 r4 =>
        simp only [distinct_tar_reg] at hd
        rw [three_to_two_reg_pmatch]
        apply two_inst
        · intro h
          simp only [inst, get_vars, h]
        · intro v s1 h hi
          have hg : get_vars [r1, r3] (set_var r1 v s) = get_vars [r2, r3] s := by
            simp only [get_vars, h, get_set, get_set_ne r1 r3 hd]
          simp only [inst, hg] at hi ⊢
          split at hi
          · simp only [set_set]
            exact hi
          · cases hi
      | IMul r1 r2 r3 r4 =>
        simp only [distinct_tar_reg] at hd
        rw [three_to_two_reg_pmatch]
        apply two_inst
        · intro h
          simp only [inst, get_vars, h]
        · intro v s1 h hi
          have hg : get_vars [r1, r3] (set_var r1 v s) = get_vars [r2, r3] s := by
            simp only [get_vars, h, get_set, get_set_ne r1 r3 hd]
          simp only [inst, hg] at hi ⊢
          split at hi
          · simp only [set_set]
            exact hi
          · cases hi
      | _ => rw [three_to_two_reg_pmatch]; exact Or.inr rfl
    | _ => rw [three_to_two_reg_pmatch]; exact Or.inr rfl
  | OpCurrHeap op r1 r2 =>
    rw [three_to_two_reg_pmatch]
    refine two_assign _ _ r1 r2 (.Op op [.Var r2, .Lookup .CurrHeap]) (.Op op [.Var r1, .Lookup .CurrHeap]) s
      (by simp only [evaluate]; cases word_exp s (.Op op [.Var r2, .Lookup .CurrHeap]) <;> rfl)
      (fun t => by
        simp only [evaluate]; cases word_exp t (.Op op [.Var r1, .Lookup .CurrHeap]) <;> rfl) ?_ ?_
    · intro h
      simp only [word_exp, List.map_cons, h, the_words]
    · intro v h
      refine op_congr2 _ _ _ _ _ _ _ (var_set r1 r2 s v h) ?_
      simp only [word_exp]
      rfl
  | Seq p q =>
    simp only [every_inst] at hd
    rw [three_to_two_reg_pmatch]
    simp at hn
    exact Te_seq _ _ _ _ (ih p (by omega) hd.1) (ih q (by omega) hd.2) s
  | MustTerminate p =>
    simp only [every_inst] at hd
    rw [three_to_two_reg_pmatch]
    simp at hn
    exact Te_mt _ _ (ih p (by omega) hd) s
  | If cmp r ri p q =>
    simp only [every_inst] at hd
    rw [three_to_two_reg_pmatch]
    simp at hn
    dsimp only
    rw [ev_If, ev_If]
    split
    · split
      · split
        · exact ih p (by omega) hd.1 s
        · exact ih q (by omega) hd.2 s
      · exact Or.inl rfl
    · exact Or.inl rfl
  | Loop names p exits =>
    simp only [every_inst] at hd
    rw [three_to_two_reg_pmatch]
    simp at hn
    exact loop_eq _ _ (ih p (by omega) hd) names exits _ s rfl
  | Call ret dest args handler =>
    rw [three_to_two_reg_pmatch]
    unfold every_inst at hd
    rcases ret with _ | ⟨ns, names, rh, l1, l2⟩
    · exact call_none_cong Te (fun _ => Or.inr rfl) (fun _ _ h => Or.inl h) dest args _ _
        (fun h => by subst h; rfl) s s.locals rfl
    · dsimp only at hd ⊢
      rcases handler with _ | ⟨k, h, a, b⟩
      · simp at hn
        exact call_cong Te (fun _ => Or.inr rfl) (fun _ _ h => Or.inl h) ns names _ _
          (ih rh (by omega) hd.1) l1 l2 dest args _ _ (by exact trivial) s s.locals rfl rfl
      · simp at hn
        exact call_cong Te (fun _ => Or.inr rfl) (fun _ _ h => Or.inl h) ns names _ _
          (ih rh (by omega) hd.1) l1 l2 dest args _ _
          (by exact ⟨rfl, rfl, rfl, ih h (by omega) hd.2⟩) s s.locals rfl rfl
  | _ => rw [three_to_two_reg_pmatch]; exact Or.inr rfl
/- HOL4: ∀prog s res s'. every_inst distinct_tar_reg prog ∧ evaluate (prog,s) = (res,s') ∧ res ≠ SOME Error ⇒ evaluate (three_to_two_reg prog,s) = (res,s') -/
theorem three_to_two_reg_correct {α C F : Type} (prog : wordLang.prog) (s : wordSem.state α C F)
    (res : Option (wordSem.result α)) (s' : wordSem.state α C F) :
    wordConvs.every_inst distinct_tar_reg prog ∧ wordSem.evaluate (prog,s) = (res,s') ∧ res ≠ some .Error →
      wordSem.evaluate (word_inst.three_to_two_reg prog,s) = (res,s') := by
  rintro ⟨hd, he, hr⟩
  rcases Aux.M13PartI.two_all _ prog (Nat.lt_succ_self _) hd s with h | h
  · rw [he] at h; exact (hr h).elim
  · rw [h, he]
/- HOL4: evaluate_three_to_two_reg_prog -/
theorem evaluate_three_to_two_reg_prog {α C F : Type} (t : Prop) (prog : wordLang.prog) (s : wordSem.state α C F) (res : Option (wordSem.result α)) (s' : wordSem.state α C F) : wordSem.evaluate (prog,s) = (res,s') ∧ res ≠ some .Error ∧ wordConvs.every_inst distinct_tar_reg prog → wordSem.evaluate (three_to_two_reg_prog t prog,s) = (res,s') := by
  rintro ⟨he, hr, hd⟩
  unfold three_to_two_reg_prog
  split
  · exact three_to_two_reg_correct prog s res s' ⟨hd, he, hr⟩
  · exact he

end word_instProof
