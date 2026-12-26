import CakeML.Compiler.Backend.WordInst
import CakeML.Compiler.Backend.Semantics.WordSem
import CakeML.Compiler.Backend.Semantics.WordProps
import CakeML.Compiler.Backend.Proofs.WordSimpProof

/-! Algebra of the associative word operations and of `word_exp` on `Op` nodes. -/

open Classical
noncomputable section
namespace Aux.M13PartI
open HOL wordLang word_inst wordSem word_simp

/-- the binary function of an operation other than `Sub` -/
def bf {α : Type} (op : asm.binop) (a b : HOL.word α) : HOL.word α :=
  match op with
  | .And => a &&& b
  | .Add => a + b
  | .Or => a ||| b
  | .Xor => a ^^^ b
  | .Sub => a - b

/-- the unit of an operation other than `Sub` -/
def bu {α : Type} (op : asm.binop) : HOL.word α :=
  match op with
  | .And => HOL.n2w 0 - 1
  | _ => HOL.n2w 0

theorem word_op_eq {α : Type} (op : asm.binop) (h : op ≠ .Sub) (ws : List (HOL.word α)) :
    word_op op ws = some (ws.foldr (bf op) (bu op)) := by
  cases op with
  | Sub => exact (h rfl).elim
  | _ => cases ws <;> rfl

theorem bf_assoc {α : Type} (op : asm.binop) (h : op ≠ .Sub) (a b c : HOL.word α) :
    bf op (bf op a b) c = bf op a (bf op b c) := by
  cases op with
  | Sub => exact (h rfl).elim
  | Add => exact BitVec.add_assoc a b c
  | And => exact BitVec.and_assoc a b c
  | Or => exact BitVec.or_assoc a b c
  | Xor => exact BitVec.xor_assoc a b c

theorem bf_comm {α : Type} (op : asm.binop) (h : op ≠ .Sub) (a b : HOL.word α) :
    bf op a b = bf op b a := by
  cases op with
  | Sub => exact (h rfl).elim
  | Add => exact BitVec.add_comm a b
  | And => exact BitVec.and_comm a b
  | Or => exact BitVec.or_comm a b
  | Xor => exact BitVec.xor_comm a b

theorem bf_unit {α : Type} (op : asm.binop) (h : op ≠ .Sub) (a : HOL.word α) :
    bf op a (bu op) = a := by
  cases op with
  | Sub => exact (h rfl).elim
  | Add => simp [bf, bu]
  | And =>
    have e : (HOL.n2w 0 - 1 : HOL.word α) = BitVec.allOnes _ := by
      simp [BitVec.neg_one_eq_allOnes]
    simp only [bf, bu, e, BitVec.and_allOnes]
  | Or => simp [bf, bu]
  | Xor => simp [bf, bu]

/-- lifting to optional words -/
def oc {α : Type} (op : asm.binop) (a b : Option (HOL.word α)) : Option (HOL.word α) :=
  match a, b with
  | some a, some b => some (bf op a b)
  | _, _ => none

theorem oc_assoc {α : Type} (op : asm.binop) (h : op ≠ .Sub) (a b c : Option (HOL.word α)) :
    oc op (oc op a b) c = oc op a (oc op b c) := by
  cases a <;> cases b <;> cases c <;> simp [oc, bf_assoc op h]

theorem oc_comm {α : Type} (op : asm.binop) (h : op ≠ .Sub) (a b : Option (HOL.word α)) :
    oc op a b = oc op b a := by
  cases a <;> cases b <;> simp only [oc]
  rw [bf_comm op h]

theorem oc_unit {α : Type} (op : asm.binop) (h : op ≠ .Sub) (a : Option (HOL.word α)) :
    oc op a (some (bu op)) = a := by
  cases a <;> simp [oc, bf_unit op h]

theorem oc_unit' {α : Type} (op : asm.binop) (h : op ≠ .Sub) (a : Option (HOL.word α)) :
    oc op (some (bu op)) a = a := by
  rw [oc_comm op h, oc_unit op h]

/-- the word value of an expression -/
def Wv {α C F : Type} (s : state α C F) (e : wordLang.exp) : Option (HOL.word α) :=
  match word_exp s e with
  | some (.Word w) => some w
  | _ => none

/-- the word value of an operation applied to a list -/
def Vv {α C F : Type} (s : state α C F) (op : asm.binop) (ls : List wordLang.exp) :
    Option (HOL.word α) := ls.foldr (fun x a => oc op (Wv s x) a) (some (bu op))

theorem Wv_some {α C F : Type} {s : state α C F} {e : wordLang.exp} {w : HOL.word α} :
    Wv s e = some w ↔ word_exp s e = some (.Word w) := by
  unfold Wv
  cases h : word_exp s e with
  | none => simp
  | some v => cases v <;> simp

theorem the_words_W {α : Type} (w : HOL.word α) (xs : List (Option (word_loc α))) :
    the_words (some (.Word w) :: xs) = (the_words xs).map (fun ys => w :: ys) := by
  cases h : the_words xs <;> simp only [the_words, h] <;> rfl

theorem the_words_Wv {α C F : Type} (s : state α C F) (op : asm.binop) (ls : List wordLang.exp) :
    (the_words (ls.map (word_exp s))).map (List.foldr (bf op) (bu op)) = Vv s op ls := by
  induction ls with
  | nil => rfl
  | cons x ls ih =>
    have e : Vv s op (x :: ls) = oc op (Wv s x) (Vv s op ls) := rfl
    rw [e, ← ih, List.map_cons, Wv]
    cases word_exp s x with
    | none => rfl
    | some v =>
      cases v with
      | Loc a b => rfl
      | Word w =>
        rw [the_words_W]
        cases the_words (ls.map (word_exp s)) <;> rfl

theorem word_exp_Op {α C F : Type} (s : state α C F) (op : asm.binop) (h : op ≠ .Sub)
    (ls : List wordLang.exp) : word_exp s (.Op op ls) = (Vv s op ls).map .Word := by
  rw [word_exp, ← the_words_Wv]
  cases the_words (ls.map (word_exp s)) with
  | none => rfl
  | some ws => simp only [word_op_eq op h, Option.map_some]

theorem map_Word_inj {α : Type} {a b : Option (HOL.word α)}
    (h : a.map word_loc.Word = b.map word_loc.Word) : a = b := by
  cases a <;> cases b <;> simp_all

theorem Vv_eq {α C F : Type} {s : state α C F} {op : asm.binop} (h : op ≠ .Sub)
    {ls ls' : List wordLang.exp} :
    word_exp s (.Op op ls) = word_exp s (.Op op ls') ↔ Vv s op ls = Vv s op ls' := by
  rw [word_exp_Op s op h, word_exp_Op s op h]
  exact ⟨map_Word_inj, fun e => by rw [e]⟩

theorem Wv_Op {α C F : Type} (s : state α C F) (op : asm.binop) (h : op ≠ .Sub)
    (ls : List wordLang.exp) : Wv s (.Op op ls) = Vv s op ls := by
  rw [Wv, word_exp_Op s op h]
  cases Vv s op ls <;> rfl

theorem Vv_nil {α C F : Type} (s : state α C F) (op : asm.binop) :
    Vv s op [] = some (bu op) := rfl

theorem Vv_cons {α C F : Type} (s : state α C F) (op : asm.binop) (x : wordLang.exp)
    (ls : List wordLang.exp) : Vv s op (x :: ls) = oc op (Wv s x) (Vv s op ls) := rfl

theorem Vv_append {α C F : Type} (s : state α C F) (op : asm.binop) (h : op ≠ .Sub)
    (l l' : List wordLang.exp) : Vv s op (l ++ l') = oc op (Vv s op l) (Vv s op l') := by
  induction l with
  | nil => rw [List.nil_append, Vv_nil, oc_unit' op h]
  | cons x l ih => rw [List.cons_append, Vv_cons, Vv_cons, ih, oc_assoc op h]

theorem Vv_perm {α C F : Type} (s : state α C F) (op : asm.binop) (h : op ≠ .Sub)
    {l l' : List wordLang.exp} (hp : l.Perm l') : Vv s op l = Vv s op l' := by
  induction hp with
  | nil => rfl
  | cons x _ ih => rw [Vv_cons, Vv_cons, ih]
  | swap x y l =>
    rw [Vv_cons, Vv_cons, Vv_cons, Vv_cons, ← oc_assoc op h, ← oc_assoc op h,
      oc_comm op h (Wv s y)]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem Wv_Const {α C F : Type} (s : state α C F) (w : Int) :
    Wv s (.Const w) = some (HOL.i2w w) := by
  simp only [Wv, word_exp]

theorem pull_ops_V {α C F : Type} (s : state α C F) (op : asm.binop) (h : op ≠ .Sub)
    (ls acc : List wordLang.exp) :
    Vv s op (pull_ops op ls acc) = oc op (Vv s op ls) (Vv s op acc) := by
  have step : ∀ (x : wordLang.exp) (a b : Option (HOL.word α)),
      oc op a (oc op (Wv s x) b) = oc op (oc op (Wv s x) a) b := by
    intro x a b
    rw [← oc_assoc op h, oc_comm op h a]
  induction ls generalizing acc with
  | nil => rw [pull_ops, Vv_nil, oc_unit' op h]
  | cons x xs ih =>
    rw [Vv_cons]
    cases x with
    | Op op' ls =>
      simp only [pull_ops]
      split
      · rename_i e
        subst e
        rw [ih, Vv_append s op h, Wv_Op s op h, ← oc_assoc op h, oc_comm op h (Vv s op xs)]
      · rw [ih, Vv_cons, step]
    | _ => simp only [pull_ops]; rw [ih, Vv_cons, step]

theorem i2w_zero {α : Type} : (HOL.i2w 0 : HOL.word α) = HOL.n2w 0 := by
  rw [Aux.M12PartF.i2w_ofInt]; rfl

/-- a word with zero on the left -/
theorem bf_zero {α : Type} (op : asm.binop) (h : op = .Add ∨ op = .Or ∨ op = .Xor) (a : HOL.word α) :
    bf op (HOL.n2w 0) a = a := by
  rcases h with rfl | rfl | rfl <;> simp [bf]

theorem consts_eq (ls : List wordLang.exp) (h : EVERY is_const ls) :
    ls = (ls.map rm_const).map wordLang.exp.Const := by
  induction ls with
  | nil => rfl
  | cons x ls ih =>
    obtain ⟨h1, h2⟩ := h
    simp only [List.map_cons]
    rw [← ih h2]
    cases x <;> first | rfl | exact h1.elim

theorem int_op_some (op : asm.binop) (h : op ≠ .Sub) (ws : List Int) : ∃ i, int_op op ws = some i := by
  cases op with
  | Sub => exact (h rfl).elim
  | _ => cases ws <;> exact ⟨_, rfl⟩

theorem Vv_consts {α C F : Type} (s : state α C F) (op : asm.binop) (h : op ≠ .Sub)
    (ls : List wordLang.exp) (hc : EVERY is_const ls) :
    Vv s op ls = some (HOL.i2w (HOL.THE (int_op op (ls.map rm_const)))) := by
  rw [← the_words_Wv]
  conv => lhs; rw [consts_eq ls hc]
  generalize ls.map rm_const = ws
  have e : (ws.map wordLang.exp.Const).map (word_exp s) =
      ws.map (fun i => some (.Word (HOL.i2w i))) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, word_exp]
  rw [e, word_simpProof.the_words_int_thm]
  have k := word_simpProof.int_op_correct (α := α) op ws
  rw [word_op_eq op h] at k
  obtain ⟨i, hi⟩ := int_op_some op h ws
  rw [hi] at k ⊢
  simpa only [Option.map_some, HOL.THE] using k

/-- `the_words` only improves when the expressions do -/
theorem the_words_mono {β α : Type} (f g : β → Option (word_loc α)) (ls : List β)
    (h : ∀ x ∈ ls, ∀ v, f x = some v → g x = some v) (ws : List (HOL.word α))
    (hw : the_words (ls.map f) = some ws) : the_words (ls.map g) = some ws := by
  induction ls generalizing ws with
  | nil => exact hw
  | cons x ls ih =>
    simp only [List.map_cons] at hw ⊢
    cases hf : f x with
    | none => rw [hf] at hw; simp [the_words] at hw
    | some v =>
      rw [h x (List.mem_cons_self ..) v hf]
      rw [hf] at hw
      cases v with
      | Loc a b => simp [the_words] at hw
      | Word w =>
        rw [the_words_W] at hw ⊢
        cases ht : the_words (ls.map f) with
        | none => rw [ht] at hw; cases hw
        | some ys =>
          rw [ht] at hw
          rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) ys ht]
          exact hw

theorem word_exp_Op_mono {α C F : Type} (s : state α C F) (op : asm.binop)
    (f : wordLang.exp → wordLang.exp) (ls : List wordLang.exp)
    (h : ∀ x ∈ ls, ∀ v, word_exp s x = some v → word_exp s (f x) = some v) (v : word_loc α)
    (hv : word_exp s (.Op op ls) = some v) : word_exp s (.Op op (ls.map f)) = some v := by
  rw [word_exp] at hv ⊢
  cases hw : the_words (ls.map (word_exp s)) with
  | none => rw [hw] at hv; cases hv
  | some ws =>
    have := the_words_mono (word_exp s) (fun x => word_exp s (f x)) ls h ws hw
    rw [List.map_map, show (word_exp s ∘ f) = (fun x => word_exp s (f x)) from rfl, this]
    rw [hw] at hv
    exact hv

/-- a successful operation has a word value -/
theorem Op_some {α C F : Type} {s : state α C F} {op : asm.binop} (h : op ≠ .Sub)
    {ls : List wordLang.exp} {v : word_loc α} (hv : word_exp s (.Op op ls) = some v) :
    ∃ w, v = .Word w ∧ Vv s op ls = some w := by
  rw [word_exp_Op s op h] at hv
  obtain ⟨w, h1, h2⟩ := Option.map_eq_some_iff.mp hv
  exact ⟨w, h2.symm, h1⟩

theorem oc_some {α : Type} {op : asm.binop} {a b : Option (HOL.word α)} {w : HOL.word α}
    (h : oc op a b = some w) : ∃ x y, a = some x ∧ b = some y ∧ w = bf op x y := by
  cases a <;> cases b <;> simp [oc] at h
  exact ⟨_, _, rfl, rfl, h.symm⟩

/-- success of a binary operation -/
theorem op2 {α C F : Type} (s : state α C F) (op : asm.binop) (a b : wordLang.exp) (v : word_loc α) :
    word_exp s (.Op op [a,b]) = some v ↔ ∃ x y r, word_exp s a = some (.Word x) ∧
      word_exp s b = some (.Word y) ∧ word_op op [x,y] = some r ∧ v = .Word r := by
  simp only [word_exp, List.map_cons, List.map_nil]
  constructor
  · intro h
    cases ha : word_exp s a with
    | none => rw [ha] at h; simp [the_words] at h
    | some va =>
      cases va with
      | Loc _ _ => rw [ha] at h; simp [the_words] at h
      | Word x =>
        cases hb : word_exp s b with
        | none => rw [ha, hb] at h; simp [the_words] at h
        | some vb =>
          cases vb with
          | Loc _ _ => rw [ha, hb] at h; simp [the_words] at h
          | Word y =>
            rw [ha, hb] at h
            simp only [the_words] at h
            obtain ⟨r, h1, h2⟩ := Option.map_eq_some_iff.mp h
            exact ⟨x, y, r, rfl, rfl, h1, h2.symm⟩
  · rintro ⟨x, y, r, ha, hb, hr, rfl⟩
    rw [ha, hb]
    simp only [the_words, hr, Option.map_some]

end Aux.M13PartI
