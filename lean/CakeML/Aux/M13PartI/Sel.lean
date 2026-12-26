import CakeML.Aux.M13PartI.Exp
import CakeML.Aux.M13PartI.Exec

/-! Single steps of the code made by `inst_select_exp`. -/

open Classical
noncomputable section
namespace Aux.M13PartI
open HOL wordLang wordSem word_inst word_simp
open Aux.M12PartC

variable {α C F : Type}

/-- the program `p`, run with locals `loc`, puts `v` in `tar` and keeps what is below `temp` -/
def SE (temp tar : Nat) (s : state α C F) (loc : HOL.num_map (word_loc α)) (p : prog)
    (v : word_loc α) : Prop :=
  ∃ loc', evaluate (p, { s with locals := loc }) = (none, { s with locals := loc' }) ∧
    ∀ x, if x = tar then sptree.lookup x loc' = some v
      else if x < temp then sptree.lookup x loc' = sptree.lookup x s.locals else True

theorem SE_ins {temp tar : Nat} {s : state α C F} {loc : HOL.num_map (word_loc α)} {p : prog}
    {v : word_loc α} (hl : LR temp s.locals loc)
    (h : evaluate (p, { s with locals := loc }) =
      (none, set_var tar v { s with locals := loc })) : SE temp tar s loc p v := by
  refine ⟨sptree.insert tar v loc, h, ?_⟩
  intro x
  rw [Aux.lookup_insert]
  split
  · rfl
  · split
    · rename_i hx; exact (hl x hx).symm
    · trivial

theorem SE_seq {temp tar : Nat} {s : state α C F} {loc : HOL.num_map (word_loc α)} {p q : prog}
    {v v1 : word_loc α} (h : SE temp temp s loc p v1)
    (hq : ∀ loc1, LR temp s.locals loc1 → sptree.lookup temp loc1 = some v1 →
      SE temp tar s loc1 q v) : SE temp tar s loc (.Seq p q) v := by
  obtain ⟨loc1, h1, h2⟩ := h
  have a : LR temp s.locals loc1 := by
    intro x hx
    have := h2 x
    rw [if_neg (by omega), if_pos hx] at this
    exact this.symm
  have b := h2 temp
  rw [if_pos rfl] at b
  obtain ⟨loc2, h3, h4⟩ := hq loc1 a b
  refine ⟨loc2, ?_, h4⟩
  rw [ev_Seq, h1, if_pos rfl]
  exact h3

theorem SE_seq2 {temp tar : Nat} {s : state α C F} {loc : HOL.num_map (word_loc α)} {p q : prog}
    {v v1 v2 : word_loc α} (hl : LR temp s.locals loc) (ht : sptree.lookup temp loc = some v1)
    (h : SE (temp + 1) (temp + 1) { s with locals := loc } loc p v2)
    (hq : ∀ loc1, LR temp s.locals loc1 → sptree.lookup temp loc1 = some v1 →
      sptree.lookup (temp + 1) loc1 = some v2 → SE temp tar s loc1 q v) :
    SE temp tar s loc (.Seq p q) v := by
  obtain ⟨loc1, h1, h2⟩ := h
  have a : ∀ x, x < temp + 1 → sptree.lookup x loc1 = sptree.lookup x loc := by
    intro x hx
    have := h2 x
    rw [if_neg (by omega), if_pos hx] at this
    exact this
  have b := h2 (temp + 1)
  rw [if_pos rfl] at b
  obtain ⟨loc2, h3, h4⟩ := hq loc1
    (fun x hx => (hl x hx).trans (a x (by omega)).symm) ((a temp (by omega)).trans ht) b
  refine ⟨loc2, ?_, h4⟩
  have h1' : evaluate (p, { s with locals := loc }) = (none, { s with locals := loc1 }) := h1
  rw [ev_Seq, h1', if_pos rfl]
  exact h3

theorem SE_assign {temp tar : Nat} {s : state α C F} {loc : HOL.num_map (word_loc α)}
    {i : asm.inst} {v : word_loc α} (hl : LR temp s.locals loc) (e : wordLang.exp)
    (hi : inst i { s with locals := loc } = assign tar e { s with locals := loc })
    (he : word_exp { s with locals := loc } e = some v) : SE temp tar s loc (.Inst i) v := by
  apply SE_ins hl
  simp only [evaluate, hi, assign, he, Option.map_some]

theorem var_loc {s : state α C F} {loc : HOL.num_map (word_loc α)} {n : Nat} {v : word_loc α}
    (h : sptree.lookup n loc = some v) : word_exp { s with locals := loc } (.Var n) = some v := by
  simp only [word_exp]; exact h

theorem const_loc (s : state α C F) (w : Int) :
    word_exp s (.Const w) = some (.Word (HOL.i2w w)) := by
  simp only [word_exp]

theorem i2w_neg (w : Int) : (HOL.i2w (-w) : HOL.word α) = HOL.n2w 0 - HOL.i2w w := by
  rw [← i2w_zero, ← word_simpProof.i2w_sub, Int.zero_sub]

theorem add_as_sub (x : HOL.word α) (w : Int) (r : HOL.word α)
    (h : word_op .Add [x, HOL.i2w w] = some r) : word_op .Sub [x, HOL.i2w (-w)] = some r := by
  rw [← h, i2w_neg]
  simp only [word_op, List.foldr]
  congr 1
  simp [BitVec.sub_eq_add_neg]

/-- addresses with offset zero -/
theorem add_zero_off {s : state α C F} {e : wordLang.exp} {a : HOL.word α}
    (h : word_exp s e = some (.Word a)) : word_exp s (.Op .Add [e, .Const 0]) = some (.Word a) := by
  refine (op2 s .Add e (.Const 0) _).mpr ⟨a, HOL.n2w 0, a, h, ?_, ?_, rfl⟩
  · rw [const_loc, i2w_zero]
  · simp [word_op]

theorem Load_some {s : state α C F} {e : wordLang.exp} {v : word_loc α}
    (h : word_exp s (.Load e) = some v) :
    ∃ a, word_exp s e = some (.Word a) ∧ mem_load a s = some v := by
  simp only [word_exp] at h
  cases he : word_exp s e with
  | none => rw [he] at h; cases h
  | some x =>
    cases x with
    | Loc a b => rw [he] at h; cases h
    | Word a => rw [he] at h; exact ⟨a, rfl, h⟩

theorem shift2 (s : state α C F) (sh : ast.shift) (a b : wordLang.exp) (v : word_loc α) :
    word_exp s (.Shift sh a b) = some v ↔ ∃ x y r, word_exp s a = some (.Word x) ∧
      word_exp s b = some (.Word y) ∧ word_sh sh x (HOL.w2n y) = some r ∧ v = .Word r := by
  simp only [word_exp]
  constructor
  · intro h
    cases ha : word_exp s a with
    | none => rw [ha] at h; simp at h
    | some va =>
      cases va with
      | Loc _ _ => rw [ha] at h; simp at h
      | Word x =>
        cases hb : word_exp s b with
        | none => rw [ha, hb] at h; simp at h
        | some vb =>
          cases vb with
          | Loc _ _ => rw [ha, hb] at h; simp at h
          | Word y =>
            rw [ha, hb] at h
            obtain ⟨r, h1, h2⟩ := Option.map_eq_some_iff.mp h
            exact ⟨x, y, r, rfl, rfl, h1, h2.symm⟩
  · rintro ⟨x, y, r, ha, hb, hr, rfl⟩
    rw [ha, hb]
    simp only [hr, Option.map_some]

theorem word_sh_zero (sh : ast.shift) (x : HOL.word α) : word_sh sh x 0 = some x := by
  unfold word_sh
  cases sh <;> simp [HOL.word_lsl, HOL.word_lsr, HOL.word_asr, HOL.word_ror]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_rotateRight, Nat.shiftLeft_eq, Nat.mul_mod]

theorem i2w_w2n (x : HOL.word α) : (HOL.i2w (Int.ofNat (HOL.w2n x)) : HOL.word α) = x := by
  rw [Aux.M12PartF.i2w_ofInt]
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofInt _ ((BitVec.toNat x : Nat) : Int)).toNat = _
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt x.isLt

theorem num_unsigned (w : Int) :
    (int_unsigned (dimindex α) w).natAbs = HOL.w2n (HOL.i2w w : HOL.word α) := by
  rw [word_simpProof.int_unsigned_i2w (α := α)]
  exact Int.natAbs_natCast _

theorem the_words_len (xs : List (Option (word_loc α))) (ws : List (HOL.word α))
    (h : the_words xs = some ws) : ws.length = xs.length := by
  induction xs generalizing ws with
  | nil => simp only [the_words] at h; cases h; rfl
  | cons x xs ih =>
    cases x with
    | none => simp [the_words] at h
    | some v =>
      cases v with
      | Loc a b => simp [the_words] at h
      | Word w =>
        rw [the_words_W] at h
        obtain ⟨ys, h1, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [List.length_cons, ih ys h1]

theorem Sub_len {s : state α C F} {es : List wordLang.exp} {v : word_loc α}
    (h : word_exp s (.Op .Sub es) = some v) : es.length = 2 := by
  rw [word_exp] at h
  cases hw : the_words (es.map (word_exp s)) with
  | none => rw [hw] at h; cases h
  | some ws =>
    rw [hw] at h
    have hl := the_words_len _ _ hw
    rw [List.length_map] at hl
    rw [← hl]
    obtain ⟨r, h1, -⟩ := Option.map_eq_some_iff.mp h
    match ws, h1 with
    | [a, b], _ => rfl

theorem op_swap (s : state α C F) (op : asm.binop) (h : op ≠ .Sub) (a b : wordLang.exp) :
    word_exp s (.Op op [a, b]) = word_exp s (.Op op [b, a]) :=
  (Vv_eq h).mpr (Vv_perm s op h (List.Perm.swap b a []))

theorem is_curr {e : wordLang.exp} (h : is_Lookup_CurrHeap e) : e = .Lookup .CurrHeap := by
  unfold is_Lookup_CurrHeap at h
  split at h
  · rfl
  · exact h.elim

theorem every_mono {P Q : Nat → Prop} (hpq : ∀ x, P x → Q x) :
    ∀ e, every_var_exp P e → every_var_exp Q e
  | .Const _, _ => by simp only [every_var_exp]
  | .Var _, h => by simp only [every_var_exp] at h ⊢; exact hpq _ h
  | .Lookup _, _ => by simp only [every_var_exp]
  | .Load a, h => by simp only [every_var_exp] at h ⊢; exact every_mono hpq a h
  | .Op op es, h => by
      simp only [every_var_exp] at h ⊢
      exact fun e he => every_mono hpq e (h e he)
  | .Shift sh a b, h => by
      simp only [every_var_exp] at h ⊢
      exact ⟨every_mono hpq a h.1, every_mono hpq b h.2⟩
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem he; omega)

theorem sel_Load (bits : Nat) (c : asm.asm_config) (tar temp : Nat) (e : wordLang.exp)
    (h : ∀ e' w, e ≠ .Op .Add [e', .Const w]) :
    inst_select_exp bits c tar temp (.Load e) =
      .Seq (inst_select_exp bits c temp temp e) (.Inst (.Mem .Load tar (.Addr temp 0))) := by
  rw [inst_select_exp_pmatch]
  split
  · rename_i heq; cases heq; exact (h _ _ rfl).elim
  · rename_i heq; cases heq; rfl
  all_goals simp_all

/-- a load from the address in `temp` -/
theorem SE_load {temp tar : Nat} {s : state α C F} {loc : HOL.num_map (word_loc α)}
    {v : word_loc α} {a : HOL.word α} (off : Int) (hl : LR temp s.locals loc)
    (ha : word_exp { s with locals := loc } (.Op .Add [.Var temp, .Const off]) = some (.Word a))
    (hm : mem_load a s = some v) :
    SE temp tar s loc (.Inst (.Mem .Load tar (.Addr temp off))) v := by
  apply SE_ins hl
  have hm' : mem_load a { s with locals := loc } = some v := hm
  simp only [evaluate, inst, ha, hm', Option.map_some]

theorem SE_heap {temp tar : Nat} {s : state α C F} {loc : HOL.num_map (word_loc α)}
    {v : word_loc α} (op : asm.binop) (hl : LR temp s.locals loc)
    (h : word_exp { s with locals := loc } (.Op op [.Var temp, .Lookup .CurrHeap]) = some v) :
    SE temp tar s loc (.OpCurrHeap op tar temp) v := by
  apply SE_ins hl
  simp only [evaluate, h]

theorem SE_move {temp tar n : Nat} {s : state α C F} {loc : HOL.num_map (word_loc α)}
    {v : word_loc α} (hl : LR temp s.locals loc) (h : sptree.lookup n loc = some v) :
    SE temp tar s loc (.Move 0 [(tar, n)]) v := by
  apply SE_ins hl
  have hg : get_vars [n] { s with locals := loc } = some [v] := by
    have : get_var n { s with locals := loc } = some v := h
    simp only [get_vars, this]
  have hd : HOL.ALL_DISTINCT [tar] := (Aux.ALL_DISTINCT_iff _).mpr (by simp)
  simp only [evaluate, List.map_cons, List.map_nil, hg, if_pos hd]
  rfl

theorem lookup_heap (s : state α C F) (loc : HOL.num_map (word_loc α)) :
    word_exp { s with locals := loc } (.Lookup .CurrHeap) = word_exp s (.Lookup .CurrHeap) := by
  simp only [word_exp]; rfl

end Aux.M13PartI
