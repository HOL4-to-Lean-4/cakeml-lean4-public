import CakeML.Misc.Misc
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Semantics.SemanticPrimitives

open Classical
noncomputable section
namespace backendProps
open HOL misc backend_common

/- HOL4: unsafe_index_bound length_of [] = SOME NONE /\
  unsafe_index_bound length_of [witness] =
    OPTION_MAP SOME (length_of witness) /\
  unsafe_index_bound length_of _ = NONE -/
def unsafe_index_bound {α β : Type} (length_of : α → Option β) : List α → Option (Option β)
  | [] => some none
  | [witness] => OPTION_MAP some (length_of witness)
  | _ => none

/- HOL4: smallnum_app SmallAdd (i:int) j = SOME (INL (i + j)) /\
  smallnum_app SmallSub i j = SOME (INL (i - j)) /\
  smallnum_app SmallMult i j = SOME (INL (i * j)) /\
  smallnum_app SmallDiv i j =
    (if j = 0 then NONE else SOME (INL (i / j))) /\
  smallnum_app SmallMod i j =
    (if j = 0 then NONE else SOME (INL (i % j))) /\
  smallnum_app SmallLess i j = SOME (INR (i < j)) /\
  smallnum_app SmallLessEq i j = SOME (INR (i <= j)) /\
  smallnum_app SmallGreater i j = SOME (INR (i > j)) /\
  smallnum_app SmallGreaterEq i j = SOME (INR (i >= j)) /\
  smallnum_app SmallEqual i j = SOME (INR (i = j)) -/
def smallnum_app (op : smallnum_op) (i j : Int) : Option (Sum Int Prop) :=
  match op with
  | .SmallAdd => some (.inl (i + j))
  | .SmallSub => some (.inl (i - j))
  | .SmallMult => some (.inl (i * j))
  | .SmallDiv => if j = 0 then none else some (.inl (int_div i j))
  | .SmallMod => if j = 0 then none else some (.inl (int_mod i j))
  | .SmallLess => some (.inr (i < j))
  | .SmallLessEq => some (.inr (i ≤ j))
  | .SmallGreater => some (.inr (i > j))
  | .SmallGreaterEq => some (.inr (i ≥ j))
  | .SmallEqual => some (.inr (i = j))

/- HOL4: bounded_smallnum_app bound op i j =
    if semanticPrimitives$index_in_bounds bound i /\
       semanticPrimitives$index_in_bounds bound j then
      (case smallnum_app op i j of
       | NONE => NONE
       | SOME (INL n) => if semanticPrimitives$index_in_bounds bound n
                         then SOME (INL n) else NONE
       | SOME (INR b) => SOME (INR b))
    else NONE -/
def bounded_smallnum_app (bound : Option Nat) (op : smallnum_op) (i j : Int) : Option (Sum Int Prop) :=
  if semanticPrimitives.index_in_bounds bound i ∧ semanticPrimitives.index_in_bounds bound j then
    match smallnum_app op i j with
    | none => none
    | some (.inl n) => if semanticPrimitives.index_in_bounds bound n then some (.inl n) else none
    | some (.inr b) => some (.inr b)
  else none

/- HOL4: arch_smallnum_app aw op i j =
    if backend_common$is_smallnum aw i /\
       backend_common$is_smallnum aw j then
      (case smallnum_app op i j of
       | NONE => NONE
       | SOME (INL n) => if backend_common$is_smallnum aw n
                         then SOME (INL n) else NONE
       | SOME (INR b) => SOME (INR b))
    else NONE -/
def arch_smallnum_app (aw : asm.arch_width) (op : smallnum_op) (i j : Int) : Option (Sum Int Prop) :=
  if is_smallnum aw i ∧ is_smallnum aw j then
    match smallnum_app op i j with
    | none => none
    | some (.inl n) => if is_smallnum aw n then some (.inl n) else none
    | some (.inr b) => some (.inr b)
  else none

/- HOL4: semanticPrimitives$index_in_bounds NONE i ==>
  backend_common$is_smallnum aw i -/
theorem index_in_bounds_NONE_is_smallnum (i : Int) (aw : asm.arch_width) :
    semanticPrimitives.index_in_bounds none i → is_smallnum aw i := by
  rintro ⟨lo, hi⟩
  exact ⟨Int.le_trans (by cases aw <;> decide) lo,
    Int.lt_of_lt_of_le hi (by cases aw <;> decide)⟩

/- HOL4: bounded_smallnum_app NONE op i j = SOME r ==>
  arch_smallnum_app aw op i j = SOME r -/
theorem bounded_smallnum_app_arch (op : smallnum_op) (i j : Int) (r : Sum Int Prop)
    (aw : asm.arch_width) :
    bounded_smallnum_app none op i j = some r →
    arch_smallnum_app aw op i j = some r := by
  intro h
  unfold bounded_smallnum_app at h
  split at h
  · rename_i hin
    have mono := fun n => index_in_bounds_NONE_is_smallnum n aw
    unfold arch_smallnum_app
    rw [if_pos (And.intro (mono i hin.1) (mono j hin.2))]
    generalize smallnum_app op i j = result at h ⊢
    rcases result with _ | (n | b)
    · cases h
    · by_cases hn : semanticPrimitives.index_in_bounds none n
      · simp only [if_pos hn] at h
        simpa only [if_pos (mono n hn)] using h
      · simp [hn] at h
    · exact h
  · contradiction

/- HOL4: len <= len' /\ semanticPrimitives$index_in_bounds (SOME len) i ==>
  semanticPrimitives$index_in_bounds (SOME len') i -/
theorem index_in_bounds_mono (len len' : Nat) (i : Int) :
    len ≤ len' ∧ semanticPrimitives.index_in_bounds (some len) i →
    semanticPrimitives.index_in_bounds (some len') i := by
  simp only [semanticPrimitives.index_in_bounds]
  omega

/- HOL4: (!n. semanticPrimitives$index_in_bounds bound n ==>
       semanticPrimitives$index_in_bounds bound' n) /\
  bounded_smallnum_app bound op i j = SOME r ==>
  bounded_smallnum_app bound' op i j = SOME r -/
theorem bounded_smallnum_app_mono (bound bound' : Option Nat) (op : smallnum_op) (i j : Int)
    (r : Sum Int Prop) :
    (∀ n, semanticPrimitives.index_in_bounds bound n →
          semanticPrimitives.index_in_bounds bound' n) ∧
    bounded_smallnum_app bound op i j = some r →
    bounded_smallnum_app bound' op i j = some r := by
  rintro ⟨mono, h⟩
  unfold bounded_smallnum_app at h ⊢
  split at h
  · rename_i hin
    rw [if_pos (And.intro (mono i hin.1) (mono j hin.2))]
    generalize smallnum_app op i j = result at h ⊢
    rcases result with _ | (n | b)
    · cases h
    · by_cases hn : semanticPrimitives.index_in_bounds bound n
      · simp only [if_pos hn] at h
        simpa only [if_pos (mono n hn)] using h
      · simp [hn] at h
    · exact h
  · contradiction

/- HOL4: state_cc f cc =
    (\(state,cfg) prog.
       let (state1,prog1) = f state prog in
         case cc cfg prog1 of
         | NONE => NONE
         | SOME (code,data,cfg1) => SOME (code,data,state1,cfg1)) -/
def state_cc {σ τ ρ π α β γ δ : Type} (f : σ → α → τ × β)
    (cc : ρ → β → Option (γ × δ × π)) (sc : σ × ρ) (prog : α) : Option (γ × δ × τ × π) :=
  let (state1, prog1) := f sc.1 prog
  match cc sc.2 prog1 with
  | none => none
  | some (code, data, cfg1) => some (code, data, state1, cfg1)

/- HOL4: pure_cc f cc =
    (\cfg prog.
       let prog1 = f prog in
         cc cfg prog1) -/
def pure_cc {α β γ δ : Type} (f : α → β) (cc : γ → β → δ) (cfg : γ) (prog : α) :=
  cc cfg (f prog)

/- HOL4: state_co f co =
     (λn.
        (let
           ((state,cfg),progs) = co n ;
           (state1,progs) = f state progs
         in
           (cfg,progs))) -/
def state_co {ι σ τ ρ α β : Type} (f : σ → α → τ × β) (co : ι → (σ × ρ) × α) (n : ι) :=
  let ((st, cfg), progs) := co n
  (cfg, (f st progs).2)

/- HOL4: FST (state_co f co n) = SND(FST(co n)) -/
theorem FST_state_co {ι σ τ ρ α β : Type} (f : σ → α → τ × β) (co : ι → (σ × ρ) × α) (n : ι) :
    (state_co f co n).1 = (co n).1.2 := by rfl

/- HOL4: SND (state_co f co n) = SND (f (FST(FST(co n))) (SND(co n))) -/
theorem SND_state_co {ι σ τ ρ α β : Type} (f : σ → α → τ × β) (co : ι → (σ × ρ) × α) (n : ι) :
    (state_co f co n).2 = (f (co n).1.1 (co n).2).2 := by rfl

/- HOL4: the x y = case y of NONE => x | SOME z => z -/
theorem the_eqn {α : Type} (x : α) (y : Option α) :
    misc.the x y = (match y with | none => x | some z => z) := by
  cases y <;> rfl

/- HOL4: the F opt = (?x. (opt = SOME x) /\ x) -/
theorem the_F_eq (opt : Option Prop) :
    misc.the False opt ↔ ∃ x, opt = some x ∧ x := by
  cases opt with
  | none => simp [misc.the]
  | some p =>
    constructor
    · exact fun hp => ⟨p, rfl, hp⟩
    · rintro ⟨q, heq, hq⟩
      cases heq
      exact hq

/- HOL4: pure_co f = I ## f -/
def pure_co {α β γ : Type} (f : α → β) : γ × α → γ × β := PAIR_MAP I f

/- HOL4: SND (pure_co co x) = co (SND x) -/
theorem SND_pure_co {α β γ : Type} (co : α → β) (x : γ × α) :
    (pure_co co x).2 = co x.2 := by rfl

/- HOL4: FST (pure_co co x) = FST x -/
theorem FST_pure_co {α β γ : Type} (co : α → β) (x : γ × α) :
    (pure_co co x).1 = x.1 := by rfl

/- HOL4: pure_co f o pure_co g o co = pure_co (f o g) o co -/
theorem pure_co_comb_pure_co {ι ρ α β γ : Type} (f : β → γ) (g : α → β) (co : ι → ρ × α) :
    pure_co f ∘ pure_co g ∘ co = pure_co (f ∘ g) ∘ co := by rfl

/- HOL4: pure_co I = I -/
theorem pure_co_I {α γ : Type} :
    (pure_co I : γ × α → γ × α) = I := by rfl

/- HOL4: pure_cc I = I -/
theorem pure_cc_I {α γ δ : Type} :
    (pure_cc I : (γ → α → δ) → γ → α → δ) = I := by rfl

/- HOL4: oracle_monotonic (f : 'a -> 'b set) (R : 'b -> 'b -> bool) (S : 'b set)
    (orac : num -> 'a) =
    ((!i j x y. i < j /\ x IN f (orac i) /\ y IN f (orac j) ==> R x y)
        /\ (! i x y. x IN S /\ y IN f (orac i) ==> R x y)) -/
def oracle_monotonic {α β : Type} (f : α → set β) (R : β → β → Prop) (S : set β)
    (orac : Nat → α) : Prop :=
  (∀ i j x y, i < j ∧ x ∈ f (orac i) ∧ y ∈ f (orac j) → R x y) ∧
  (∀ i x y, x ∈ S ∧ y ∈ f (orac i) → R x y)

/- HOL4: oracle_monotonic f R S orac ⇒ ∀i j x y. i < j ∧ x ∈ f (orac i) ∧ y ∈ f (orac j) ⇒ R x y -/
theorem oracle_monotonic_step {α β : Type} (f : α → set β) (R : β → β → Prop)
    (S : set β) (orac : Nat → α) :
    oracle_monotonic f R S orac →
    ∀ (i j : Nat) (x y : β), i < j ∧ x ∈ f (orac i) ∧ y ∈ f (orac j) → R x y := by
  exact fun h => h.1

/- HOL4: oracle_monotonic f R S orac ⇒ ∀i x y. x ∈ S ∧ y ∈ f (orac i) ⇒ R x y -/
theorem oracle_monotonic_init {α β : Type} (f : α → set β) (R : β → β → Prop)
    (S : set β) (orac : Nat → α) :
    oracle_monotonic f R S orac →
    ∀ i x y, x ∈ S ∧ y ∈ f (orac i) → R x y := by
  exact fun h => h.2

/- HOL4: oracle_monotonic f R St orac ⇒
     ∀i j x y. x ∈ f (orac i) ∧ y ∈ f (orac j) ∧ i < j ⇒ R x y -/
theorem oracle_monotonic_step2 {α β : Type} (f : α → set β) (R : β → β → Prop)
    (St : set β) (orac : Nat → α) :
    oracle_monotonic f R St orac →
    ∀ i j x y, x ∈ f (orac i) ∧ y ∈ f (orac j) ∧ i < j → R x y := by
  rintro h i j x y ⟨hx, hy, hij⟩
  exact h.1 i j x y ⟨hij, hx, hy⟩

/- HOL4: ((St' ⊆ St) /\ (!n. f' (co' n) ⊆ f (co n))) ==>
  oracle_monotonic f R St co ==>
  oracle_monotonic f' R St' co' -/
theorem oracle_monotonic_subset {α β γ : Type} (St' St : set β) (f' : γ → set β)
    (co' : Nat → γ) (f : α → set β) (co : Nat → α) (R : β → β → Prop) :
    SUBSET St' St ∧ (∀ n, SUBSET (f' (co' n)) (f (co n))) →
    oracle_monotonic f R St co →
    oracle_monotonic f' R St' co' := by
  rintro ⟨hs, hf⟩ h
  constructor
  · rintro i j x y ⟨hij, hx, hy⟩
    exact h.1 i j x y ⟨hij, hf i x hx, hf j y hy⟩
  · rintro i x y ⟨hx, hy⟩
    exact h.2 i x y ⟨hs x hx, hf i y hy⟩

/- HOL4: ((St' ⊆ (IMAGE ((+) (i : num)) St ∪ count i)) /\
    (!n. f' (co' n) ⊆ (IMAGE ((+) i) (f (co n))))) ==>
  oracle_monotonic f (<) St co ==>
  oracle_monotonic f' (<) St' co' -/
theorem oracle_monotonic_shift_subset {α β : Type} (St' : set Nat) (i : Nat) (St : set Nat)
    (f' : β → set Nat) (co' : Nat → β) (f : α → set Nat) (co : Nat → α) :
    SUBSET St' (UNION (IMAGE (Nat.add i) St) (count i)) ∧
    (∀ n, SUBSET (f' (co' n)) (IMAGE (Nat.add i) (f (co n)))) →
    oracle_monotonic f (· < ·) St co →
    oracle_monotonic f' (· < ·) St' co' := by
  rintro ⟨hs, hf⟩ h
  constructor
  · rintro m n x y ⟨hmn, hx, hy⟩
    obtain ⟨a, rfl, ha⟩ := hf m x hx
    obtain ⟨b, rfl, hb⟩ := hf n y hy
    exact Nat.add_lt_add_left (h.1 m n a b ⟨hmn, ha, hb⟩) i
  · rintro n x y ⟨hx, hy⟩
    obtain ⟨b, rfl, hb⟩ := hf n y hy
    rcases hs x hx with ⟨a, rfl, ha⟩ | hlt
    · exact Nat.add_lt_add_left (h.2 n a b ⟨ha, hb⟩) i
    · exact Nat.lt_of_lt_of_le hlt (Nat.le_add_right i b)

/- HOL4: !i. (oracle_monotonic f R St co /\ i > 0 /\
    St' ⊆ f (co (i - 1)) ∪ St ==>
    oracle_monotonic f R St' (shift_seq i co)
  ) -/
theorem oracle_monotonic_shift_seq {α β : Type} (f : α → set β) (R : β → β → Prop)
    (St : set β) (co : Nat → α) (St' : set β) :
    ∀ i : Nat, oracle_monotonic f R St co ∧ i > 0 ∧
      SUBSET St' (UNION (f (co (i - 1))) St) →
      oracle_monotonic f R St' (shift_seq i co) := by
  rintro i ⟨h, hi, hs⟩
  constructor
  · rintro m n x y ⟨hmn, hx, hy⟩
    exact h.1 (m + i) (n + i) x y ⟨Nat.add_lt_add_right hmn i, hx, hy⟩
  · rintro n x y ⟨hx, hy⟩
    rcases hs x hx with hx' | hx'
    · exact h.1 (i - 1) (n + i) x y ⟨by omega, hx', hy⟩
    · exact h.2 (n + i) x y ⟨hx', hy⟩

/- HOL4: !i. oracle_monotonic f R St co /\ irreflexive R
    ==> DISJOINT St (f (co i)) -/
theorem oracle_monotonic_DISJOINT_init {α β : Type} (f : α → set β) (R : β → β → Prop)
    (St : set β) (co : Nat → α) :
    ∀ i, oracle_monotonic f R St co ∧ irreflexive R → DISJOINT St (f (co i)) := by
  rintro i ⟨h, hirr⟩
  funext x
  apply propext
  exact ⟨fun hx => hirr x (h.2 i x x hx), fun hx => False.elim hx⟩

/- HOL4: is_state_oracle compile_inc_f co =
    (!n. FST (FST (co (SUC n)))
        = FST (compile_inc_f (FST (FST (co n))) (SND (co n)))) -/
def is_state_oracle {σ ρ α β : Type} (compile_inc_f : σ → α → σ × β)
    (co : Nat → (σ × ρ) × α) : Prop :=
  ∀ n, (co (n + 1)).1.1 = (compile_inc_f (co n).1.1 (co n).2).1

/- HOL4: is_state_oracle compile_inc_f co =
  (is_state_oracle compile_inc_f (shift_seq 1 co) /\
        FST (FST (co 1)) = FST (compile_inc_f (FST (FST (co 0))) (SND (co 0)))) -/
theorem is_state_oracle_shift {σ ρ α β : Type} (compile_inc_f : σ → α → σ × β)
    (co : Nat → (σ × ρ) × α) :
    is_state_oracle compile_inc_f co ↔
    is_state_oracle compile_inc_f (shift_seq 1 co) ∧
    (co 1).1.1 = (compile_inc_f (co 0).1.1 (co 0).2).1 := by
  constructor
  · intro h
    exact ⟨fun n => h (n + 1), h 0⟩
  · rintro ⟨h, h0⟩ (_ | n)
    · exact h0
    · exact h n

/- HOL4: is_state_oracle compile_inc_f co ==>
  is_state_oracle compile_inc_f (shift_seq n co) -/
theorem is_state_oracle_shift_imp {σ ρ α β : Type} (compile_inc_f : σ → α → σ × β)
    (co : Nat → (σ × ρ) × α) (n : Nat) :
    is_state_oracle compile_inc_f co → is_state_oracle compile_inc_f (shift_seq n co) := by
  intro h i
  unfold shift_seq
  rw [Nat.add_right_comm i 1 n]
  exact h (i + n)

/- HOL4: !k. is_state_oracle compile_inc_f co ==>
  ?st oth_st prog. co k = ((st, oth_st), prog)
    /\ FST (FST (co (SUC k))) = FST (compile_inc_f st prog) -/
theorem is_state_oracle_k {σ ρ α β : Type} (compile_inc_f : σ → α → σ × β)
    (co : Nat → (σ × ρ) × α) :
    ∀ k, is_state_oracle compile_inc_f co →
      ∃ st oth_st prog, co k = ((st, oth_st), prog) ∧
        (co (k + 1)).1.1 = (compile_inc_f st prog).1 := by
  intro k h
  exact ⟨(co k).1.1, (co k).1.2, (co k).2, rfl, h k⟩

/- HOL4: syntax_to_full_oracle mk progs i = (mk progs i,progs i) -/
def syntax_to_full_oracle {ι α β : Type} (mk : (ι → α) → ι → β) (progs : ι → α) (i : ι) :=
  (mk progs i, progs i)

/- HOL4: state_orac_states f st progs 0 = st /\
  state_orac_states f st progs (SUC n) =
    FST (f (state_orac_states f st progs n) (progs n)) -/
def state_orac_states {σ α β : Type} (f : σ → α → σ × β) (st : σ) (progs : Nat → α) : Nat → σ
  | 0 => st
  | n + 1 => (f (state_orac_states f st progs n) (progs n)).1

/- HOL4: state_co_progs f st orac = let
    states = state_orac_states f st orac;
  in \i. SND (f (states i) (orac i)) -/
def state_co_progs {σ α β : Type} (f : σ → α → σ × β) (st : σ) (orac : Nat → α) :=
  let states := state_orac_states f st orac
  fun i => (f (states i) (orac i)).2

/- HOL4: add_state_co f st mk progs = let
    states = state_orac_states f st progs;
    next_progs = state_co_progs f st progs;
    next_orac = mk next_progs in
    (\i. (states i, next_orac i)) -/
def add_state_co {σ α β γ : Type} (f : σ → α → σ × β) (st : σ)
    (mk : (Nat → β) → Nat → γ) (progs : Nat → α) :=
  let states := state_orac_states f st progs
  let next_orac := mk (state_co_progs f st progs)
  fun i => (states i, next_orac i)

/- HOL4: state_co f (syntax_to_full_oracle (add_state_co f st mk) progs)
    = syntax_to_full_oracle mk (state_co_progs f st progs) -/
theorem state_co_add_state_co {σ α β γ : Type} (f : σ → α → σ × β) (st : σ)
    (mk : (Nat → β) → Nat → γ) (progs : Nat → α) :
    state_co f (syntax_to_full_oracle (add_state_co f st mk) progs) =
    syntax_to_full_oracle mk (state_co_progs f st progs) := by rfl

/- HOL4: pure_co_progs f (orac : num -> 'a) = f o orac -/
def pure_co_progs {α β : Type} (f : α → β) (orac : Nat → α) := f ∘ orac

/- HOL4: pure_co f o (syntax_to_full_oracle (mk o pure_co_progs f) progs) =
    syntax_to_full_oracle mk (pure_co_progs f progs) -/
theorem pure_co_syntax_to_full_oracle {α β γ : Type} (f : γ → β)
    (mk : (Nat → β) → Nat → α) (progs : Nat → γ) :
    pure_co f ∘ syntax_to_full_oracle (mk ∘ pure_co_progs f) progs =
    syntax_to_full_oracle mk (pure_co_progs f progs) := by rfl

/- HOL4: syntax_to_full_oracle (f o g o h) progs =
  syntax_to_full_oracle ((f o g) o h) progs -/
theorem syntax_to_full_oracle_o_assoc {α β γ δ ε : Type} (f : δ → α → β)
    (g : ε → δ) (h : (α → γ) → ε) (progs : α → γ) :
    syntax_to_full_oracle (f ∘ g ∘ h) progs =
    syntax_to_full_oracle ((f ∘ g) ∘ h) progs := by rfl

/- HOL4: oracle_monotonic (f o SND) R St (syntax_to_full_oracle mk progs) =
  oracle_monotonic (f o SND) R St (I syntax_to_full_oracle I progs) /\
  oracle_monotonic (a o b o c) = oracle_monotonic ((a o b) o c) -/
theorem oracle_monotonic_SND_syntax_to_full {α β γ δ ε ζ η : Type}
    (f : β → set γ) (R : γ → γ → Prop) (St : set γ)
    (mk : (Nat → β) → Nat → α) (progs : Nat → β)
    (a : ζ → set δ) (b : η → ζ) (c : ε → η) :
    (oracle_monotonic (f ∘ Prod.snd) R St (syntax_to_full_oracle mk progs) ↔
     oracle_monotonic (f ∘ Prod.snd) R St (I (@syntax_to_full_oracle Nat β β) I progs)) ∧
    oracle_monotonic (a ∘ b ∘ c) = oracle_monotonic ((a ∘ b) ∘ c) := by
  exact ⟨Iff.rfl, rfl⟩

/- HOL4: is_state_oracle f (syntax_to_full_oracle (add_state_co f st mk) progs) -/
theorem is_state_oracle_add_state_co {α β γ δ : Type} (f : α → β → α × γ) (st : α)
    (mk : (Nat → γ) → Nat → δ) (progs : Nat → β) :
    is_state_oracle f (syntax_to_full_oracle (add_state_co f st mk) progs) := by
  intro n
  rfl

/- HOL4: (∀progs mk f.
     pure_co f ∘ syntax_to_full_oracle (mk ∘ pure_co_progs f) progs = syntax_to_full_oracle mk (pure_co_progs f progs)) ∧
  (∀st progs mk f.
     state_co f (syntax_to_full_oracle (add_state_co f st mk) progs) =
     syntax_to_full_oracle mk (state_co_progs f st progs)) ∧
  (∀progs h g f. syntax_to_full_oracle (f ∘ g ∘ h) progs = syntax_to_full_oracle ((f ∘ g) ∘ h) progs) ∧
  (∀mk progs i. syntax_to_full_oracle mk progs i = (mk progs i,progs i)) ∧
  (∀progs mk f c b a St R.
     (oracle_monotonic (f ∘ SND) R St (syntax_to_full_oracle mk progs) ⇔
      oracle_monotonic (f ∘ SND) R St (I syntax_to_full_oracle I progs)) ∧
     oracle_monotonic (a ∘ b ∘ c) = oracle_monotonic ((a ∘ b) ∘ c)) ∧
  ∀st progs mk f. is_state_oracle f (syntax_to_full_oracle (add_state_co f st mk) progs) -/
theorem syntax_oracle_unpack {α β γ δ ε ζ η : Type} :
    (∀ (progs : Nat → γ) (mk : (Nat → β) → Nat → α) (f : γ → β),
      pure_co f ∘ syntax_to_full_oracle (mk ∘ pure_co_progs f) progs =
      syntax_to_full_oracle mk (pure_co_progs f progs)) ∧
    (∀ (st : γ) (progs : Nat → δ) (mk : (Nat → β) → Nat → α) (f : γ → δ → γ × β),
      state_co f (syntax_to_full_oracle (add_state_co f st mk) progs) =
      syntax_to_full_oracle mk (state_co_progs f st progs)) ∧
    (∀ (progs : α → γ) (h : (α → γ) → ε) (g : ε → δ) (f : δ → α → β),
      syntax_to_full_oracle (f ∘ g ∘ h) progs =
      syntax_to_full_oracle ((f ∘ g) ∘ h) progs) ∧
    (∀ (mk : (γ → β) → γ → α) (progs : γ → β) (i : γ),
      syntax_to_full_oracle mk progs i = (mk progs i, progs i)) ∧
    (∀ (progs : Nat → β) (mk : (Nat → β) → Nat → α) (f : β → set γ)
        (c : ε → η) (b : η → ζ) (a : ζ → set δ) (St : set γ) (R : γ → γ → Prop),
      (oracle_monotonic (f ∘ Prod.snd) R St (syntax_to_full_oracle mk progs) ↔
       oracle_monotonic (f ∘ Prod.snd) R St (I (@syntax_to_full_oracle Nat β β) I progs)) ∧
      oracle_monotonic (a ∘ b ∘ c) = oracle_monotonic ((a ∘ b) ∘ c)) ∧
    ∀ (st : α) (progs : Nat → β) (mk : (Nat → γ) → Nat → δ) (f : α → β → α × γ),
      is_state_oracle f (syntax_to_full_oracle (add_state_co f st mk) progs) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun progs mk f => pure_co_syntax_to_full_oracle f mk progs
  · exact fun st progs mk f => state_co_add_state_co f st mk progs
  · exact fun progs h g f => syntax_to_full_oracle_o_assoc f g h progs
  · exact fun _ _ _ => rfl
  · exact fun progs mk f c b a St R =>
      oracle_monotonic_SND_syntax_to_full f R St mk progs a b c
  · exact fun st progs mk f => is_state_oracle_add_state_co f st mk progs

/- HOL4: FST (add_state_co f st mk orac 0) = st -/
theorem FST_add_state_co_0 {σ α β γ : Type} (f : σ → α → σ × β) (st : σ)
    (mk : (Nat → β) → Nat → γ) (orac : Nat → α) :
    (add_state_co f st mk orac 0).1 = st := by rfl

/- HOL4: P st /\
  (! st prog st' prog'. f_inc st prog = (st', prog') /\ P st ==> P st') ==>
  P (state_orac_states f_inc st orac i) -/
theorem state_orac_states_inv {σ α β : Type} (P : σ → Prop) (st : σ)
    (f_inc : σ → α → σ × β) (orac : Nat → α) (i : Nat) :
    P st ∧ (∀ st prog st' prog', f_inc st prog = (st', prog') ∧ P st → P st') →
    P (state_orac_states f_inc st orac i) := by
  rintro ⟨h0, step⟩
  induction i with
  | zero => exact h0
  | succ i ih =>
    let s := state_orac_states f_inc st orac i
    exact step s (orac i) (f_inc s (orac i)).1 (f_inc s (orac i)).2 ⟨rfl, ih⟩

/- HOL4: !P n_f. P (FST (FST (orac 0))) /\
  (!x. x ∈ St ==> x < n_f (FST (FST (orac 0)))) /\
  (! st prog st' prog'. f_inc st prog = (st', prog') /\ P st ==>
    P st' /\ n_f st <= n_f st' /\
    (!cfg x. x ∈ f (cfg, prog') ==> n_f st <= x /\ x < n_f st')) /\
  is_state_oracle f_inc orac ==>
  oracle_monotonic f (<) (St : num set) (state_co f_inc orac) -/
theorem oracle_monotonic_state_with_inv {σ ρ α β : Type} (orac : Nat → (σ × ρ) × α)
    (St : set Nat) (f_inc : σ → α → σ × β) (f : ρ × β → set Nat) :
    ∀ (P : σ → Prop) (n_f : σ → Nat),
      P (orac 0).1.1 ∧
      (∀ x, x ∈ St → x < n_f (orac 0).1.1) ∧
      (∀ st prog st' prog', f_inc st prog = (st', prog') ∧ P st →
        P st' ∧ n_f st ≤ n_f st' ∧
        (∀ cfg x, x ∈ f (cfg, prog') → n_f st ≤ x ∧ x < n_f st')) ∧
      is_state_oracle f_inc orac →
      oracle_monotonic f (· < ·) St (state_co f_inc orac) := by
  rintro P n_f ⟨h0, hSt, step, horac⟩
  have transition (i : Nat) :
      f_inc (orac i).1.1 (orac i).2 =
        ((orac (i + 1)).1.1, (state_co f_inc orac i).2) := by
    rw [horac i] <;> rfl
  have inv (i : Nat) : P (orac i).1.1 := by
    induction i with
    | zero => exact h0
    | succ i ih => exact (step _ _ _ _ ⟨transition i, ih⟩).1
  have bounds (i : Nat) := (step _ _ _ _ ⟨transition i, inv i⟩).2
  have mono (i j : Nat) (hij : i ≤ j) : n_f (orac i).1.1 ≤ n_f (orac j).1.1 := by
    induction hij with
    | refl => exact Nat.le_refl _
    | step h ih => exact Nat.le_trans ih (bounds _).1
  constructor
  · rintro i j x y ⟨hij, hx, hy⟩
    have upper := ((bounds i).2 (orac i).1.2 x hx).2
    have lower := ((bounds j).2 (orac j).1.2 y hy).1
    exact Nat.lt_of_lt_of_le upper (Nat.le_trans (mono (i + 1) j hij) lower)
  · rintro i x y ⟨hx, hy⟩
    have lower := ((bounds i).2 (orac i).1.2 y hy).1
    exact Nat.lt_of_lt_of_le (hSt x hx) (Nat.le_trans (mono 0 i (Nat.zero_le i)) lower)

/- HOL4: !P n_f. f_inc st0 prog0 = (st, prog) /\ P st0 /\
  St ⊆ f (cfg, prog) /\ FST (FST (orac 0)) = st /\
  (! st prog st' prog'. f_inc st prog = (st', prog') /\ P st ==>
    P st' /\ n_f st <= n_f st' /\
    (!cfg x. x ∈ f (cfg, prog') ==> n_f st <= x /\ x < n_f st')) /\
  is_state_oracle f_inc orac ==>
  oracle_monotonic f (<) (St : num set) (state_co f_inc orac) -/
theorem oracle_monotonic_state_with_inv_init {σ ρ α β : Type} (f_inc : σ → α → σ × β)
    (st0 : σ) (prog0 : α) (st : σ) (prog : β) (St : set Nat) (f : ρ × β → set Nat)
    (cfg : ρ) (orac : Nat → (σ × ρ) × α) :
    ∀ (P : σ → Prop) (n_f : σ → Nat),
      f_inc st0 prog0 = (st, prog) ∧ P st0 ∧
      SUBSET St (f (cfg, prog)) ∧ (orac 0).1.1 = st ∧
      (∀ st prog st' prog', f_inc st prog = (st', prog') ∧ P st →
        P st' ∧ n_f st ≤ n_f st' ∧
        (∀ cfg x, x ∈ f (cfg, prog') → n_f st ≤ x ∧ x < n_f st')) ∧
      is_state_oracle f_inc orac →
      oracle_monotonic f (· < ·) St (state_co f_inc orac) := by
  rintro P n_f ⟨hinc, h0, hs, heq, step, horac⟩
  obtain ⟨hp, _, hb⟩ := step _ _ _ _ ⟨hinc, h0⟩
  apply oracle_monotonic_state_with_inv orac St f_inc f P n_f
  refine ⟨heq.symm ▸ hp, ?_, step, horac⟩
  intro x hx
  rw [heq]
  exact (hb cfg x (hs x hx)).2

/- HOL4: ∀n_f.
    (∀x. x ∈ St ⇒ x < n_f (FST (FST (orac 0)))) ∧
    (∀st prog st' prog'.
       f_inc st prog = (st',prog') ⇒ n_f st ≤ n_f st' ∧ ∀cfg x. x ∈ f (cfg,prog') ⇒ n_f st ≤ x ∧ x < n_f st') ∧
    is_state_oracle f_inc orac ⇒
    oracle_monotonic f $< St (state_co f_inc orac) -/
theorem oracle_monotonic_state {σ ρ α β : Type} (St : set Nat) (orac : Nat → (σ × ρ) × α)
    (f_inc : σ → α → σ × β) (f : ρ × β → set Nat) :
    ∀ n_f : σ → Nat,
      (∀ x, x ∈ St → x < n_f (orac 0).1.1) ∧
      (∀ st prog st' prog', f_inc st prog = (st', prog') →
        n_f st ≤ n_f st' ∧
        (∀ cfg x, x ∈ f (cfg, prog') → n_f st ≤ x ∧ x < n_f st')) ∧
      is_state_oracle f_inc orac →
      oracle_monotonic f (· < ·) St (state_co f_inc orac) := by
  rintro n_f ⟨hSt, step, horac⟩
  apply oracle_monotonic_state_with_inv orac St f_inc f (fun _ => True) n_f
  exact ⟨trivial, hSt, fun s p s' p' h => ⟨trivial, step s p s' p' h.1⟩, horac⟩

/- HOL4: ∀n_f.
    f_inc st0 prog0 = (st,prog) ∧ St ⊆ f (cfg,prog) ∧ FST (FST (orac 0)) = st ∧
    (∀st prog st' prog'.
       f_inc st prog = (st',prog') ⇒ n_f st ≤ n_f st' ∧ ∀cfg x. x ∈ f (cfg,prog') ⇒ n_f st ≤ x ∧ x < n_f st') ∧
    is_state_oracle f_inc orac ⇒
    oracle_monotonic f $< St (state_co f_inc orac) -/
theorem oracle_monotonic_state_init {σ ρ α β : Type} (f_inc : σ → α → σ × β)
    (st0 : σ) (prog0 : α) (st : σ) (prog : β) (St : set Nat) (f : ρ × β → set Nat)
    (cfg : ρ) (orac : Nat → (σ × ρ) × α) :
    ∀ n_f : σ → Nat,
      f_inc st0 prog0 = (st, prog) ∧
      SUBSET St (f (cfg, prog)) ∧ (orac 0).1.1 = st ∧
      (∀ st prog st' prog', f_inc st prog = (st', prog') →
        n_f st ≤ n_f st' ∧
        (∀ cfg x, x ∈ f (cfg, prog') → n_f st ≤ x ∧ x < n_f st')) ∧
      is_state_oracle f_inc orac →
      oracle_monotonic f (· < ·) St (state_co f_inc orac) := by
  rintro n_f ⟨hinc, hs, heq, step, horac⟩
  apply oracle_monotonic_state_with_inv_init f_inc st0 prog0 st prog St f cfg orac
    (fun _ => True) n_f
  exact ⟨hinc, trivial, hs, heq, fun s p s' p' h => ⟨trivial, step s p s' p' h.1⟩, horac⟩

/- HOL4: restrict_zero (labels : num # num -> bool) =
    {l | l ∈ labels ∧ SND l = 0} -/
def restrict_zero (labels : set (Nat × Nat)) : set (Nat × Nat) := fun l => l ∈ labels ∧ l.2 = 0

/- HOL4: restrict_nonzero (labels : num # num -> bool) =
    {l | l ∈ labels ∧ SND l ≠ 0} -/
def restrict_nonzero (labels : set (Nat × Nat)) : set (Nat × Nat) := fun l => l ∈ labels ∧ l.2 ≠ 0

/- HOL4: restrict_nonzero l ⊆ l -/
theorem restrict_nonzero_SUBSET (l : set (Nat × Nat)) :
    SUBSET (restrict_nonzero l) l := by
  exact fun _ hx => hx.1

/- HOL4: s ⊆ t ⇒
  restrict_nonzero s ⊆ t -/
theorem restrict_nonzero_SUBSET_left (s t : set (Nat × Nat)) :
    SUBSET s t → SUBSET (restrict_nonzero s) t := by
  exact fun h x hx => h x hx.1

/- HOL4: restrict_nonzero s ⊆ a ∪ b ⇒
  restrict_nonzero s ⊆ restrict_nonzero a ∪ b -/
theorem restrict_nonzero_left_union (s a b : set (Nat × Nat)) :
    SUBSET (restrict_nonzero s) (UNION a b) →
    SUBSET (restrict_nonzero s) (UNION (restrict_nonzero a) b) := by
  intro h x hx
  rcases h x hx with ha | hb
  · exact Or.inl ⟨ha, hx.2⟩
  · exact Or.inr hb

/- HOL4: restrict_nonzero s ⊆ a ∪ b ⇒
  restrict_nonzero s ⊆ a ∪ restrict_nonzero b -/
theorem restrict_nonzero_right_union (s a b : set (Nat × Nat)) :
    SUBSET (restrict_nonzero s) (UNION a b) →
    SUBSET (restrict_nonzero s) (UNION a (restrict_nonzero b)) := by
  intro h x hx
  rcases h x hx with ha | hb
  · exact Or.inl ha
  · exact Or.inr ⟨hb, hx.2⟩

/- HOL4: s ⊆ t ⇒
  restrict_nonzero s ⊆ restrict_nonzero t -/
theorem restrict_nonzero_mono (s t : set (Nat × Nat)) :
    SUBSET s t → SUBSET (restrict_nonzero s) (restrict_nonzero t) := by
  exact fun h x hx => ⟨h x hx.1, hx.2⟩

/- HOL4: restrict_nonzero(BIGUNION ss) = BIGUNION (IMAGE restrict_nonzero ss) -/
theorem restrict_nonzero_BIGUNION (ss : set (set (Nat × Nat))) :
    restrict_nonzero (BIGUNION ss) = BIGUNION (IMAGE restrict_nonzero ss) := by
  funext x
  apply propext
  constructor
  · rintro ⟨⟨s, hs, hx⟩, hn⟩
    exact ⟨restrict_nonzero s, ⟨s, rfl, hs⟩, hx, hn⟩
  · rintro ⟨_, ⟨s, rfl, hs⟩, hx, hn⟩
    exact ⟨⟨s, hs, hx⟩, hn⟩

/- HOL4: option_le _ NONE = T /\
  option_le NONE (SOME _) = F /\
  option_le (SOME n1) (SOME n2) = (n1 <= n2:num) -/
def option_le : Option Nat → Option Nat → Prop
  | _, none => True
  | none, some _ => False
  | some n1, some n2 => n1 ≤ n2

/- HOL4: !x. option_le x x -/
theorem option_le_refl : ∀ x, option_le x x := by
  intro x
  cases x <;> simp [option_le]

/- HOL4: option_le (SOME 0) x -/
theorem option_le_SOME_0 (x : Option Nat) : option_le (some 0) x := by
  cases x <;> simp [option_le]

/- HOL4: !x y z. option_le x y /\ option_le y z ==> option_le x z -/
theorem option_le_trans :
    ∀ x y z, option_le x y ∧ option_le y z → option_le x z := by
  intro x y z
  cases x <;> cases y <;> cases z <;> simp [option_le] <;> omega

/- HOL4: option_le (OPTION_MAP2 MAX n m) x ⇔ option_le n x /\ option_le m x -/
theorem option_le_max (n m x : Option Nat) :
    option_le (OPTION_MAP2 MAX n m) x ↔ option_le n x ∧ option_le m x := by
  cases n <;> cases m <;> cases x <;> simp [OPTION_MAP2, option_le, MAX]
  split <;> omega

/- HOL4: option_le x (OPTION_MAP2 MAX n m) ⇔ option_le x n \/ option_le x m -/
theorem option_le_max_right (x n m : Option Nat) :
    option_le x (OPTION_MAP2 MAX n m) ↔ option_le x n ∨ option_le x m := by
  cases x <;> cases n <;> cases m <;> simp [OPTION_MAP2, option_le, MAX]
  split <;> omega

/- HOL4: OPTION_MAP2 ($+) (n:num option) m = OPTION_MAP2 ($+) m n -/
theorem option_add_comm (n m : Option Nat) :
    OPTION_MAP2 Nat.add n m = OPTION_MAP2 Nat.add m n := by
  cases n <;> cases m <;> simp [OPTION_MAP2, Nat.add_comm]

/- HOL4: OPTION_MAP2 ($+) (n:num option) (OPTION_MAP2 ($+) m p)
  = OPTION_MAP2 ($+) (OPTION_MAP2 ($+) n m) p -/
theorem option_add_assoc (n m p : Option Nat) :
    OPTION_MAP2 Nat.add n (OPTION_MAP2 Nat.add m p) =
    OPTION_MAP2 Nat.add (OPTION_MAP2 Nat.add n m) p := by
  cases n <;> cases m <;> cases p <;> simp [OPTION_MAP2, Nat.add_assoc]

/- HOL4: (option_le (OPTION_MAP2 $+ n m) (OPTION_MAP2 $+ n p)
   <=> (n = NONE \/ option_le m p)) /\
  (option_le (OPTION_MAP2 $+ n m) (OPTION_MAP2 $+ p n)
   <=> (n = NONE \/ option_le m p)) /\
  (option_le (OPTION_MAP2 $+ n m) (OPTION_MAP2 $+ p m)
   <=> (m = NONE \/ option_le n p)) /\
  (option_le (OPTION_MAP2 $+ n m) (OPTION_MAP2 $+ m p)
   <=> (m = NONE \/ option_le n p)) -/
theorem option_le_eq_eqns (n m p : Option Nat) :
    (option_le (OPTION_MAP2 Nat.add n m) (OPTION_MAP2 Nat.add n p) ↔
      n = none ∨ option_le m p) ∧
    (option_le (OPTION_MAP2 Nat.add n m) (OPTION_MAP2 Nat.add p n) ↔
      n = none ∨ option_le m p) ∧
    (option_le (OPTION_MAP2 Nat.add n m) (OPTION_MAP2 Nat.add p m) ↔
      m = none ∨ option_le n p) ∧
    (option_le (OPTION_MAP2 Nat.add n m) (OPTION_MAP2 Nat.add m p) ↔
      m = none ∨ option_le n p) := by
  cases n <;> cases m <;> cases p <;> simp [OPTION_MAP2, option_le] <;> omega

/- HOL4: (OPTION_MAP2 $+ n (OPTION_MAP2 MAX m p) =
   OPTION_MAP2 MAX (OPTION_MAP2 $+ n m) (OPTION_MAP2 $+ n p)) /\
  (OPTION_MAP2 $+ (OPTION_MAP2 MAX m p) n =
   OPTION_MAP2 MAX (OPTION_MAP2 $+ m n) (OPTION_MAP2 $+ p n)) -/
theorem option_map2_max_add (n m p : Option Nat) :
    (OPTION_MAP2 Nat.add n (OPTION_MAP2 MAX m p) =
      OPTION_MAP2 MAX (OPTION_MAP2 Nat.add n m) (OPTION_MAP2 Nat.add n p)) ∧
    (OPTION_MAP2 Nat.add (OPTION_MAP2 MAX m p) n =
      OPTION_MAP2 MAX (OPTION_MAP2 Nat.add m n) (OPTION_MAP2 Nat.add p n)) := by
  cases n <;> cases m <;> cases p <;> simp [OPTION_MAP2, MAX]
  split <;> omega

/- HOL4: option_le n (OPTION_MAP2 $+ n m) -/
theorem option_le_add (n m : Option Nat) :
    option_le n (OPTION_MAP2 Nat.add n m) := by
  cases n <;> cases m <;> simp [option_le, OPTION_MAP2]

/- HOL4: OPTION_MAP2 MAX x y = OPTION_MAP2 MAX y x -/
theorem OPTION_MAP2_MAX_COMM (x y : Option Nat) :
    OPTION_MAP2 MAX x y = OPTION_MAP2 MAX y x := by
  cases x <;> cases y <;> simp [OPTION_MAP2, MAX]
  split <;> split <;> omega

/- HOL4: OPTION_MAP2 MAX x (OPTION_MAP2 MAX y z) =
  OPTION_MAP2 MAX (OPTION_MAP2 MAX x y) z -/
theorem OPTION_MAP2_MAX_ASSOC (x y z : Option Nat) :
    OPTION_MAP2 MAX x (OPTION_MAP2 MAX y z) =
    OPTION_MAP2 MAX (OPTION_MAP2 MAX x y) z := by
  cases x <;> cases y <;> cases z <;> simp [OPTION_MAP2, MAX]
  grind

end backendProps
