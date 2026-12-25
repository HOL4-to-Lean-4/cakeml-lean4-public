import CakeML.Aux.M12PartC.Clock
import CakeML.Misc.Misc

/-! Facts about lists of epochs. The definitions repeat those of `wordProps`, which imports this file. -/

open Classical
noncomputable section
namespace Aux.M12PartC

variable {β γ : Type}

/-- the content of `wordProps.epoch_append` -/
def ea (t1 t2 : List (List β)) : List (List β) :=
  HOL.FRONT t1 ++ [HOL.LAST t1 ++ HOL.HD t2] ++ HOL.TL t2

/-- the content of `wordProps.epoch_prefix` -/
def epf (tr : List (List β)) (e : Nat) (a : Nat → β) : Prop :=
  e < tr.length → ∀ k, k < (tr[e]!).length → (tr[e]?.bind (fun xs => xs[k]?)) = some (a k)

/-- the content of `wordProps.trace_agrees` -/
def tag (tr : List (List β)) (po : Nat → Nat → β) : Prop := ∀ e, epf tr e (po e)

/-- the content of `wordProps.ptr_eq_trace_prefix` -/
def tpf (tr1 tr2 : List (List β)) : Prop :=
  tr1.length ≤ tr2.length ∧
  (∀ e, e + 1 < tr1.length → HOL.EL e tr2 = HOL.EL e tr1) ∧
  (tr1 ≠ [] → HOL.isPREFIX (HOL.LAST tr1) (HOL.EL (tr1.length - 1) tr2))

/-- `wordProps.drop_trace` without recursion -/
def dtr (tr : List (List β)) (po : Nat → Nat → γ) : Nat → Nat → γ := fun e k =>
  if tr = [] then po e k
  else if e = 0 then po (tr.length - 1) (k + (tr.getLast?.getD []).length) else po (tr.length - 1 + e) k

theorem last_snoc (xs : List β) (b : β) (h : xs ++ [b] ≠ []) : (xs ++ [b]).getLast h = b := by simp

theorem ea_eq' (xs : List (List β)) (b : List β) (t : List (List β)) :
    ea (xs ++ [b]) t = xs ++ (b ++ HOL.HD t) :: HOL.TL t := by
  unfold ea
  rw [Aux.FRONT_eq, Aux.LAST_eq _ (by simp), List.dropLast_concat, last_snoc]
  simp

theorem ea_eq (xs : List (List β)) (b c : List β) (ys : List (List β)) :
    ea (xs ++ [b]) (c :: ys) = xs ++ (b ++ c) :: ys := ea_eq' xs b (c :: ys)

theorem ea_ne (t1 t2 : List (List β)) : ea t1 t2 ≠ [] := by
  intro h
  have := congrArg List.length h
  simp [ea] at this

theorem ne_snoc {l : List β} (h : l ≠ []) : ∃ xs b, l = xs ++ [b] :=
  (Aux.eq_nil_or_snoc l).resolve_left h

theorem ne_cons {l : List β} (h : l ≠ []) : ∃ b xs, l = b :: xs := by
  cases l with
  | nil => exact (h rfl).elim
  | cons b xs => exact ⟨b, xs, rfl⟩

theorem ea_len {t1 t2 : List (List β)} (h1 : t1 ≠ []) (h2 : t2 ≠ []) :
    (ea t1 t2).length = t1.length + t2.length - 1 := by
  obtain ⟨xs, b, rfl⟩ := ne_snoc h1
  obtain ⟨c, ys, rfl⟩ := ne_cons h2
  rw [ea_eq]
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

theorem ea_short {t1 t2 : List (List β)} {n : Nat} (h1 : t1 ≠ []) (h2 : t2 ≠ [])
    (h : t1.length ≤ n + 1) : (ea t1 t2).take (n + 1) = ea t1 (t2.take (n + 2 - t1.length)) := by
  obtain ⟨xs, b, rfl⟩ := ne_snoc h1
  obtain ⟨c, ys, rfl⟩ := ne_cons h2
  simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢
  obtain ⟨m, hm⟩ : ∃ m, n = xs.length + m := ⟨n - xs.length, by omega⟩
  subst hm
  rw [show xs.length + m + 2 - (xs.length + (0 + 1)) = m + 1 from by omega, List.take_succ_cons,
    ea_eq, ea_eq, List.take_append, List.take_of_length_le (by omega),
    show xs.length + m + 1 - xs.length = m + 1 from by omega, List.take_succ_cons]

theorem ea_long {t1 t2 : List (List β)} {n : Nat} (h1 : t1 ≠ [])
    (h : n + 2 ≤ t1.length) : (ea t1 t2).take (n + 1) = t1.take (n + 1) := by
  obtain ⟨xs, b, rfl⟩ := ne_snoc h1
  simp only [List.length_append, List.length_cons, List.length_nil] at h
  rw [ea_eq', List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]

/-! ### Prefixes -/

theorem tpf_iff (t1 t2 : List (List β)) :
    tpf t1 t2 ↔ t1 = [] ∨ ∃ xs b c ys, t1 = xs ++ [b] ∧ t2 = xs ++ c :: ys ∧ b <+: c := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    rcases Aux.eq_nil_or_snoc t1 with h | ⟨xs, b, rfl⟩
    · exact Or.inl h
    refine Or.inr ⟨xs, b, ?_⟩
    have h3 := h3 (by simp)
    rw [Aux.LAST_eq _ (by simp), last_snoc, Aux.isPREFIX_iff] at h3
    simp only [List.length_append, List.length_cons, List.length_nil] at h1 h2 h3
    rw [show xs.length + (0 + 1) - 1 = xs.length from by omega, Aux.EL_eq _ _ (by omega)] at h3
    refine ⟨t2[xs.length], t2.drop (xs.length + 1), rfl, ?_, h3⟩
    have e : t2.take xs.length = xs := by
      apply List.ext_getElem
      · rw [List.length_take]; omega
      · intro i hi hi'
        have := h2 i (by omega)
        rw [Aux.EL_eq _ _ (by omega), Aux.EL_eq _ _ (by simp; omega)] at this
        rw [List.getElem_take, this, List.getElem_append_left hi']
    calc t2 = t2.take xs.length ++ t2.drop xs.length := (List.take_append_drop _ _).symm
      _ = xs ++ t2[xs.length] :: t2.drop (xs.length + 1) := by
        rw [e, List.drop_eq_getElem_cons (by omega)]
  · rintro (rfl | ⟨xs, b, c, ys, rfl, rfl, h⟩)
    · exact ⟨Nat.zero_le _, fun e h => absurd h (Nat.not_lt_zero _), fun h => (h rfl).elim⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · intro e he
      simp only [List.length_append, List.length_cons, List.length_nil] at he
      rw [Aux.EL_eq _ _ (by simp; omega), Aux.EL_eq _ _ (by simp; omega),
        List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
    · intro _
      rw [Aux.LAST_eq _ (by simp), last_snoc, Aux.isPREFIX_iff]
      simp only [List.length_append, List.length_cons, List.length_nil]
      rw [show xs.length + (0 + 1) - 1 = xs.length from by omega, Aux.EL_eq _ _ (by simp)]
      simpa using h

theorem tpf_refl (t : List (List β)) : tpf t t := by
  rw [tpf_iff]
  rcases Aux.eq_nil_or_snoc t with h | ⟨xs, b, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨xs, b, b, [], rfl, rfl, List.prefix_refl _⟩

theorem tpf_trans {t1 t2 t3 : List (List β)} (h1 : tpf t1 t2) (h2 : tpf t2 t3) : tpf t1 t3 := by
  rw [tpf_iff] at *
  rcases h1 with h | ⟨xs, b, c, ys, rfl, rfl, h⟩
  · exact Or.inl h
  rcases h2 with h2 | ⟨xs', b', c', ys', e, rfl, h'⟩
  · simp at h2
  refine Or.inr ⟨xs, b, ?_⟩
  rcases Aux.eq_nil_or_snoc ys with rfl | ⟨zs, d, rfl⟩
  · obtain ⟨e1, e2⟩ := List.append_inj' e rfl
    subst e1
    injection e2 with e2
    subst e2
    exact ⟨c', ys', rfl, rfl, List.IsPrefix.trans h h'⟩
  · have e : (xs ++ c :: zs) ++ [d] = xs' ++ [b'] := by rw [← e]; simp
    obtain ⟨rfl, e⟩ := List.append_inj' e rfl
    exact ⟨c, zs ++ c' :: ys', rfl, by simp, h⟩

theorem tpf_ne {t1 t2 : List (List β)} (h1 : t1 ≠ []) (h : tpf t1 t2) : t2 ≠ [] := by
  rw [tpf_iff] at h
  rcases h with h | ⟨xs, b, c, ys, rfl, rfl, h⟩
  · exact (h1 h).elim
  · simp

theorem tpf_ea {t1 t2 : List (List β)} (h1 : t1 ≠ []) (h2 : t2 ≠ []) : tpf t1 (ea t1 t2) := by
  obtain ⟨xs, b, rfl⟩ := ne_snoc h1
  obtain ⟨c, ys, rfl⟩ := ne_cons h2
  rw [ea_eq, tpf_iff]
  exact Or.inr ⟨xs, b, b ++ c, ys, rfl, rfl, List.prefix_append _ _⟩

theorem tpf_cong {t1 t2 t3 : List (List β)} (h1 : t1 ≠ []) (h2 : t2 ≠ []) (h : tpf t2 t3) :
    tpf (ea t1 t2) (ea t1 t3) := by
  obtain ⟨xs, b, rfl⟩ := ne_snoc h1
  rw [tpf_iff] at h ⊢
  rcases h with h | ⟨xs', b', c, ys, rfl, rfl, h⟩
  · exact (h2 h).elim
  right
  cases xs' with
  | nil =>
    exact ⟨xs, b ++ b', b ++ c, ys, ea_eq _ _ _ _, ea_eq _ _ _ _, (List.prefix_append_right_inj _).2 h⟩
  | cons d ds =>
    refine ⟨xs ++ (b ++ d) :: ds, b', c, ys, ?_, ?_, h⟩
    · exact (ea_eq _ _ _ _).trans (by simp)
    · exact (ea_eq _ _ _ _).trans (by simp)

theorem tpf_get {t1 t2 : List (List β)} (h : tpf t1 t2) {e : Nat} {l : List β} (hl : t1[e]? = some l) :
    ∃ l', t2[e]? = some l' ∧ l <+: l' := by
  rw [tpf_iff] at h
  rcases h with rfl | ⟨xs, b, c, ys, rfl, rfl, h⟩
  · simp at hl
  rw [List.getElem?_append] at hl ⊢
  by_cases h1 : e < xs.length
  · rw [if_pos h1] at hl ⊢
    exact ⟨l, hl, List.prefix_refl _⟩
  · rw [if_neg h1] at hl ⊢
    cases h2 : e - xs.length with
    | zero => rw [h2] at hl; cases hl; exact ⟨c, rfl, h⟩
    | succ => rw [h2] at hl; simp at hl

/-! ### Agreement -/

theorem epf_iff (tr : List (List β)) (e : Nat) (a : Nat → β) :
    epf tr e a ↔ ∀ l, tr[e]? = some l → ∀ k x, l[k]? = some x → x = a k := by
  unfold epf
  constructor
  · intro h l hl k x hx
    obtain ⟨he, h1⟩ := List.getElem?_eq_some_iff.1 hl
    obtain ⟨hk, h2⟩ := List.getElem?_eq_some_iff.1 hx
    have := h he k (by rw [getElem!_pos tr e he, h1]; exact hk)
    rw [hl] at this
    exact Option.some.inj (hx.symm.trans this)
  · intro h he k hk
    rw [getElem!_pos tr e he] at hk
    have h1 := h tr[e] (List.getElem?_eq_getElem he) k _ (List.getElem?_eq_getElem hk)
    rw [List.getElem?_eq_getElem he]
    show (tr[e])[k]? = _
    rw [List.getElem?_eq_getElem hk, h1]

theorem tag_iff (tr : List (List β)) (po : Nat → Nat → β) :
    tag tr po ↔ ∀ e l, tr[e]? = some l → ∀ k x, l[k]? = some x → x = po e k :=
  forall_congr' fun e => epf_iff tr e (po e)

theorem prefix_get {l l' : List β} (h : l <+: l') {k : Nat} {x : β} (hx : l[k]? = some x) :
    l'[k]? = some x := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1]; exact hx

theorem tag_mono {t1 t2 : List (List β)} {po : Nat → Nat → β} (h : tpf t1 t2) (ht : tag t2 po) :
    tag t1 po := by
  rw [tag_iff] at *
  intro e l hl k x hx
  obtain ⟨l', h1, h2⟩ := tpf_get h hl
  exact ht e l' h1 k x (prefix_get h2 hx)

theorem dtr_snoc (xs : List (List β)) (b : List β) (po : Nat → Nat → γ) :
    dtr (xs ++ [b]) po = fun e k => if e = 0 then po xs.length (k + b.length) else po (xs.length + e) k := by
  funext e k
  simp [dtr]

theorem dtr_nil (po : Nat → Nat → γ) : dtr ([] : List (List β)) po = po := rfl

theorem tag_ea1 {t1 t2 : List (List β)} {po : Nat → Nat → β} (h1 : t1 ≠ []) (h2 : t2 ≠ [])
    (h : tag (ea t1 t2) po) : tag t1 po := tag_mono (tpf_ea h1 h2) h

theorem tag_ea2 {t1 t2 : List (List β)} {po : Nat → Nat → β} (h1 : t1 ≠ []) (h2 : t2 ≠ [])
    (h : tag (ea t1 t2) po) : tag t2 (dtr t1 po) := by
  obtain ⟨xs, b, rfl⟩ := ne_snoc h1
  obtain ⟨c, ys, rfl⟩ := ne_cons h2
  rw [ea_eq] at h
  rw [tag_iff] at *
  rw [dtr_snoc]
  intro e l hl k x hx
  cases e with
  | zero =>
    cases hl
    refine h xs.length (b ++ c) ?_ (k + b.length) x ?_
    · simp
    · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]; exact hx
  | succ e =>
    refine h (xs.length + (e + 1)) l ?_ k x hx
    rw [List.getElem?_append_right (by omega), show xs.length + (e + 1) - xs.length = e + 1 from by omega]
    exact hl

theorem dtr_ea {t1 t2 : List (List β)} (h1 : t1 ≠ []) (h2 : t2 ≠ []) (po : Nat → Nat → γ) :
    dtr (ea t1 t2) po = dtr t2 (dtr t1 po) := by
  obtain ⟨xs, b, rfl⟩ := ne_snoc h1
  obtain ⟨zs, d, rfl⟩ := ne_snoc h2
  cases zs with
  | nil =>
    rw [show ([] : List (List β)) ++ [d] = d :: [] from rfl, ea_eq, dtr_snoc, dtr_snoc,
      show ([d] : List (List β)) = [] ++ [d] from rfl, dtr_snoc]
    funext e k
    by_cases he : e = 0
    · simp [he, Nat.add_comm, Nat.add_left_comm]
    · simp [he]
  | cons c zs =>
    rw [show (c :: zs) ++ [d] = c :: (zs ++ [d]) from rfl, ea_eq,
      show xs ++ (b ++ c) :: (zs ++ [d]) = (xs ++ (b ++ c) :: zs) ++ [d] from by simp, dtr_snoc, dtr_snoc,
      show c :: (zs ++ [d]) = (c :: zs) ++ [d] from rfl, dtr_snoc]
    funext e k
    by_cases he : e = 0
    · simp [he]
    · simp [he, Nat.add_assoc]

/-! ### Limits -/

theorem limit_exists (bs : Nat → List Prop) (h : ∀ k k', k ≤ k' → bs k <+: bs k') :
    ∃ po : Nat → Prop, ∀ k i x, (bs k)[i]? = some x → x = po i := by
  refine ⟨fun i => ∃ k, (bs k)[i]? = some True, fun k i x hx => ?_⟩
  apply propext
  constructor
  · intro hp
    refine ⟨k, ?_⟩
    rw [hx, eq_true hp]
  · rintro ⟨k', hk'⟩
    have a := prefix_get (h k (max k k') (Nat.le_max_left _ _)) hx
    have b := prefix_get (h k' (max k k') (Nat.le_max_right _ _)) hk'
    rw [a] at b
    rw [Option.some.inj b]
    trivial

theorem epf_limit (T : Nat → List (List Prop)) (h : ∀ k k', k ≤ k' → tpf (T k) (T k')) (i : Nat) :
    ∃ a : Nat → Prop, ∀ k, epf (T k) i a := by
  obtain ⟨po, hpo⟩ := limit_exists (fun k => ((T k)[i]?).getD []) (by
    intro k k' hk
    dsimp only
    cases hl : (T k)[i]? with
    | none => exact List.nil_prefix
    | some l =>
      obtain ⟨l', h1, h2⟩ := tpf_get (h k k' hk) hl
      rw [h1]; exact h2)
  refine ⟨po, fun k => (epf_iff _ _ _).2 fun l hl j x hx => hpo k j x ?_⟩
  rw [hl]; exact hx

theorem epf_take {t1 t2 : List (List β)} {e : Nat} {a : Nat → β}
    (h : t1.take (e + 1) = t2.take (e + 1)) (ht : epf t2 e a) : epf t1 e a := by
  rw [epf_iff] at *
  intro l hl
  apply ht
  have := congrArg (fun t => t[e]?) h
  simp only [List.getElem?_take, if_pos (Nat.lt_succ_self e)] at this
  rw [← this]; exact hl

end Aux.M12PartC
