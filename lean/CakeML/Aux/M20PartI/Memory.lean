import CakeML.Misc.Misc
import CakeML.Characteristic.CfHeaps
import CakeML.Aux.PartA.Basic

noncomputable section
namespace Aux.M20PartI
open HOL set_sep misc Aux.M5PartB
variable {α β : Type}

theorem starEmp (p : set (set α)) : STAR p emp = p := by
  funext s
  apply propext
  constructor
  · rintro ⟨u, v, ⟨e, _⟩, hu, hv⟩
    change v = EMPTY at hv
    have : u = s := by
      rw [← e, hv]
      funext x
      simp [UNION, EMPTY]
    exact this ▸ hu
  · intro h
    refine ⟨s, EMPTY, ⟨?_, ?_⟩, h, rfl⟩
    · funext x; simp [UNION, EMPTY]
    · unfold DISJOINT; funext x; simp [INTER, EMPTY]

theorem rotate (p q r : set (set α)) : STAR (STAR p q) r = STAR q (STAR p r) := by
  rw [starComm p q, starAssoc]

theorem step (a : word α) (i : Nat) :
    word_add a (word_mul (n2w (i+1)) bytes_in_word) =
    word_add (word_add a bytes_in_word) (word_mul (n2w i) bytes_in_word) := by
  simp only [word_add, word_mul, n2w, BitVec.ofNat_add, BitVec.add_mul,
    BitVec.one_mul]
  rw [BitVec.add_comm _ bytes_in_word, BitVec.add_assoc]

theorem offsetZero (a : word α) : word_add a (word_mul (n2w 0) bytes_in_word) = a := by
  simp [word_add, word_mul, n2w]

theorem offsetAdd (a : word α) (i j : Nat) :
    word_add a (word_mul (n2w (i+j)) bytes_in_word) =
    word_add (word_add a (word_mul (n2w i) bytes_in_word)) (word_mul (n2w j) bytes_in_word) := by
  simp only [word_add, word_mul, n2w, BitVec.ofNat_add, BitVec.add_mul, BitVec.add_assoc]

theorem byteVal (h : good_dimindex α) : w2n (bytes_in_word : word α) = dimindex α / 8 := by
  simp only [bytes_in_word, w2n, n2w, BitVec.toNat_ofNat]
  rcases h with h | h <;> rw [h] <;> decide

theorem noAlias (a : word α) (i : Nat) (h : good_dimindex α)
    (bound : (i+1) * (dimindex α / 8) < dimword α) :
    a ≠ word_add (word_add a bytes_in_word) (word_mul (n2w i) bytes_in_word) := by
  rw [← step, bytes_in_word, word_mul, n2w, n2w, ← BitVec.ofNat_mul]
  intro e
  have hz : BitVec.ofNat (dimindex α) ((i+1) * (dimindex α / 8)) = 0 := by
    change a = a + _ at e
    rw [BitVec.add_comm] at e
    have he := congrArg (fun x => x - a) e
    simpa [BitVec.add_sub_cancel] using he.symm
  unfold dimword at bound
  have he := congrArg BitVec.toNat hz
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at he
  change _ = 0 at he
  rcases h with h | h <;> rw [h] at he <;> omega

theorem wlAppend (xs ys : List β) (a : word α) :
    word_list a (xs ++ ys) = STAR (word_list a xs)
      (word_list (word_add a (word_mul (n2w xs.length) bytes_in_word)) ys) := by
  induction xs generalizing a with
  | nil => simp only [List.nil_append, List.length_nil, offsetZero, word_list, starComm emp, starEmp]
  | cons x xs ih =>
    rw [List.cons_append, word_list, word_list, ih, starAssoc, List.length_cons, step]
    <;> rfl

theorem memGen {δ : Type} (f : Nat → δ) (n : Nat) (z : δ) :
    LIST_TO_SET (GENLIST f n) z ↔ ∃ i, i < n ∧ z = f i := by
  unfold LIST_TO_SET
  induction n with
  | zero => simp [GENLIST]
  | succ n ih =>
    have hs (l : List δ) : SNOC (f n) l = l ++ [f n] := by
      induction l <;> simp_all [SNOC]
    rw [GENLIST, hs, List.mem_append, ih, List.mem_singleton]
    constructor
    · rintro (⟨i, hi, e⟩ | e)
      · exact ⟨i, by omega, e⟩
      · exact ⟨n, by omega, e⟩
    · rintro ⟨i, hi, e⟩
      by_cases h : i = n
      · exact Or.inr (h ▸ e)
      · exact Or.inl ⟨i, by omega, e⟩

theorem graphMem (m : α → β) (d : set α) (a : α) (x : β) :
    fun2set (m, d) (a,x) ↔ x = m a ∧ d a := by
  simp [fun2set, and_assoc]

theorem splitGraph (m : α → β) (d : set α) (a : α) (h : ¬ d a) :
    SPLIT (fun2set (m, INSERT a d)) (INSERT (a,m a) EMPTY, fun2set (m,d)) := by
  constructor
  · funext ⟨b,y⟩
    simp only [UNION, INSERT, EMPTY, or_false, Prod.mk.injEq, graphMem]
    by_cases e : b = a <;> simp [e, h]
  · apply (disjointIff _ _).mpr
    rintro z hz hv
    change z = (a,m a) ∨ False at hz
    rw [hz.resolve_right id] at hv
    exact h ((graphMem ..).mp hv).2

theorem graphSubset {p q : set (set α)} {s : set α} (h : STAR p q s) :
    ∃ u, p u ∧ SUBSET u s := by
  obtain ⟨u,v,⟨e,_⟩,hu,_⟩ := h
  exact ⟨u,hu,fun x hx => by rw [← e]; exact Or.inl hx⟩

theorem wlInj (xs : List β) (a : word α) (u v : set (word α × β))
    (h : word_list a xs u) (k : word_list a xs v) : u = v := by
  induction xs generalizing a u v with
  | nil => exact Eq.trans h (Eq.symm k)
  | cons x xs ih =>
    rw [word_list] at h k
    obtain ⟨s,t,⟨e,_⟩,hs,ht⟩ := h
    obtain ⟨s',t',⟨e',_⟩,hs',ht'⟩ := k
    have es : s = s' := Eq.trans hs (Eq.symm hs')
    rw [← e, ← e', es, ih _ _ _ ht ht']


theorem readGraph (d : word α → Nat → set (word α)) (r : word α → Nat → List β)
    (m : word α → β) (d0 : ∀ a, d a 0 = EMPTY)
    (ds : ∀ a n, d a (n+1) = INSERT a (d (word_add a bytes_in_word) n))
    (r0 : ∀ a, r a 0 = [])
    (rs : ∀ a n, r a (n+1) = m a :: r (word_add a bytes_in_word) n)
    (mem : ∀ n a x, IN x (d a n) = ∃ i, i < n ∧ x = word_add a (word_mul (n2w i) bytes_in_word))
    (n : Nat) (a : word α) (bound : n * (dimindex α / 8) < dimword α) (good : good_dimindex α) :
    word_list a (r a n) (fun2set (m,d a n)) := by
  induction n generalizing a with
  | zero =>
    rw [d0, r0, word_list]
    unfold emp
    funext z
    simp [fun2set, EMPTY]
  | succ n ih =>
    rw [ds, rs, word_list]
    refine ⟨_, _, splitGraph m _ a ?_, rfl, ih _ (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) bound)⟩
    intro h
    obtain ⟨i,hi,e⟩ := (mem n _ a).mp h
    exact noAlias a i good (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) bound) e

theorem offsetWrap (a : word α) (h : good_dimindex α) :
    word_add a (word_mul (n2w (dimword α / (dimindex α / 8))) bytes_in_word) = a := by
  rw [bytes_in_word, word_mul, n2w, n2w, ← BitVec.ofNat_mul]
  have e : dimword α / (dimindex α / 8) * (dimindex α / 8) = dimword α := by
    unfold dimword
    rcases h with h | h <;> rw [h] <;> decide
  have hz : BitVec.ofNat (dimindex α) (dimword α) = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp [dimword]
  simp [e, hz, word_add]

end Aux.M20PartI
