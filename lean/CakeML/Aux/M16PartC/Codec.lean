import CakeML.Compiler.Backend.Serialiser.NumTreeEncDec
import CakeML.Aux.M12PartE.Basic

namespace Aux.M16PartC

open HOL num_tree_enc_dec misc num_list_enc_dec

theorem append_suffix (a : app_list Nat) (ns tail : List Nat) :
    append_aux a ns ++ tail = append_aux a (ns ++ tail) := by
  induction a generalizing ns with
  | Nil => rfl
  | List xs => simp [append_aux]
  | Append a b ha hb => simp only [append_aux, ha, hb]

theorem decode_cons (k n c : Nat) (ns : List Nat) :
    num_tree_dec' (c + 1) (k :: n :: ns) =
      let children := num_tree_dec' n ns
      let siblings := num_tree_dec' c children.2
      (.Tree k children.1 :: siblings.1, siblings.2) := by
  unfold num_tree_dec'
  rw [num_tree_dec'_aux]
  simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]

theorem decode_forest (ts : List num_tree) (ns : List Nat) :
    num_tree_dec' ts.length (append_aux (num_tree_enc' ts) ns) = (ts, ns) := by
  fun_induction num_tree_enc' ts generalizing ns with
  | case1 =>
    unfold num_tree_dec'
    change (num_tree_dec'_aux 0 ns).1 = ([], ns)
    rw [num_tree_dec'_aux.eq_def]
    simp
  | case2 k xs ts hxs hts =>
    simp only [append_aux, List.cons_append, List.nil_append,
      List.length_cons, decode_cons, LENGTH, hxs, hts]

theorem tree_codec {α : Type} (e : α → num_tree) (d : num_tree → α)
    (h : ∀ x, d (e x) = x) :
    enc_dec_ok (num_tree_enc ∘ e) (PAIR_MAP d I ∘ num_tree_dec) := by
  constructor
  · intro ns
    have hlen : (num_tree_dec' 1 ns).2.length ≤ ns.length := (num_tree_dec'_aux 1 ns).2
    simp only [Function.comp_apply, PAIR_MAP, I, LENGTH, num_tree_dec]
    split <;> exact hlen
  · intro x ns
    have ht := decode_forest [e x] ns
    simp only [List.length_cons, List.length_nil] at ht
    simp only [Function.comp_apply, APPEND, append, append_suffix, List.nil_append,
      num_tree_enc, num_tree_dec, ht, PAIR_MAP, I, h]

theorem tree_inverse {α : Type} (e : α → num_tree) (d : num_tree → α)
    (h : enc_dec_ok (num_tree_enc ∘ e) (PAIR_MAP d I ∘ num_tree_dec))
    (x : α) : d (e x) = x := by
  have ht := decode_forest [e x] []
  simp only [List.length_cons, List.length_nil] at ht
  have hx := congrArg Prod.fst (h.2 x [])
  simpa only [Function.comp_apply, APPEND, List.append_nil, append,
    num_tree_enc, num_tree_dec, ht, PAIR_MAP] using hx

theorem list_roundtrip {α : Type} {e : α → num_tree} {d : num_tree → α}
    (h : ∀ x, d (e x) = x) (xs : List α) : list_dec' d (list_enc' e xs) = xs := by
  change (xs.map e).map d = xs
  induction xs <;> simp_all

theorem option_roundtrip {α : Type} {e : α → num_tree} {d : num_tree → α}
    (h : ∀ x, d (e x) = x) (o : Option α) : option_dec' d (option_enc' e o) = o := by
  cases o with
  | none => rfl
  | some x => exact congrArg some (h x)

theorem nat_roundtrip (n : Nat) : num_dec' (num_enc' n) = n := rfl

theorem prop_roundtrip (p : Prop) : bool_dec' (bool_enc' p) = p := by
  by_cases h : p <;> simp [bool_dec', bool_enc', h]

theorem char_roundtrip (x : char) : chr_dec' (chr_enc' x) = x := by
  cases x with
  | mk n => simp [chr_dec', chr_enc', CHR, ORD, n.isLt]

theorem word_roundtrip (x : word (Fin 64)) : word64_dec' (word64_enc' x) = x := by
  simp [word64_dec', word64_enc', n2w, w2n]

theorem int_roundtrip (x : Int) : int_dec' (int_enc' x) = x := by
  have ofNat (i : Int) (hi : 0 ≤ i) : (Num i : Int) = i := by
    have hex : ∃ n : Nat, if 0 ≤ i then i = (n : Int) else i = -(n : Int) :=
      ⟨i.toNat, by rw [if_pos hi]; omega⟩
    exact (show i = (Num i : Int) from by
      simpa only [if_pos hi, Num] using Classical.epsilon_spec hex).symm
  unfold int_enc' int_of_num
  split <;> simp only [int_dec', int_of_num] <;> rw [ofNat] <;> omega

variable {α β : Type} {e : α → app_list Nat} {d : List Nat → α × List Nat}

-- Each field consumes its own encoding and leaves the following fields intact.
def Reads (e : α → app_list Nat) (d : List Nat → α × List Nat) : Prop :=
  ∀ x ns, d (append_aux (e x) ns) = (x, ns)

theorem reads_of_codec (h : enc_dec_ok e d) : Reads e d := by
  intro x ns
  simpa only [APPEND, append, append_suffix, List.nil_append] using h.2 x ns

theorem record_codec (fields : β → α) (h : Reads e d) {make : α → β}
    (hinv : ∀ x, make (fields x) = x) :
    Reads (e ∘ fields) (PAIR_MAP make I ∘ d) := by
  intro x ns
  rw [Function.comp_apply, Function.comp_apply, h]
  simp only [PAIR_MAP, I, hinv]

theorem pair_codec {e' : β → app_list Nat} {d' : List Nat → β × List Nat}
    (h : Reads e d) (h' : Reads e' d') :
    Reads (prod_enc e e') (prod_dec d d') := by
  rintro ⟨x, y⟩ ns
  unfold Reads at h h'
  simp only [prod_enc, append_aux, prod_dec, h, h']

theorem readNum : Reads num_enc num_dec := fun _ _ => rfl

theorem readUnit : Reads unit_enc unit_dec := fun _ _ => rfl

theorem readBool : Reads bool_enc bool_dec := by
  intro p ns
  by_cases hp : p <;>
    simp [bool_enc, bool_dec, hp, num_enc, num_dec, append_aux, PAIR_MAP, I]

theorem readWord : Reads (word_enc (α := α)) word_dec := by
  intro w ns
  simp [word_enc, word_dec, w2n, n2w, num_enc, num_dec, append_aux, PAIR_MAP, I]

theorem readInt : Reads int_enc int_dec := by
  have even (n : Nat) : ¬ ODD (2 * n) := by
    induction n with
    | zero => simp [ODD]
    | succ n ih => rw [Nat.mul_succ]; simp [ODD, ih]
  intro i ns
  have habs : (Num (ABS i) : Int) = ABS i := by
    have hi : 0 ≤ ABS i := by unfold ABS; split <;> omega
    have hex : ∃ n : Nat, if 0 ≤ ABS i then ABS i = (n : Int) else ABS i = -(n : Int) :=
      ⟨(ABS i).toNat, by rw [if_pos hi]; omega⟩
    exact (show ABS i = (Num (ABS i) : Int) from by
      simpa only [if_pos hi, Num] using Classical.epsilon_spec hex).symm
  simp only [int_enc, int_dec, Function.comp_apply, num_enc, append_aux, List.cons_append,
    List.nil_append, num_dec, PAIR_MAP, I, int_of_num]
  generalize Num (ABS i) = n at habs ⊢
  unfold ABS at habs
  by_cases hi : i < 0 <;> simp [hi, even, ODD] at habs ⊢ <;> omega

theorem list_codec (h : Reads e d) : Reads (list_enc e) (list_dec d) := by
  intro xs ns
  change num_list_enc_dec.list_dec' xs.length d
    (append_aux (xs.foldr (fun x y => app_list.Append (e x) y) (.List [])) ns) = (xs, ns)
  unfold Reads at h
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.foldr_cons, num_list_enc_dec.list_dec', append_aux, h, ih]

theorem option_codec (h : Reads e d) : Reads (option_enc e) (option_dec d) := by
  intro x ns
  unfold Reads at h
  cases x <;> simp [option_enc, option_dec, append_aux, h, PAIR_MAP, I]

theorem readString : Reads num_list_enc_dec.mlstring_enc num_list_enc_dec.mlstring_dec := by
  have hc : Reads char_enc char_dec := by
    rintro ⟨n⟩ ns
    simp [char_enc, char_dec, safe_chr, ORD, CHR, n.isLt, Nat.mod_eq_of_lt,
      num_enc, num_dec, append_aux, PAIR_MAP, I]
  rintro ⟨cs⟩ ns
  unfold num_list_enc_dec.mlstring_dec num_list_enc_dec.mlstring_enc
  rw [Function.comp_apply, list_codec hc]
  rfl

theorem sptInverse (t : spt α) (ht : sptree.wf t) :
    sptree.fromAList (sptree.toAList t) = t := by
  apply Aux.M3PartA.tree_eq_of_lookup (Aux.M12PartE.wf_fromAList _) ht
  intro k
  rw [lookup_fromAList, Aux.M12PartE.ALOOKUP_toAList]

theorem readSptTree (h : Reads e d) (t : spt α) (k : Nat) (hk : spt_depth t ≤ k)
    (ns : List Nat) : spt_dec' k d (append_aux (spt_enc' e t) ns) = (t, ns) := by
  unfold Reads at h
  induction t generalizing k ns with
  | LN => rw [spt_dec'.eq_def]; rfl
  | LS x =>
    rw [spt_dec'.eq_def]
    simp [spt_enc', append_aux, h]
  | BN l r hl hr | BS l x r hl hr =>
    simp only [spt_depth, MAX] at hk
    have hk' : k ≠ 0 := by split at hk <;> omega
    have hleft := hl (k - 1) (by split at hk <;> omega)
    have hright := hr (k - 1) (by split at hk <;> omega)
    rw [spt_dec'.eq_def]
    simp [spt_enc', append_aux, hk', hleft, hright, h]

theorem spt_codec (h : Reads e d) : Reads (spt_enc e) (spt_dec d) := by
  intro t ns
  have hl := list_codec (pair_codec readNum h)
  unfold Reads at hl
  by_cases ht : sptree.wf t
  · simp [spt_enc, spt_dec, ht, sum_enc, sum_dec, append_aux, hl, PAIR_MAP, I,
      sptInverse t ht]
  · simp [spt_enc, spt_dec, ht, sum_enc, sum_dec, append_aux, spt_enc'', spt_dec'',
      prod_enc, num_enc, readSptTree h t _ (Nat.le_refl _) ns, PAIR_MAP, I]

-- The stored depth bounds both the nested bindings and the remaining siblings.
theorem readBindings (h : Reads e d) (k : Nat) :
    (∀ t ns, namespace_depth t ≤ k →
      namespace_dec' k d (append_aux (namespace_enc' e t) ns) = (t, ns)) ∧
    (∀ ts ns, namespace_depth_list ts ≤ k →
      namespace_dec'_list k d (append_aux (namespace_enc'_list e ts) ns) = (ts, ns)) := by
  have hl := list_codec (pair_codec readString h)
  have hs := readString
  unfold Reads at hl hs
  induction k with
  | zero =>
    constructor
    · rintro ⟨xs, ys⟩ ns hk
      simp [namespace_depth] at hk
    · rintro (_ | ⟨⟨m, t⟩, ts⟩) ns hk
      · rw [namespace_dec'_list.eq_def, namespace_enc'_list]
        rfl
      · simp [namespace_depth_list] at hk
  | succ k ih =>
    constructor
    · rintro ⟨xs, ys⟩ ns hk
      rw [namespace_depth] at hk
      have hys := ih.2 ys ns (by omega)
      rw [namespace_dec', namespace_enc']
      simp only [Nat.succ_ne_zero, ↓reduceIte, append_aux, hl, Nat.add_sub_cancel, hys]
    · rintro (_ | ⟨⟨m, t⟩, ts⟩) ns hk
      · rw [namespace_dec'_list.eq_def, namespace_enc'_list]
        rfl
      · simp only [namespace_depth_list, MAX] at hk
        have ht : namespace_depth t ≤ k := by split at hk <;> omega
        have hts : namespace_depth_list ts ≤ k := by split at hk <;> omega
        rw [namespace_dec'_list.eq_def, namespace_enc'_list]
        simp [append_aux, hs, ih.1 t _ ht, ih.2 ts _ hts]

theorem namespace_codec (h : Reads e d) : Reads (namespace_enc e) (namespace_dec d) := by
  intro t ns
  exact (readBindings h (namespace_depth t)).1 t ns (Nat.le_refl _)

end Aux.M16PartC
