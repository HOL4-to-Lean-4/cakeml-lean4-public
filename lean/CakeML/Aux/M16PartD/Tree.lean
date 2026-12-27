import CakeML.Compiler.Backend.Serialiser.NumTreeEncDec

namespace Aux.M16PartD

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

end Aux.M16PartD
