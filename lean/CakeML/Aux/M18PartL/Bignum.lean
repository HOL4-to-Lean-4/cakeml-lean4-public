import CakeML.Compiler.Backend.Proofs.DataToWordMemoryProofDefs

noncomputable section
open Classical HOL data_to_word_memoryProof
open data_to_word (config shift_length encode_header make_header)
open backend_common (word_shift)
open gc_shared (heap_element heap_length heap_address heap_expand heap_lookup el_length)
open wordSem (word_loc Word)
open set_sep (STAR SPLIT emp fun2set)
open misc (good_dimindex word_list word_list_exists)

namespace Aux.M18PartL

theorem split_iff {α : Type} (s u v : HOL.set α) :
    SPLIT s (u, v) ↔ (∀ x, s x ↔ u x ∨ v x) ∧ (∀ x, ¬(u x ∧ v x)) := by
  constructor
  · exact fun ⟨h,d⟩ => ⟨fun x => Iff.of_eq (congrFun h.symm x),
      fun x e => (Iff.of_eq (congrFun d x)).mp e⟩
  · exact fun ⟨h,d⟩ => ⟨funext fun x => propext (h x).symm,
      funext fun x => propext (iff_false_intro (d x))⟩

theorem star_comm {α : Type} (p q : HOL.set (HOL.set α)) : STAR p q = STAR q p := by
  funext s
  simp only [STAR, split_iff]
  apply propext
  constructor <;> rintro ⟨u,v,⟨h,d⟩,hu,hv⟩ <;>
    exact ⟨v,u,⟨fun x => (h x).trans or_comm,fun x e => d x e.symm⟩,hv,hu⟩

theorem star_assoc {α : Type} (p q r : HOL.set (HOL.set α)) :
    STAR (STAR p q) r = STAR p (STAR q r) := by
  funext s
  apply propext
  simp only [STAR, split_iff]
  constructor
  · rintro ⟨uv,w,⟨h,d⟩,⟨u,v,⟨g,e⟩,hu,hv⟩,hw⟩
    refine ⟨u,UNION v w,⟨?_,?_⟩,hu,v,w,⟨fun _ => Iff.rfl,?_⟩,hv,hw⟩
    all_goals unfold UNION at * <;> grind
  · rintro ⟨u,vw,⟨h,d⟩,hu,v,w,⟨g,e⟩,hv,hw⟩
    refine ⟨UNION u v,w,⟨?_,?_⟩,⟨u,v,⟨fun _ => Iff.rfl,?_⟩,hu,hv⟩,hw⟩
    all_goals unfold UNION at * <;> grind

theorem star_pure {α : Type} (p : HOL.set (HOL.set α)) {b : Prop} (hb : b) :
    STAR p (set_sep.cond b) = p := by
  funext s
  apply propext
  constructor
  · rintro ⟨u,v,h,hu,rfl,_⟩
    have hs : s = u := by
      funext x
      simpa [EMPTY] using propext ((split_iff .. |>.mp h).1 x)
    exact hs.symm ▸ hu
  · exact fun h => ⟨s,EMPTY,(split_iff ..).mpr (by simp [EMPTY]),h,rfl,hb⟩

theorem split_roots {α β γ : Type} (f : α → β) (g : γ → β) (vs vars : List γ)
    (hs : List α) (hr : LIST_REL (fun a b => f a = b) hs (MAP g (APPEND vs vars))) :
    ∃ rs roots, hs = APPEND rs roots ∧ LENGTH vs = LENGTH rs ∧
      LIST_REL (fun a b => f a = b) roots (MAP g vars) := by
  induction vs generalizing hs with
  | nil => exact ⟨[],hs,rfl,rfl,hr⟩
  | cons x xs ih =>
    cases hs with
    | nil => cases hr
    | cons y ys =>
      obtain ⟨rs,roots,rfl,hl,ht⟩ := ih ys hr.2
      exact ⟨y :: rs,roots,rfl,congrArg Nat.succ hl,ht⟩

theorem offset {α : Type} (w : word α) (i j : Nat) :
    word_add (word_add w (word_mul bytes_in_word (n2w i))) (word_mul bytes_in_word (n2w j)) =
    word_add w (word_mul bytes_in_word (n2w (i+j))) := by
  simp only [word_add, word_mul, n2w, BitVec.ofNat_add, BitVec.mul_add, BitVec.add_assoc]

theorem tag_value {α : Type} (good : good_dimindex α) (neg : Prop) :
    w2n (word_or (word_lsl (b2w neg) 2) (n2w 3) : word α) = if neg then 7 else 3 := by
  simp only [w2n, word_or, word_lsl, b2w, n2w, BitVec.toNat_or, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat]
  rcases good with h|h <;> rw [h] <;> by_cases hn : neg <;> simp only [hn, if_true, if_false] <;> rfl

theorem pointer {α : Type} (c : config) (a n : Nat) (curr : word α)
    (good : good_dimindex α) (h : word_shift (dimindex α) ≤ shift_length c) :
    word_addr c (heap_address.Pointer a (Word (n2w 0 : word α))) =
      make_ptr c (word_sub (word_add curr (word_mul bytes_in_word (n2w a))) curr) (n2w 0 : word α) n := by
  have hz : get_lowerbits c (Word (n2w 0 : word α)) = n2w 1 := by
    simp [get_lowerbits,word_bits,BITS,w2n,n2w,word_or]
  have hb : dimindex α / 8 = 2 ^ word_shift (dimindex α) := by
    rcases good with e|e <;> rw [e] <;> decide
  rw [word_addr, get_addr, hz, make_ptr]
  simp only [word_sub, word_add, BitVec.add_comm curr, BitVec.add_sub_cancel, bytes_in_word, hb,
    word_mul, word_lsl, n2w, BitVec.mul_comm (BitVec.ofNat _ (2 ^ _))]
  have ht (i : Nat) : BitVec.twoPow (dimindex α) i = BitVec.ofNat _ (2^i) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_twoPow]
  simp only [BitVec.shiftLeft_eq_mul_twoPow, ht, BitVec.mul_assoc, ← BitVec.ofNat_mul,
    Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le h]

theorem emp_star {α : Type} (p : HOL.set (HOL.set α)) : STAR emp p = p := by
  have he : (emp : HOL.set (HOL.set α)) = set_sep.cond True := by
    funext x
    simp [emp, set_sep.cond]
  rw [star_comm,he,star_pure p trivial]

theorem heap_append {α : Type} (c : config)
    (xs ys : List (heap_element (word_loc α) (tag × List (word_loc α)))) (w : word α) :
    word_heap w (xs ++ ys) c =
      STAR (word_heap w xs c) (word_heap (word_add w (word_mul bytes_in_word (n2w (heap_length xs)))) ys c) := by
  induction xs generalizing w with
  | nil =>
    simp [word_heap, emp_star, gc_shared.heap_length_NIL, word_add, word_mul, n2w]
  | cons x xs ih =>
    rw [List.cons_append,word_heap,ih,word_heap,star_assoc,offset,Aux.M12PartG.heap_length_cons]

theorem heap_space {α : Type} (c : config) (n : Nat) (w : word α) :
    (word_heap w (heap_expand n) c : HOL.set (HOL.set (word α × word_loc α))) =
      word_list_exists w n := by
  cases n with
  | zero =>
    rw [show (heap_expand 0 : List (heap_element (word_loc α) (tag × List (word_loc α)))) = [] from rfl,
      word_heap]
    funext s
    apply propext
    constructor
    · intro hs
      refine ⟨[],?_⟩
      change STAR (word_list w ([] : List (word_loc α))) (set_sep.cond (LENGTH ([] : List (word_loc α)) = 0)) s
      rw [word_list,star_pure _ (show LENGTH ([] : List (word_loc α)) = 0 from rfl)]
      exact hs
    · rintro ⟨xs,h⟩
      have hx : LENGTH xs = 0 := by
        obtain ⟨_,_,_,_,_,h'⟩ := h
        exact h'
      rw [star_pure _ hx] at h
      simpa [List.eq_nil_of_length_eq_zero hx, word_list] using h
  | succ n =>
    simp only [heap_expand, Nat.succ_ne_zero, if_false, Nat.succ_sub_one, word_heap,
      word_el]
    rw [star_comm, emp_star]

theorem store_shape {α β : Type} (a : Nat) (x : heap_element α β)
    (heap heap' ys : List (heap_element α β))
    (hl : heap_lookup a heap = some x) (hs : heap_store a ys heap = (heap',True)) :
    ∃ l r, heap = l ++ x :: r ∧ heap' = l ++ (ys ++ r) ∧ heap_length l = a := by
  induction heap generalizing a heap' with
  | nil => cases hl
  | cons z zs ih =>
    rw [heap_lookup] at hl
    rw [heap_store] at hs
    by_cases ha : a = 0
    · simp only [ha,if_true,Option.some.injEq,Prod.mk.injEq] at hl hs
      exact ⟨[],zs,by simp [hl],hs.1.symm,ha.symm⟩
    rw [if_neg ha] at hl hs
    split at hl
    · contradiction
    next h =>
      rw [if_neg h] at hs
      cases hy : heap_store (a - el_length z) ys zs with
      | mk t b =>
        rw [hy] at hs
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj hs
        obtain ⟨l,r,h₁,h₂,h₃⟩ := ih _ _ hl hy
        exact ⟨z :: l,r,by simp [h₁],by simp [h₂],by rw [Aux.M12PartG.heap_length_cons,h₃]; omega⟩

theorem star_rotate {α : Type} (p q r : HOL.set (HOL.set α)) :
    STAR p (STAR q r) = STAR q (STAR p r) := by
  rw [← star_assoc,star_comm p q,star_assoc]

variable {α : Type}

theorem layout (c : config) (a k : Nat)
    (heap heap' : List (heap_element (word_loc α) (tag × List (word_loc α))))
    (x : heap_element (word_loc α) (tag × List (word_loc α)))
    (curr : word α) (other : HOL.set (HOL.set (word α × word_loc α)))
    (hk : 0 < k)
    (hs : heap_store_unused_alt a k x heap = (heap',True))
    (splitSpace : ∀ (i j : Nat) (w : word α),
      (word_list_exists w (i+j) : HOL.set (HOL.set (word α × word_loc α))) =
        STAR (word_list_exists w i) (word_list_exists (word_add w (word_mul bytes_in_word (n2w i))) j)) :
    let next := word_add curr (word_mul bytes_in_word (n2w a))
    heap_length heap' = heap_length heap ∧
    ∃ frame, STAR (word_heap curr heap c) other = STAR (word_list_exists next (el_length x)) frame ∧
      STAR (word_heap curr heap' c) other = STAR (word_el next x c) frame := by
  unfold heap_store_unused_alt at hs
  split at hs
  case isFalse => simp at hs
  next h =>
    obtain ⟨l,r,rfl,rfl,hl⟩ := store_shape _ _ _ _ _ h.1 hs
    have hsize : el_length x + (k - el_length x) = k := Nat.add_sub_of_le h.2
    have hk' : k - 1 + 1 = k := by omega
    have he : el_length (heap_element.Unused (k - 1) :
        heap_element (word_loc α) (tag × List (word_loc α))) = k := hk'
    constructor
    · simp only [APPEND, List.cons_append, List.nil_append, gc_shared.heap_length_APPEND,
        Aux.M12PartG.heap_length_cons, gc_shared.heap_length_heap_expand, he, ← Nat.add_assoc,
        show heap_length l + el_length x + (k - el_length x) = heap_length l + k by omega]
    · let next := word_add curr (word_mul bytes_in_word (n2w a))
      let rest := word_add next (word_mul bytes_in_word (n2w (el_length x)))
      let last := word_add next (word_mul bytes_in_word (n2w k))
      refine ⟨STAR (word_heap curr l c)
        (STAR (word_list_exists rest (k - el_length x)) (STAR (word_heap last r c) other)),?_,?_⟩
      · rw [heap_append,hl,word_heap,he,word_el,hk']
        have heq := splitSpace (el_length x) (k - el_length x) next
        rw [hsize] at heq
        rw [heq,star_assoc,star_assoc,star_assoc,star_rotate]
      · simp only [APPEND,List.cons_append,List.nil_append]
        rw [heap_append,hl,word_heap,heap_append,heap_space,gc_shared.heap_length_heap_expand]
        have hend : word_add rest (word_mul bytes_in_word (n2w (k - el_length x))) = last := by
          unfold rest last
          rw [offset,hsize]
        rw [hend,star_assoc,star_assoc,star_assoc,star_rotate]

theorem number_element (c : config) (next : word α) (ws : List (word α))
    (neg : Prop) (hd : Nat)
    (hh : encode_header c (if neg then 7 else 3) (LENGTH ws) = some hd)
    (hb : LENGTH ws < 2 ^ (dimindex α - 4) ∧
      (word_gcFunctions.decode_length c (n2w hd) : word α) = n2w (LENGTH ws)) :
    word_el next (heap_element.DataElement [] (LENGTH ws) (tag.NumTag neg, MAP Word ws)) c =
      word_list next (Word (n2w hd) :: MAP Word ws) := by
  have hm : make_header c (if neg then 7 else 3) (LENGTH ws) = hd := by
    generalize (if neg then 7 else 3 : Nat) = t at hh ⊢
    unfold encode_header at hh
    split at hh
    · exact Option.some.inj hh
    · contradiction
  have hl : LENGTH (MAP Word ws) = LENGTH ws := List.length_map _
  simp only [word_el, word_payload, hl, hm, hh]
  exact star_pure _ ⟨hb.1,hb.2,trivial,trivial,trivial⟩

open stackLang (store_name NextFree CurrHeap)

theorem allocate (c : config) (a sp sp1 limit : Nat) (gens : gc_combined.gen_state)
    (heap heap' : List (heap_element (word_loc α) (tag × List (word_loc α))))
    (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop)
    (ws : List (word α)) (neg : Prop) (hd : Nat)
    (good : good_dimindex α) (less : LENGTH ws < sp)
    (hm : heap_in_memory_store heap a sp sp1 gens c st m dm limit)
    (hs : heap_store_unused_alt a (sp+sp1)
      (heap_element.DataElement [] (LENGTH ws) (tag.NumTag neg, MAP Word ws)) heap = (heap',True))
    (hh : encode_header c (if neg then 7 else 3) (LENGTH ws) = some hd)
    (header : c.len_size + 5 < dimindex α → asm.arch_width_bits c.arch_width = dimindex α →
      LENGTH ws < 2 ^ (dimindex α - 4) ∧
        (word_gcFunctions.decode_length c (n2w hd) : word α) = n2w (LENGTH ws))
    (splitSpace : ∀ (i j : Nat) (w : word α),
      (word_list_exists w (i+j) : HOL.set (HOL.set (word α × word_loc α))) =
        STAR (word_list_exists w i) (word_list_exists (word_add w (word_mul bytes_in_word (n2w i))) j))
    (write : ∀ (xs : List (word_loc α)) (w : word α) frame,
      STAR (word_list_exists w (LENGTH xs)) frame (fun2set (m,dm)) →
      ∃ m1, store_list w xs m dm = some m1 ∧ STAR (word_list w xs) frame (fun2set (m1,dm))) :
    ∃ next curr m1,
      FLOOKUP st NextFree = some (Word next) ∧ FLOOKUP st CurrHeap = some (Word curr) ∧
      store_list next (Word (n2w hd) :: MAP Word ws) m dm = some m1 ∧
      word_addr c (heap_address.Pointer a (Word (n2w 0 : word α))) =
        make_ptr c (word_sub next curr) (n2w 0 : word α) (LENGTH ws) ∧
      heap_in_memory_store heap' (a + LENGTH ws + 1) (sp - LENGTH ws - 1) sp1 gens c
        (FUPDATE st (NextFree, Word (word_add next (word_mul bytes_in_word (n2w (LENGTH ws + 1))))))
        m1 dm limit := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,curr,other,b1,b2,hc,ho,hn,ht,he,hl,hg,hgen,hmem⟩ := hm
  let next := word_add curr (word_mul bytes_in_word (n2w a))
  obtain ⟨hlen,frame,before,afterWrite⟩ := layout c a (sp+sp1) heap heap' _ curr
    (word_heap other (heap_expand limit) c) (by omega) hs splitSpace
  rw [before] at hmem
  have hx : LENGTH (Word (n2w hd) :: MAP Word ws) = LENGTH ws + 1 := by simp [LENGTH,MAP]
  obtain ⟨m1,hstore,hmem'⟩ := write (Word (n2w hd) :: MAP Word ws) next frame (by
    rw [hx]
    exact hmem)
  refine ⟨next,curr,m1,hn,hc,hstore,pointer c a _ curr good h3,?_⟩
  unfold heap_in_memory_store
  rw [hlen]
  refine ⟨h1,h2,h3,h4,h5,h6,h7,?_,curr,other,b1,b2,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [IN,FDOM,FUPDATE] using h8
  · simpa [FLOOKUP,FUPDATE] using hc
  · simpa [FLOOKUP,FUPDATE] using ho
  · simp [FLOOKUP,FUPDATE,next,offset,Nat.add_assoc]
  · rw [show a + LENGTH ws + 1 + (sp - LENGTH ws - 1) = a + sp by omega]
    simpa [FLOOKUP,FUPDATE] using ht
  · rw [show a + LENGTH ws + 1 + (sp - LENGTH ws - 1) = a + sp by omega]
    simpa [FLOOKUP,FUPDATE] using he
  · simpa [FLOOKUP,FUPDATE] using hl
  · simpa [FLOOKUP,FUPDATE] using hg
  · simpa [FLOOKUP,FUPDATE] using hgen
  · change c.len_size + 9 < dimindex α at h6
    rw [afterWrite,number_element c _ ws neg hd hh (header (by omega) h5)]
    exact hmem'

end Aux.M18PartL
