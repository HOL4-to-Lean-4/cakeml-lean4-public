import CakeML.Compiler.Backend.Proofs.LabFilterProof
import CakeML.Compiler.Backend.Semantics.TargetProps

namespace Aux.M17PartM
open HOL
variable {α β : Type}

theorem every (P : α → Prop) (xs : List α) : EVERY P xs ↔ ∀ x ∈ xs, P x := by
  induction xs <;> simp [EVERY, *]

theorem filter_eq (P : α → Prop) (xs : List α) (h : EVERY P xs) : FILTER P xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [FILTER, h.1, ih h.2]

theorem unzip (xs : List (α × β)) : UNZIP xs = (xs.map Prod.fst, xs.map Prod.snd) := by
  induction xs <;> simp [UNZIP, *]

theorem zip (xs : List (α × β)) : ZIP (xs.map Prod.fst, xs.map Prod.snd) = xs := by
  induction xs <;> simp [ZIP, *]

theorem flat (xs : List (List α)) : FLAT xs = xs.flatten := by
  induction xs <;> simp [FLAT, *]

theorem gen (f : Nat → α) (n : Nat) : GENLIST f n = (List.range n).map f := by
  have hs (x : α) (xs : List α) : SNOC x xs = xs ++ [x] := by
    induction xs <;> simp [SNOC, *]
  induction n <;> simp [GENLIST, List.range_succ, *]

theorem distinct (xs : List α) : ALL_DISTINCT xs ↔ xs.Nodup := by
  induction xs <;> simp [ALL_DISTINCT, *]

open misc

theorem sparse (f : Nat → List α) (key : α → Nat) (g : Nat → Nat) (n : Nat)
    (inj : ∀ i j, i < n → j < n → g i = g j → i = j)
    (hs : ∀ i, (f i).map key = [] ∨ (f i).map key = [g i]) :
    (((List.range n).map f).flatten.map key).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    have old := ih fun i j hi hj => inj i j (by omega) (by omega)
    rw [List.range_succ, List.map_append, List.flatten_append, List.map_append]
    simp only [List.map_singleton, List.flatten_singleton]
    rcases hs n with h | h
    · simpa [h] using old
    rw [h, List.nodup_append]
    refine ⟨old, by simp, ?_⟩
    intro x hx y hx' heq
    subst y
    simp only [List.mem_singleton] at hx'
    subst x
    simp only [List.mem_map, List.mem_flatten, List.mem_range] at hx
    obtain ⟨a, ⟨_, ⟨i,hi,rfl⟩,ha⟩,he⟩ := hx
    have hm : g n ∈ (f i).map key := List.mem_map.mpr ⟨a,ha,he⟩
    rcases hs i with h | h <;> simp [h] at hm
    exact (Nat.ne_of_lt hi) (inj i n (by omega) (by omega) hm.symm)

theorem find_index_mem_local (x : α) (l : List α) (n i : Nat)
    (h : find_index x l n = some i) : x ∈ l := by
  induction l generalizing n with
  | nil => simp [find_index] at h
  | cons y ys ih =>
    rw [find_index] at h
    split at h
    · simp_all
    · exact List.mem_cons_of_mem _ (ih _ h)

theorem zip_find [Nonempty α] [Nonempty β] (f : β → Nat) (a : α) (b : β)
    (xs : List α) (ys : List β) (n : Nat)
    (hd : (ys.map f).Nodup) (hm : (a,b) ∈ ZIP (xs,ys)) :
    ∃ i, find_index (f b) (ys.map f) n = some (n+i) ∧ EL i xs = a ∧ EL i ys = b := by
  induction xs generalizing ys n with
  | nil => simp [ZIP] at hm
  | cons x xs ih =>
    cases ys with
    | nil => simp [ZIP] at hm
    | cons y ys =>
      rw [ZIP, List.mem_cons] at hm
      simp only [List.map_cons, List.nodup_cons] at hd
      rcases hm with h | h
      · cases h
        exact ⟨0, by simp [find_index], rfl, rfl⟩
      obtain ⟨i,hi,hx,hy⟩ := ih ys (n+1) hd.2 h
      have ne : f y ≠ f b := by
        intro he
        apply hd.1
        rw [he]
        have him := (find_index_mem_local (f b) (ys.map f) _ _ hi)
        exact him
      refine ⟨i+1, ?_, hx, hy⟩
      simp [find_index, ne, hi, Nat.add_assoc, Nat.add_comm 1]

theorem el_append [Nonempty α] (xs ys : List α) (i : Nat) :
    EL (i + xs.length) (xs ++ ys) = EL i ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [List.length_cons, Nat.add_succ, List.cons_append, EL, TL] using ih

theorem find_el [Nonempty α] (x : α) (l : List α) (n i : Nat)
    (h : find_index x l n = some (n+i)) : EL i l = x := by
  induction l generalizing n i with
  | nil => simp [find_index] at h
  | cons y ys ih =>
    rw [find_index] at h
    split at h
    · simp at h
      subst i
      assumption
    cases i with
    | zero =>
      have hle (l : List α) (n i : Nat) (h : find_index x l n = some i) : n ≤ i := by
        induction l generalizing n with
        | nil => simp [find_index] at h
        | cons z zs ih =>
          rw [find_index] at h
          split at h
          · simp_all
          · exact Nat.le_trans (Nat.le_succ _) (ih _ h)
      have := hle _ _ _ h
      omega
    | succ i => exact ih (n+1) i (by rw [show n+1+i = n+i.succ by omega]; exact h)

theorem bytes_addr (xs : List β) (a : word α) (m : word α → β) (md k : word α → Prop)
    (h : bytes_in_mem a xs m md k) (i : Nat) (hi : i < xs.length) : md (a + n2w i) := by
  induction xs generalizing a i with
  | nil => simp at hi
  | cons x xs ih =>
    rw [bytes_in_mem] at h
    cases i with
    | zero => simpa [n2w] using h.1
    | succ i =>
      rw [Nat.add_comm i, n2w, BitVec.ofNat_add, ← BitVec.add_assoc]
      exact ih _ h.2.2.2 _ (by simpa using hi)

open lab_filter labLang labProps lab_to_target ffi

theorem mem_filter (P : α → Prop) (xs : List α) (x : α) :
    x ∈ FILTER P xs ↔ x ∈ xs ∧ P x := by
  induction xs with
  | nil => simp [FILTER]
  | cons y ys ih =>
    rw [FILTER]
    split <;> simp [ih] <;> grind

theorem every_filter (P : line → Prop) (xs : List line) (h : EVERY P xs) :
    EVERY P (FILTER not_skip xs) := by
  rw [every] at h ⊢
  exact fun x hx => h x ((mem_filter _ _ _).mp hx).1

theorem map_filter (f : sec → α)
    (h : ∀ k xs md, f (Section k (FILTER not_skip xs) md) = f (Section k xs md))
    (code : List sec) : (filter_skip code).map f = code.map f := by
  induction code with
  | nil => rfl
  | cons s ss ih => cases s; simp [filter_skip, h, ih]

theorem big (f : α → β → Prop) (xs : List α) (x : β) :
    BIGUNION (IMAGE f (LIST_TO_SET xs)) x ↔ ∃ y ∈ xs, f y x := by
  simp only [BIGUNION, IMAGE, LIST_TO_SET]
  constructor
  · rintro ⟨_,⟨y,rfl,h⟩,hy⟩
    exact ⟨y,h,hy⟩
  · rintro ⟨y,h,hy⟩
    exact ⟨_,⟨y,rfl,h⟩,hy⟩

theorem big_filter (f : sec → α → Prop)
    (h : ∀ k xs md, f (Section k (FILTER not_skip xs) md) = f (Section k xs md))
    (code : List sec) :
    BIGUNION (IMAGE f (LIST_TO_SET (filter_skip code))) = BIGUNION (IMAGE f (LIST_TO_SET code)) := by
  have hm (xs : List sec) : IMAGE f (LIST_TO_SET xs) = LIST_TO_SET (xs.map f) := by
    funext v
    simp [IMAGE, LIST_TO_SET, eq_comm, and_comm]
  rw [hm, hm, map_filter _ h]

theorem lines_filter (f : line → α → Prop) (xs : List line)
    (h : ∀ y, ¬not_skip y → f y = EMPTY) :
    BIGUNION (IMAGE f (LIST_TO_SET (FILTER not_skip xs))) = BIGUNION (IMAGE f (LIST_TO_SET xs)) := by
  funext v
  apply propext
  rw [big,big]
  constructor
  · rintro ⟨y,hy,he⟩
    exact ⟨y, ((mem_filter _ _ _).mp hy).1, he⟩
  · rintro ⟨y,hy,he⟩
    refine ⟨y, (mem_filter _ _ _).mpr ⟨hy,?_⟩, he⟩
    apply Classical.byContradiction
    intro hn
    rw [h y hn] at he
    exact he

theorem fresh (e : α) (xs : List α) :
    list_add_if_fresh e xs = xs ∨ (e ∉ xs ∧ list_add_if_fresh e xs = xs ++ [e]) := by
  induction xs with
  | nil => simp [list_add_if_fresh]
  | cons x xs ih =>
    rw [list_add_if_fresh]
    split
    · exact Or.inl rfl
    · simp only [List.cons_append, List.cons.injEq, List.mem_cons]
      grind

theorem names (code : List sec) :
    (find_ffi_names code).Nodup ∧ ∀ x ∈ find_ffi_names code, ∃ s, x = ExtCall s := by
  induction code with
  | nil => simp [find_ffi_names]
  | cons s ss ih =>
    cases s with
    | Section k xs md =>
      induction xs with
      | nil => simpa [find_ffi_names] using ih
      | cons x xs ih' =>
        cases x with
        | LabAsm a w bs n =>
          cases a <;> simp [find_ffi_names] <;> try exact ih'
          rename_i s
          rcases fresh (ExtCall s) (find_ffi_names (Section k xs md :: ss)) with h | ⟨hn,h⟩
          · rwa [h]
          rw [h]
          constructor
          · rw [List.nodup_append]
            exact ⟨ih'.1, by simp, by simp; grind⟩
          · simp only [List.mem_append, List.mem_singleton]
            rintro y (hy | rfl)
            · exact ih'.2 y hy
            · exact ⟨_,rfl⟩
        | _ => simp [find_ffi_names]; exact ih'

theorem el_get [Nonempty α] (xs : List α) (k : Nat) (hk : k < xs.length) :
    EL k xs = xs[k] := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k (by simpa using hk)

theorem take_entry [Nonempty α] (xs : List α) (i : Nat) (x : α)
    (h : x ∈ xs.take i) : ∃ j, j < i ∧ EL j xs = x := by
  obtain ⟨j,hj,he⟩ := List.getElem_of_mem h
  rw [List.length_take] at hj
  rw [List.getElem_take] at he
  exact ⟨j,by omega,by rw [el_get _ _ (by omega),he]⟩

theorem sub_eq (x y : word α) : word_sub x y = word_add (word_2comp y) x := by
  rw [word_sub, BitVec.sub_eq_add_neg, BitVec.add_comm]

theorem add_nat (x : word α) (n : Nat) :
    n2w (w2n x + n) = word_add (n2w n) x := by
  simp [n2w,w2n,word_add,BitVec.ofNat_add,BitVec.add_comm]

theorem add_inj (x : word α) (m n : Nat) (hm : m < dimword α) (hn : n < dimword α)
    (h : word_add x (n2w m) = word_add x (n2w n)) : m = n := by
  have e := congrArg (fun w => w - x) h
  simp only [word_add, BitVec.add_comm x, BitVec.add_sub_cancel] at e
  have he := congrArg BitVec.toNat e
  unfold dimword at hm hn
  simpa only [n2w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] using he

theorem before (pc : word α) (bn len cb i j : Nat) (hb : bn < cb) (hj : j < i)
    (hs : cb + len + ffi_offset * (i + 3) < dimword α) :
    word_sub pc (n2w ((3 + j) * ffi_offset)) ≠
      word_add (word_add (n2w bn) (n2w len)) pc := by
  intro he
  have h := congrArg (fun x => x + (n2w ((3+j)*ffi_offset) : word α)) he
  simp only [word_sub, BitVec.sub_add_cancel, word_add] at h
  rw [BitVec.add_comm _ pc, BitVec.add_assoc] at h
  have heq : word_add pc (n2w 0) = word_add pc (n2w (bn + len + (3+j)*ffi_offset)) := by
    simpa only [word_add, n2w, BitVec.ofNat_add, BitVec.add_zero, BitVec.ofNat_eq_ofNat] using h
  unfold ffi_offset at *
  have := add_inj pc _ _ (by omega) (by omega) heq
  omega

theorem mmio_lookup [Nonempty α] (xs : List α) (f : α → β) (i j : Nat) :
    ALOOKUP (ZIP (GENLIST (fun k => k + i) xs.length, xs.map f)) j =
      if i ≤ j ∧ j < xs.length + i then some (f (EL (j-i) xs)) else none := by
  rw [gen]
  induction xs generalizing i with
  | nil => simp [ZIP, ALOOKUP]
  | cons x xs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Function.comp_def, Nat.zero_add, List.map_cons, ZIP, ALOOKUP]
    rw [show (fun x : Nat => x.succ + i) = (fun x => x + (i+1)) by funext; omega, ih]
    split
    · subst j
      simp [EL, HD]
    split
    · rename_i h
      rw [if_pos (by omega), show j-i = (j-(i+1))+1 by omega]
      rfl
    · rw [if_neg (by omega)]

theorem compiled (asm_conf : asm.asm_config) (c c' : config) (code : List sec)
    (bs : List word8) (h : compile_lab asm_conf c code = some (bs,c'))
    (hf : ∀ fs, c.ffi_names = some fs → EVERY (fun x => ∃ s, x = ExtCall s) fs)
    (ha : EVERY (fun x => ∃ s, x = ExtCall s) (find_ffi_names code)) :
    ∃ fs code2 extra,
      EVERY (fun x => ∃ s, x = ExtCall s) fs ∧
      list_subset (find_ffi_names code) fs ∧
      remove_labels c.init_clock asm_conf c.pos c.labels fs code = some (code2,c'.labels) ∧
      bs = prog_to_bytes code2 ∧ get_shmem_info code2 c.pos [] [] = (extra,c'.shmem_extra) ∧
      c'.ffi_names = some (fs ++ extra) := by
  unfold compile_lab at h
  let fs := c.ffi_names.getD (find_ffi_names code)
  have ha' : EVERY (fun x => ∃ s, x = ExtCall s) fs := by
    unfold fs
    cases he : c.ffi_names with
    | none => exact ha
    | some f => exact hf f he
  have hs : list_subset (find_ffi_names code) fs := by
    unfold fs
    cases he : c.ffi_names with
    | none => simp [list_subset,every,MEM]
    | some f =>
      apply Classical.byContradiction
      intro hn
      change ¬list_subset (find_ffi_names code) f at hn
      simp [he,hn] at h
  have hh : (match remove_labels c.init_clock asm_conf c.pos c.labels fs code with
      | some (code2,labs) =>
        some (prog_to_bytes code2,
          {c with
            labels := labs, pos := (prog_to_bytes code2).length + c.pos,
            sec_pos_len := get_symbols c.pos code2,
            ffi_names := some (fs ++ (get_shmem_info code2 c.pos [] []).1),
            shmem_extra := (get_shmem_info code2 c.pos [] []).2})
      | none => none) = some (bs,c') := by
    unfold fs at hs ⊢
    cases he : c.ffi_names <;> rw [he] at h hs <;> simp only [Option.getD] at hs ⊢ <;>
      simpa only [hs, if_true] using h
  cases he : remove_labels c.init_clock asm_conf c.pos c.labels fs code with
  | none => simp [he] at hh
  | some res =>
    rcases res with ⟨code2,labs⟩
    simp only [he, Option.some.injEq, Prod.mk.injEq] at hh
    rcases hh with ⟨rfl,rfl⟩
    exact ⟨fs,code2,(get_shmem_info code2 c.pos [] []).1,ha',hs,he,rfl,rfl,rfl⟩

theorem entry_tail (pc : word α) (xs : List (word α)) (i n j : Nat)
    (hi : i ≤ xs.length) (hp : word_add pc (n2w n) ∉ xs.take i)
    (hf : find_index (w2n pc + n) ((xs.map w2n).drop i) 0 = some j) :
    find_index (word_add pc (n2w n)) xs 0 = some (j+i) := by
  rw [← List.map_drop] at hf
  obtain ⟨w,_,hw⟩ := List.mem_map.mp (find_index_mem_local _ _ _ _ hf)
  have e : w = word_add pc (n2w n) := by
    rw [word_add, BitVec.add_comm]
    change w = word_add (n2w n) pc
    rw [← add_nat, ← hw]
    simp [w2n,n2w]
  subst w
  rw [← hw] at hf
  have conv (a : word α) (ys : List (word α)) (k : Nat) :
      find_index (w2n a) (ys.map w2n) k = find_index a ys k := by
    induction ys generalizing k with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons,find_index,w2n,BitVec.toNat_inj,ih]
      split <;> simp_all
  rw [conv] at hf
  rw [← List.take_append_drop i xs, Aux.find_index_append]
  rw [(Aux.find_index_none_iff _ _ _).mpr hp]
  simp only [List.length_take,Nat.min_eq_left hi]
  rw [Aux.find_index_shift _ _ 0 i, hf]
  rfl

theorem entry_exclude (pc : word α) (xs : List (word α)) (ys : List shmem_info_num)
    (i n len : Nat) (hn : n < dimword α) (hl : len < dimword α)
    (hp : word_add pc (n2w n) ∉ xs.take i)
    (he : ys.map shmem_info_num.entry_pc = (xs.map w2n).drop i)
    (hb : ∀ r ∈ ys, ∃ a, a < len ∧ r.entry_pc = w2n pc + a)
    (hex : w2n pc + n ∉ ys.map shmem_info_num.entry_pc) :
    word_add pc (n2w n) ∉ xs := by
  intro h
  rw [← List.take_append_drop i xs, List.mem_append] at h
  have hm := List.mem_map_of_mem (f := w2n) (h.resolve_left hp)
  rw [List.map_drop, ← he] at hm
  obtain ⟨r,hr,heq⟩ := List.mem_map.mp hm
  obtain ⟨a,ha,he'⟩ := hb r hr
  have hw := congrArg (n2w (α := α)) (he'.symm.trans heq)
  rw [add_nat] at hw
  have round (w : word α) : n2w (w2n w) = w := by simp [n2w,w2n]
  rw [round] at hw
  rw [word_add, BitVec.add_comm] at hw
  have eq := add_inj pc a n (Nat.lt_trans ha hl) hn hw
  exact hex (List.mem_map.mpr ⟨r,hr,eq ▸ he'⟩)

theorem every_take [Nonempty α] (P : α → Prop) (xs : List α) (i : Nat)
    (h : ∀ j, j < i → P (EL j xs)) : EVERY P (TAKE i xs) := by
  rw [every]
  intro x hx
  obtain ⟨j,hj,rfl⟩ := take_entry _ _ _ hx
  exact h j hj

theorem option_unique (P : Nat → Prop) (n : Nat) (hn : P n) (he : ∀ k, P k → k = n) :
    option_some P = some n := by
  unfold option_some
  rw [dif_pos (show ∃ k, P k from ⟨n,hn⟩)]
  exact congrArg some (he _ (Classical.epsilon_spec (show ∃ k, P k from ⟨n,hn⟩)))

theorem boundary (fs ls : List ffiname)
    (hf : EVERY (fun x => ∃ s, x = ExtCall s) fs)
    (hl : EVERY (fun x => ∀ s, x ≠ ExtCall s) ls) :
    targetSem.mmio_pcs_min_index (fs ++ ls) = some fs.length := by
  rw [every] at hf hl
  have left (j : Nat) (hj : j < fs.length) : ∃ s, EL j (fs ++ ls) = ExtCall s := by
    rw [el_get _ _ (by simp; omega), List.getElem_append_left hj]
    exact hf _ (List.getElem_mem _)
  have right (j : Nat) (hj : fs.length ≤ j ∧ j < (fs ++ ls).length) :
      ∃ op, EL j (fs ++ ls) = SharedMem op := by
    have hm : EL j (fs ++ ls) ∈ ls := by
      rw [el_get _ _ hj.2,List.getElem_append_right hj.1]
      exact List.getElem_mem _
    have hn := hl _ hm
    cases e : EL j (fs ++ ls) with
    | ExtCall s => exact (hn s e).elim
    | SharedMem op => exact ⟨op,rfl⟩
  apply option_unique _ _ ⟨by simp [LENGTH],left,right⟩
  rintro k ⟨hk,h1,h2⟩
  unfold LENGTH at hk h2
  rcases Nat.lt_trichotomy k fs.length with h | h | h
  · obtain ⟨s,hs⟩ := left k h
    obtain ⟨op,hop⟩ := h2 k ⟨Nat.le_refl _,by simp; omega⟩
    simp [hs] at hop
  · exact h
  · obtain ⟨s,hs⟩ := h1 fs.length h
    obtain ⟨op,hop⟩ := right fs.length ⟨Nat.le_refl _,by omega⟩
    simp [hs] at hop

theorem info_suffix (code : List sec) (p : Nat) (fs : List ffiname) (infos : List shmem_info_num) :
    ∃ l, (get_shmem_info code p fs infos).1 = fs ++ l ∧
      EVERY (fun x => ∀ s, x ≠ ExtCall s) l ∧
      (get_shmem_info code p fs infos).2.length = infos.length + l.length := by
  fun_induction get_shmem_info code p fs infos <;> try assumption
  · exact ⟨[],by simp [EVERY]⟩
  · rename_i ih
    obtain ⟨l,h1,h2,h3⟩ := ih
    rw [List.append_assoc] at h1
    refine ⟨_,h1,?_,?_⟩
    · simp [EVERY,h2]
    · simp only [List.length_append,List.length_singleton] at h3
      rw [h3,List.length_append,List.length_singleton]
      omega

end Aux.M17PartM
