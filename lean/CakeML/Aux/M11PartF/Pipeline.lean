import CakeML.Aux.M11PartF.Labels
import CakeML.Compiler.Backend.BvlInline
import CakeML.Compiler.Backend.BviInline
import CakeML.Compiler.Backend.BviTailrec
import CakeML.Compiler.Backend.BviTmc

/-! Code locations through the whole `bvl_to_bvi` pipeline. -/

open Classical
noncomputable section
namespace Aux.M11PartF
open backend_common

abbrev fsts {α β : Type} (xs : List (α × β)) : List α := xs.map Prod.fst

/-- How a pass that adds worker functions changes the list of locations. -/
inductive W : Nat → List Nat → Nat → List Nat → Prop
  | nil (n) : W n [] n []
  | skip {n l xs m ys} : W n xs m ys → W n (l :: xs) m (l :: ys)
  | add {n l xs m ys} : W (n + 4) xs m ys → W n (l :: xs) m (l :: n :: ys)

theorem W.refl (n) : ∀ xs, W n xs n xs
  | [] => .nil n
  | _ :: xs => .skip (W.refl n xs)

theorem W.le {n xs m ys} (h : W n xs m ys) : n ≤ m := by
  induction h with
  | nil => exact Nat.le_refl _
  | skip _ ih => exact ih
  | add _ ih => omega

theorem W.mem {n xs m ys} (h : W n xs m ys) :
    ∀ v, v ∈ ys → v ∈ xs ∨ ∃ j, v = n + 4 * j ∧ v < m := by
  induction h with
  | nil => intro v hv; exact .inl hv
  | skip _ ih =>
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact .inl (List.mem_cons_self ..)
    · exact (ih v hv).imp_left (List.mem_cons_of_mem _)
  | add h ih =>
    intro v hv
    have := h.le
    rcases List.mem_cons.1 hv with rfl | hv
    · exact .inl (List.mem_cons_self ..)
    · rcases List.mem_cons.1 hv with rfl | hv
      · exact .inr ⟨0, by omega, by omega⟩
      · rcases ih v hv with h | ⟨j, h, h1⟩
        · exact .inl (List.mem_cons_of_mem _ h)
        · exact .inr ⟨j + 1, by omega, h1⟩

theorem W.keep {n xs m ys} (h : W n xs m ys) : ∀ v, v ∈ xs → v ∈ ys := by
  induction h with
  | nil => intro v hv; exact hv
  | skip _ ih =>
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih v hv)
  | add _ ih =>
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih v hv))

theorem W.nodup {n xs m ys} (h : W n xs m ys) :
    xs.Nodup → (∀ v ∈ xs, ∀ j, v ≠ n + 4 * j) → ys.Nodup := by
  induction h with
  | nil => intro h _; exact h
  | @skip n l xs m ys h ih =>
    intro hd hf
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hd
    refine List.nodup_cons.2 ⟨fun hl => ?_, ih h2 fun v hv => hf v (List.mem_cons_of_mem _ hv)⟩
    rcases h.mem l hl with h3 | ⟨j, h3, _⟩
    · exact h1 h3
    · exact hf l (List.mem_cons_self ..) j h3
  | @add n l xs m ys h ih =>
    intro hd hf
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hd
    refine List.nodup_cons.2 ⟨fun hl => ?_, List.nodup_cons.2 ⟨fun hl => ?_, ih h2 fun v hv j hj => ?_⟩⟩
    · rcases List.mem_cons.1 hl with h3 | hl
      · exact hf l (List.mem_cons_self ..) 0 (by omega)
      · rcases h.mem l hl with h3 | ⟨j, h3, _⟩
        · exact h1 h3
        · exact hf l (List.mem_cons_self ..) (j + 1) (by omega)
    · rcases h.mem n hl with h3 | ⟨j, h3, _⟩
      · exact hf n (List.mem_cons_of_mem _ h3) 0 (by omega)
      · omega
    · exact hf v (List.mem_cons_of_mem _ hv) (j + 1) (by omega)

theorem tailrec_each_W : ∀ (xs : List (Nat × Nat × bvi.exp × metadata)) n m ys,
    bvi_tailrec.compile_each n xs = (m, ys) → W n (fsts xs) m (fsts ys)
  | [], n, m, ys, h => by
    rw [bvi_tailrec.compile_each] at h
    cases h; exact .nil _
  | (loc, arity, e, md) :: xs, n, m, ys, h => by
    rw [bvi_tailrec.compile_each] at h
    split at h
    · rcases hc : bvi_tailrec.compile_each n xs with ⟨m1, zs⟩
      rw [hc] at h; cases h
      exact .skip (tailrec_each_W xs _ _ _ hc)
    · rcases hc : bvi_tailrec.compile_each (n + bvl_to_bvi_namespaces) xs with ⟨m1, zs⟩
      rw [hc] at h; cases h
      exact .add (tailrec_each_W xs _ _ _ hc)

theorem tailrec_W {b n xs m ys} (h : bvi_tailrec.compile_prog b n xs = (m, ys)) :
    W n (fsts xs) m (fsts ys) := by
  unfold bvi_tailrec.compile_prog at h
  split at h
  · exact tailrec_each_W _ _ _ _ h
  · cases h; exact .refl _ _

theorem tmc_each_W : ∀ (xs : List (Nat × Nat × bvi.exp × metadata)) n m ys,
    bvi_tmc.compile_each n xs = (m, ys) → W n (fsts xs) m (fsts ys)
  | [], n, m, ys, h => by
    rw [bvi_tmc.compile_each] at h
    cases h; exact .nil _
  | (loc, arity, e, md) :: xs, n, m, ys, h => by
    rw [bvi_tmc.compile_each] at h
    split at h
    · rcases hc : bvi_tmc.compile_each n xs with ⟨m1, zs⟩
      rw [hc] at h; cases h
      exact .skip (tmc_each_W xs _ _ _ hc)
    · rcases hc : bvi_tmc.compile_each (n + bvl_to_bvi_namespaces) xs with ⟨m1, zs⟩
      rw [hc] at h; cases h
      exact .add (tmc_each_W xs _ _ _ hc)

theorem tmc_W {b n xs m ys} (h : bvi_tmc.compile_prog b n xs = (m, ys)) :
    W n (fsts xs) m (fsts ys) := by
  unfold bvi_tmc.compile_prog at h
  split at h
  · exact tmc_each_W _ _ _ _ h
  · cases h; exact .refl _ _

theorem tick_inline_all_fst {α : Type} (limit) : ∀ (xs : List (Nat × Nat × bvl.exp × α)) cs aux,
    fsts (bvl_inline.tick_inline_all limit cs xs aux).2 = fsts aux.reverse ++ fsts xs
  | [], cs, aux => by simp [bvl_inline.tick_inline_all]
  | (n, a, e, md) :: xs, cs, aux => by
    rw [bvl_inline.tick_inline_all]
    simp [tick_inline_all_fst limit xs]

theorem bvl_inline_fst {α : Type} (limit b k cs) (xs : List (Nat × Nat × bvl.exp × α)) :
    fsts (bvl_inline.compile_inc limit b k cs xs).2 = fsts xs := by
  have h := tick_inline_all_fst limit xs cs []
  simp only [bvl_inline.compile_inc, bvl_inline.tick_compile_prog, fsts, List.map_map] at *
  simpa using h

theorem bvi_inline_all_fst {α : Type} : ∀ (xs : List (Nat × Nat × bvi.exp × α)) cs,
    fsts (bvi_inline.inline_all cs xs).2 = fsts xs
  | [], cs => by simp [bvi_inline.inline_all]
  | (n, a, e, md) :: xs, cs => by
    simp [bvi_inline.inline_all, bvi_inline_all_fst xs]

theorem bvi_inline_fst {α : Type} (cs) (xs : List (Nat × Nat × bvi.exp × α)) :
    fsts (bvi_inline.compile_inc cs xs).2 = fsts xs := by
  have h := bvi_inline_all_fst xs cs
  simp only [bvi_inline.compile_inc, fsts, List.map_map] at *
  exact h

/-- Locations of the output of `compile_inc`. -/
theorem inc_mem {α : Type} {n} {ps : List (Nat × Nat × bvl.exp × α)} {m code}
    (h : bvl_to_bvi.compile_inc n ps = (m, code)) :
    ∀ v ∈ fsts code, 80 ≤ v ∧ v % 4 < 2 := by
  rcases hc : bvl_to_bvi.compile_list n ps with ⟨q, m'⟩
  simp only [bvl_to_bvi.compile_inc, hc, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  intro v hv
  rcases ((compile_list_rel hc).names v).1 hv with ⟨k, _, h⟩ | ⟨k, h, _⟩ <;>
    rw [nm_eq] at h <;> omega

theorem inc_nodup {α : Type} {n} {ps : List (Nat × Nat × bvl.exp × α)} {m code}
    (h : bvl_to_bvi.compile_inc n ps = (m, code)) (hd : (fsts ps).Nodup) : (fsts code).Nodup := by
  rcases hc : bvl_to_bvi.compile_list n ps with ⟨q, m'⟩
  simp only [bvl_to_bvi.compile_inc, hc, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact (compile_list_rel hc).nodup hd

/-- Locations of the output of `compile_prog`. -/
theorem prog_mem {s n p t q m} (h : bvl_to_bvi.compile_prog s n p = (t, q, m)) :
    ∀ v ∈ fsts q, 68 ≤ v ∧ (v < 80 ∨ v % 4 < 2) ∧ v ≠ 75 := by
  obtain ⟨g, code, rfl, r⟩ := compile_prog_split h
  intro v hv
  rw [fsts, List.map_append] at hv
  rcases List.mem_append.1 hv with hv | hv
  · have := (mem_stubs _ _ _).1 hv; omega
  · rcases (r.names v).1 hv with ⟨k, _, h⟩ | ⟨k, h, _⟩ <;> rw [nm_eq] at h <;> omega

theorem prog_nodup {s n p t q m} (h : bvl_to_bvi.compile_prog s n p = (t, q, m))
    (hd : (fsts p).Nodup) : (fsts q).Nodup := by
  obtain ⟨g, code, rfl, r⟩ := compile_prog_split h
  rw [fsts, List.map_append, List.nodup_append]
  refine ⟨by rw [stubs_fst]; decide, r.nodup hd, ?_⟩
  intro a ha b hb
  have := (mem_stubs _ _ _).1 ha
  rcases (r.names b).1 hb with ⟨k, _, h⟩ | ⟨k, h, _⟩ <;> rw [nm_eq] at h <;> omega

/-- The four BVI parts of `compile`. -/
theorem compile_split {start c prog loc code inl binl n1 n2 n3}
    (h : bvl_to_bvi.compile start c prog = (loc, code, inl, binl, n1, n2, n3)) :
    ∃ prog1 code1 code2 code3,
      bvl_inline.compile_prog c.inline_size_limit c.split_main_at_seq c.exp_cut prog = (inl, prog1) ∧
      bvl_to_bvi.compile_prog start 0 prog1 = (loc, code1, n1) ∧
      bvi_tailrec.compile_prog c.do_tailrec (bvl_num_stubs + 2) code1 = (n2, code2) ∧
      bvi_tmc.compile_prog c.do_tmc (bvl_num_stubs + 3) code2 = (n3, code3) ∧
      bvi_inline.compile_prog code3 = (binl, code) := by
  rcases h1 : bvl_inline.compile_prog c.inline_size_limit c.split_main_at_seq c.exp_cut prog with ⟨a1, p1⟩
  rcases h2 : bvl_to_bvi.compile_prog start 0 p1 with ⟨a2, p2, a3⟩
  rcases h3 : bvi_tailrec.compile_prog c.do_tailrec (bvl_num_stubs + 2) p2 with ⟨a4, p3⟩
  rcases h4 : bvi_tmc.compile_prog c.do_tmc (bvl_num_stubs + 3) p3 with ⟨a5, p4⟩
  rcases h5 : bvi_inline.compile_prog p4 with ⟨a6, p5⟩
  simp only [bvl_to_bvi.compile, h1, h2, h3, h4, h5, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨p1, p2, p3, p4, rfl, h2, h3, h4, h5⟩

theorem compile_locs {start c prog loc code inl binl n1 n2 n3}
    (h : bvl_to_bvi.compile start c prog = (loc, code, inl, binl, n1, n2, n3))
    (hd : (fsts prog).Nodup) : (∀ v ∈ fsts code, 68 ≤ v) ∧ (fsts code).Nodup := by
  obtain ⟨p1, c1, c2, c3, h1, h2, h3, h4, h5⟩ := compile_split h
  have e1 : fsts p1 = fsts prog := by
    have := bvl_inline_fst c.inline_size_limit c.split_main_at_seq c.exp_cut HOL.LN prog
    rwa [show bvl_inline.compile_inc _ _ _ _ prog = (inl, p1) from h1] at this
  have e5 : fsts code = fsts c3 := by
    have := bvi_inline_fst HOL.LN c3
    rwa [show bvi_inline.compile_inc _ c3 = (binl, code) from h5] at this
  have m1 := prog_mem h2
  have w2 := tailrec_W h3
  have w3 := tmc_W h4
  have e : bvl_num_stubs = 80 := rfl
  rw [e] at w2 w3
  have m2 : ∀ v ∈ fsts c2, 68 ≤ v ∧ v ≠ 75 ∧ (v < 80 ∨ v % 4 < 3) := by
    intro v hv
    rcases w2.mem v hv with h | ⟨j, h, _⟩
    · have := m1 v h; omega
    · omega
  have d2 := w2.nodup (prog_nodup h2 (e1 ▸ hd)) fun v hv j => by have := m1 v hv; omega
  rw [e5]
  refine ⟨fun v hv => ?_, w3.nodup d2 fun v hv j => by have := m2 v hv; omega⟩
  rcases w3.mem v hv with h | ⟨j, h, _⟩
  · exact (m2 v h).1
  · omega

/-- One incremental step up to tail recursion. -/
theorem inc_tailrec {b n1 n2 m1 m2 c1 c2} {ps : List (Nat × Nat × bvl.exp × metadata)}
    (h1 : bvl_to_bvi.compile_inc n1 ps = (m1, c1))
    (h2 : bvi_tailrec.compile_prog b n2 c1 = (m2, c2)) (hd : (fsts ps).Nodup) (h : n2 % 4 = 2) :
    (fsts c2).Nodup ∧ (∀ v ∈ fsts c2, v % 4 < 3) ∧ (80 ≤ n2 → ∀ v ∈ fsts c2, 80 ≤ v) := by
  have i := inc_mem h1
  have w := tailrec_W h2
  refine ⟨w.nodup (inc_nodup h1 hd) fun v hv j => by have := i v hv; omega, ?_, ?_⟩
  · intro v hv
    rcases w.mem v hv with h | ⟨j, h, _⟩
    · have := i v h; omega
    · omega
  · intro _ v hv
    rcases w.mem v hv with h | ⟨j, h, _⟩
    · have := i v h; omega
    · omega

end Aux.M11PartF
