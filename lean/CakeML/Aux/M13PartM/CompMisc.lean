/-
  The cases `FFI` and `StoreConsts` of `comp_correct`.
-/
import CakeML.Aux.M13PartM.CompExit
import CakeML.Aux.M13PartM.Bitmap

open HOL wordLang word_to_stack stackLang stackSem wordSem asm backend_common
open Classical
noncomputable section
namespace Aux.M13PartM

section
variable {α C F : Type}
variable {ac : asm_config} {k f f' extra : Nat} {lens : List Nat}
variable {s s1 s2 : wordSem.state α (Nat × C) F} {t t' t1 : stackSem.state α C F}

theorem names_get {P : Nat → Prop} {ns : wordLang.cutsets} (h : wordLang.every_name P ns) :
    (∀ n, (sptree.lookup n ns.1).isSome → P n) ∧ (∀ n, (sptree.lookup n ns.2).isSome → P n) := by
  obtain ⟨h1, h2⟩ := h
  have h1 := (Aux.M12PartF.every_iff _ _).1 h1
  have h2 := (Aux.M12PartF.every_iff _ _).1 h2
  constructor
  · intro n hn
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hn
    exact h1 n (List.mem_map.2 ⟨(n,v), (Aux.M12PartE.mem_toAList _ _ _).2 hv, rfl⟩)
  · intro n hn
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hn
    exact h2 n (List.mem_map.2 ⟨(n,v), (Aux.M12PartE.mem_toAList _ _ _).2 hv, rfl⟩)

/-- Registers do not matter once only stack variables are left. -/
theorem SRel.cutHi (h : SRel ac k f f' s t lens extra) {ns e} (hc : wordSem.cut_env ns s.locals = some e)
    (hn : wordLang.every_name (fun x => x ≥ 2*k) ns) (rg) :
    SRel ac k f f' {s with locals := e} {t with regs := rg} lens extra :=
  { h.cut hc with
    locals := by
      intro n v hv
      obtain ⟨h1, h2⟩ := (cut_env_get hc).2 n v hv
      obtain ⟨h3, h4⟩ := h.locals n v h1
      have h5 : n ≥ 2*k := h2.elim ((names_get hn).1 n) ((names_get hn).2 n)
      have h6 : ¬ n/2 < k := by omega
      rw [if_neg h6] at h4
      exact ⟨h3, by rw [if_neg h6]; exact h4⟩ }

theorem CC_FFI (index : mlstring.mlstring) (a b c d : Nat) (ns : wordLang.cutsets) : CC ac (.FFI index a b c d ns) s := by
  intro k f f' res s1 t bs bs' sprog lens he hr h hp hf hc _ _ hm
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hp.2.2
  have hk := h.k4
  rw [wordSem.evaluate] at he
  rw [comp.eq_def] at hc; cases hc
  rcases h1 : wordSem.get_var 4 s with _ | (w1 | ⟨_,_⟩) <;> simp only [h1] at he <;>
    first | (cases he; exact absurd rfl hr) | skip
  rcases h2 : wordSem.get_var 2 s with _ | (w2 | ⟨_,_⟩) <;> simp only [h2] at he <;>
    first | (cases he; exact absurd rfl hr) | skip
  rcases h3 : wordSem.get_var 8 s with _ | (w3 | ⟨_,_⟩) <;> simp only [h3] at he <;>
    first | (cases he; exact absurd rfl hr) | skip
  rcases h4 : wordSem.get_var 6 s with _ | (w4 | ⟨_,_⟩) <;> simp only [h4] at he <;>
    first | (cases he; exact absurd rfl hr) | skip
  rcases hcut : wordSem.cut_env ns s.locals with _ | env <;> simp only [hcut] at he
  · cases he; exact absurd rfl hr
  rcases h5 : misc.read_bytearray w2 (w2n w1) (wordSem.mem_load_byte_aux s.memory s.mdomain s.be) with _ | by1 <;>
    simp only [h5] at he
  · cases he; exact absurd rfl hr
  rcases h6 : misc.read_bytearray w4 (w2n w3) (wordSem.mem_load_byte_aux s.memory s.mdomain s.be) with _ | by2 <;>
    simp only [h6] at he
  · cases he; exact absurd rfl hr
  have g1 : stackSem.get_var (4/2) t = _ := h.getLo h1 (by omega)
  have g2 : stackSem.get_var (2/2) t = _ := h.getLo h2 (by omega)
  have g3 : stackSem.get_var (8/2) t = _ := h.getLo h3 (by omega)
  have g4 : stackSem.get_var (6/2) t = _ := h.getLo h4 (by omega)
  have hbe : (t.be = true) = s.be := propext h.be
  have e1 : ∀ r, ffi.call_FFI s.ffi (.ExtCall index) by1 by2 = r →
      stackSem.evaluate (.FFI index (2/2) (4/2) (6/2) (8/2) 0,t) = (match r with
        | .FFI_final outcome => (some (.FinalFFI outcome),t)
        | .FFI_return new_ffi new_bytes => (none,{t with
            memory := wordSem.write_bytearray w4 new_bytes s.memory s.mdomain s.be
            regs := stackSem.restrict_regs t.regs t.ffi_save_regs, fp_regs := HOL.FEMPTY, ffi := new_ffi})) := by
    intro r hr
    rw [stackSem.evaluate]
    simp only [g1, g2, g3, g4, h.memory, h.mdomain, hbe, h5, h6, h.ffi, hr]
    cases r <;> rfl
  revert he
  generalize hcf : ffi.call_FFI s.ffi (.ExtCall index) by1 by2 = r
  have e1 := e1 r hcf
  intro he
  cases r with
  | FFI_final outcome =>
    cases he
    exact .of_eval e1 ⟨(flush_ffi s).trans h.ffi.symm, (flush_clock s).trans h.clock⟩
  | FFI_return nf nb =>
    cases he
    refine .of_eval e1 ?_
    exact { h.cutHi hcut hp.2.1 (stackSem.restrict_regs t.regs t.ffi_save_regs) with
      memory := rfl, ffi := rfl, fp_regs := rfl }

/-! ### `StoreConsts` -/

theorem chunk_bits_eq : ∀ ws, word_to_stack.chunk_to_bits ws = cbits ws
  | [] => rfl
  | (b,i) :: ws => by
    rw [word_to_stack.chunk_to_bits, cbits, chunk_bits_eq ws]
    split <;> rfl

theorem comp_StoreConsts (ac : asm_config) (perf : Bool) (a b c d : Nat) (ws : List (Prop × Int)) (bs : misc.app_list Nat × Nat)
    (kf : Nat × Nat × Nat) : comp ac perf (.StoreConsts a b c d ws) bs kf =
    (.Seq (const_inst 1 (Int.ofNat bs.2)) (.StoreConsts kf.1 (kf.1+1) (some wordLang.store_consts_stub_location)),
      (insert_bitmap (const_words_to_bitmap (asm.isa_bits ac) ws ws.length) bs).1) := by
  rw [comp.eq_def]; rfl

theorem i2w_nat (n : Nat) : (i2w (Int.ofNat n) : word α) = n2w n := by
  rw [Aux.M12PartF.i2w_ofInt]; exact BitVec.ofInt_natCast _ _

theorem n2w_num (i : Int) : (n2w (HOL.Num (i % Int.ofNat (2^dimindex α))) : word α) = i2w i := by
  rw [Aux.M12PartF.i2w_ofInt, Aux.M12PartF.num_natAbs]
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat _ _).toNat = _
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have h1 : (0:Int) < Int.ofNat (2^dimindex α) := Int.ofNat_lt.2 (Nat.two_pow_pos _)
  have h2 := Int.emod_nonneg i (Int.ne_of_gt h1)
  have h3 := Int.emod_lt_of_pos i h1
  have h4 : (i % Int.ofNat (2^dimindex α)).natAbs < 2^dimindex α := by
    have : ((i % Int.ofNat (2^dimindex α)).natAbs : Int) < Int.ofNat (2^dimindex α) := by
      rw [Int.natAbs_of_nonneg h2]; exact h3
    exact Int.ofNat_lt.1 this
  rw [Nat.mod_eq_of_lt h4]
  show _ = (i % Int.ofNat (2^dimindex α)).toNat
  omega

theorem map_chunk (ws : List (Prop × Int)) :
    (word_to_stack.chunk_to_bitmap (dimindex α) ws).map (fun n => (n2w n : word α)) = bitmap_chunk ws := by
  unfold word_to_stack.chunk_to_bitmap bitmap_chunk
  rw [List.map_cons, chunk_bits_eq, chunk_eq, List.map_map]
  congr 1
  exact List.map_congr_left fun p _ => n2w_num p.2

theorem map_consts : ∀ (n : Nat) (ws : List (Prop × Int)),
    (word_to_stack.const_words_to_bitmap (dimindex α) ws n).map (fun n => (n2w n : word α)) = bitmap_consts ws n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ws
    rw [word_to_stack.const_words_to_bitmap, bitmap_consts]
    split
    · exact map_chunk ws
    · rw [List.map_append, map_chunk, ih _ (by omega)]

theorem look_dom (m : HOL.fmap Nat (word_loc α)) (v r : Nat) :
    HOL.FLOOKUP (HOL.fdomsub m v) r = if r = v then none else HOL.FLOOKUP m r := by
  unfold HOL.FLOOKUP HOL.fdomsub
  rw [Aux.look_DRESTRICT]
  by_cases h : r = v <;> simp [HOL.COMPL, HOL.INSERT, HOL.EMPTY, h]

/-- The bitmaps made by `insert_bitmap` lie at the returned position. -/
theorem BM.at {bs : misc.app_list Nat × Nat} {ws : List Nat} (h : BM bs (insert_bitmap ws bs).1 t) :
    ∃ xs ys, xs.length = bs.2 ∧ t.bitmaps = xs ++ ws.map (fun n => n2w n) ++ ys := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [Aux.isPREFIX_iff] at h3
  obtain ⟨ys, h3⟩ := h3
  have h4 : misc.append (insert_bitmap ws bs).1.1 = misc.append bs.1 ++ ws := by
    show misc.append (.Append bs.1 (.List ws)) = _
    rw [append_Append, append_List]
  rw [h4] at h3
  have h3 : (misc.append bs.1 ++ ws).map (fun n => (n2w n : word α)) ++ ys =
    t.bitmaps.drop (bs.2 - (misc.append bs.1).length) := h3
  refine ⟨t.bitmaps.take (bs.2 - (misc.append bs.1).length) ++ (misc.append bs.1).map (fun n => n2w n), ys, ?_, ?_⟩
  · rw [List.length_append, List.length_take, List.length_map]; omega
  · rw [List.append_assoc, List.append_assoc, ← List.append_assoc (List.map _ _), ← List.map_append, h3,
      List.take_append_drop]

theorem CC_StoreConsts (a b c d : Nat) (ws : List (Prop × Int)) : CC ac (.StoreConsts a b c d ws) s := by
  intro k f f' res s1 t bs bs' sprog lens he hr h hp hf hc hb _ hm
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hp.2.2
  have hk := h.k4
  rw [wordSem.evaluate] at he
  rw [comp_StoreConsts] at hc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
  rcases h1 : wordSem.get_var 4 s with _ | (w1 | ⟨_,_⟩) <;> simp only [h1] at he <;>
    first | (cases he; exact absurd rfl hr) | skip
  rcases h2 : wordSem.get_var 6 s with _ | (w2 | ⟨_,_⟩) <;> simp only [h2] at he <;>
    first | (cases he; exact absurd rfl hr) | skip
  rcases Classical.em (¬ wordSem.const_addresses w1 ws s.mdomain) with h3 | h3
  · rw [if_pos h3] at he; cases he; exact absurd rfl hr
  have h3 := not_not.1 h3
  rw [if_neg (not_not_intro h3)] at he
  cases he
  obtain ⟨xs, ys, hx, hy⟩ := hb.at
  rw [h.isa, map_consts] at hy
  have hbs : bs.2 < dimword α := by
    have h4 := h.bufs
    have h5 := congrArg List.length hy
    rw [List.length_append, List.length_append] at h5
    omega
  have g1 : stackSem.get_var (4/2) t = _ := h.getLo h1 (by omega)
  have g2 : stackSem.get_var (6/2) t = _ := h.getLo h2 (by omega)
  have hcw := copy_words_consts h.good w2 ys s.mdomain _ ws xs w1 s.memory rfl h3
  rw [hx, ← hy] at hcw
  let m1 := wordSem.const_writes w1 w2 (ws.map (fun p => (p.1, i2w p.2))) s.memory
  let a1 : word α := w1 + bytes_in_word * n2w ws.length
  let t0 : stackSem.state α C F := stackSem.set_var 1 (.Word (i2w (Int.ofNat bs.2))) t
  let t1 : stackSem.state α C F := stackSem.unset_var 0 (stackSem.set_var k (.Word 1) (stackSem.set_var (k+1) (.Word 1)
    (stackSem.set_var 1 (.Word 1) (stackSem.set_var 2 (.Word a1) {t0 with memory := m1}))))
  have e2 : stackSem.evaluate (.StoreConsts k (k+1) (some wordLang.store_consts_stub_location),t0) = (none,t1) := by
    rw [stackSem.evaluate, if_neg]
    · unfold stackSem.store_const_sem
      rw [if_neg]
      · have i1 : stackSem.get_var 1 t0 = some (.Word (i2w (Int.ofNat bs.2))) := sget_set _ _ _
        have i2 : stackSem.get_var 2 t0 = some (.Word w1) := (sget_set_ne _ _ (by omega)).trans g1
        have i3 : stackSem.get_var 3 t0 = some (.Word w2) := (sget_set_ne _ _ (by omega)).trans g2
        have i4 : w2n (i2w (Int.ofNat bs.2) : word α) = bs.2 := by rw [i2w_nat]; exact n2w_lt hbs
        have i5 : stackSem.copy_words bs.2 w1 w2 t0.bitmaps t0.mdomain t0.memory = some (a1,m1) := by
          rw [← hcw]
          show stackSem.copy_words bs.2 w1 w2 t.bitmaps t.mdomain t.memory = _
          rw [h.memory, h.mdomain]
        simp only [i1, i2, i3, i4, i5]
        have i6 : t0.use_alloc = true := h.use_alloc
        show (none, if t0.use_alloc = true then _ else _) = _
        rw [if_pos i6]
      · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
          List.Pairwise.nil, and_true, not_not]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
          first | omega | (intro x hx; cases hx)
    · have j1 : t0.use_store = true := h.use_store
      have j2 : t0.use_alloc = true := h.use_alloc
      obtain ⟨md, j3⟩ := h.consts_stub
      rintro (j | j | j)
      · exact j j1
      · exact j.1 j2
      · refine j ?_
        show (sptree.lookup _ t.code).map Prod.fst = _
        rw [j3]; rfl
  refine .of_eval (t1 := t1) ((ev_Seq_none (ev_const_inst 1 _ t) _).trans e2) ?_
  have rg : ∀ r, r ≠ 0 → r ≠ 1 → r ≠ 2 → r < k → HOL.FLOOKUP t1.regs r = HOL.FLOOKUP t.regs r := by
    intro r r0 r1 r2 r3
    show HOL.FLOOKUP (HOL.fdomsub (HOL.FUPDATE (HOL.FUPDATE (HOL.FUPDATE (HOL.FUPDATE (HOL.FUPDATE t.regs _) _) _) _) _) 0) r = _
    rw [look_dom, if_neg r0, look_upd, if_neg (by omega), look_upd, if_neg (by omega), look_upd, if_neg r1,
      look_upd, if_neg r2, look_upd, if_neg r1]
  have rg2 : HOL.FLOOKUP t1.regs 2 = some (.Word a1) := by
    show HOL.FLOOKUP (HOL.fdomsub (HOL.FUPDATE (HOL.FUPDATE (HOL.FUPDATE (HOL.FUPDATE (HOL.FUPDATE t.regs _) _) _) _) _) 0) 2 = _
    rw [look_dom, if_neg (by omega), look_upd, if_neg (by omega), look_upd, if_neg (by omega), look_upd, if_neg (by omega),
      look_upd, if_pos rfl]
  exact { h with
    memory := rfl
    wf := M3PartA.wf_insert _ _ _ (M3PartA.wf_insert _ _ _ (Aux.M12PartA.wf_delete _ _ (Aux.M12PartA.wf_delete _ _ h.wf)))
    locals := by
      intro n v hv0
      have hv : sptree.lookup n (sptree.insert 4 (.Word a1) (sptree.insert 6 (.Word w2)
        (sptree.delete 0 (sptree.delete 2 s.locals)))) = some v := hv0
      clear hv0
      rw [Aux.lookup_insert] at hv
      split at hv
      · rename_i hn; subst hn; cases hv
        exact ⟨even_mod.2 rfl, by rw [if_pos (by omega)]; exact rg2⟩
      rw [Aux.lookup_insert] at hv
      split at hv
      · rename_i hn; subst hn; cases hv
        exact ⟨even_mod.2 rfl, by rw [if_pos (by omega)]; exact (rg 3 (by omega) (by omega) (by omega) (by omega)).trans g2⟩
      rw [Aux.lookup_delete, Aux.lookup_delete] at hv
      split at hv
      · cases hv
      split at hv
      · cases hv
      obtain ⟨h5, h6⟩ := h.locals n v hv
      refine ⟨h5, ?_⟩
      have h7 := even_mod.1 h5
      split at h6
      · rename_i h8
        rw [if_pos h8, rg _ (by omega) (by omega) (by omega) h8]; exact h6
      · rename_i h8
        rw [if_neg h8]; exact h6 }

end
end Aux.M13PartM
