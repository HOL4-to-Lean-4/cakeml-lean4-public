/-
  The case `Install` of `comp_correct`.
-/
import CakeML.Aux.M13PartM.CompMisc

open HOL wordLang word_to_stack stackLang stackSem wordSem asm backend_common
open Classical
noncomputable section
namespace Aux.M13PartM

/-! ### more bitmaps do not change the stack -/

theorem read_bitmap_more {α : Type} (m : List (word α)) : ∀ (l : List (word α)) bs,
    read_bitmap l = some bs → read_bitmap (l ++ m) = some bs
  | [], bs, h => by rw [read_bitmap] at h; cases h
  | w :: l, bs, h => by
    rw [List.cons_append]
    rw [read_bitmap] at h ⊢
    split at h
    · rename_i hw
      rw [if_pos hw]
      obtain ⟨b, h1, h2⟩ := Option.map_eq_some_iff.1 h
      rw [read_bitmap_more m l b h1]; exact congrArg some h2
    · rename_i hw
      rw [if_neg hw]; exact h

theorem full_read_more {α β : Type} {l : List (word α)} (m : List (word α)) {w : word_loc β} {bs}
    (h : full_read_bitmap l w = some bs) : full_read_bitmap (l ++ m) w = some bs := by
  cases w with
  | Loc a b => cases h
  | Word w =>
    unfold full_read_bitmap at h ⊢
    dsimp only at h ⊢
    split at h
    · cases h
    · rename_i hw
      rw [if_neg hw]
      by_cases hl : w2n (w-1) ≤ l.length
      · rw [List.drop_append_of_le_length hl]; exact read_bitmap_more m _ _ h
      · rw [List.drop_of_length_le (by omega), read_bitmap] at h; cases h

theorem abs_more {α β : Type} {bm : List (word α)} (m : List (word α)) : ∀ (xs : List (stack_frame β)) st ls r,
    abs_stack bm xs st ls = some r → abs_stack (bm ++ m) xs st ls = some r := by
  intro xs
  induction xs with
  | nil =>
    intro st ls r h
    obtain ⟨rfl, rfl, rfl⟩ := abs_nil h
    rw [abs_stack]; exact if_pos rfl
  | cons x xs ih =>
    intro st ls r h
    obtain ⟨n,l0,l,o⟩ := x
    cases o with
    | none =>
      obtain ⟨w, st', bits, ls', ys, rfl, rfl, h0, h1, h2, rfl⟩ := abs_none h
      exact abs_none_intro (full_read_more m h0) h1 (ih _ _ _ h2)
    | some o =>
      obtain ⟨loc, hv, w, st', bits, ls', ys, rfl, rfl, h0, h1, h2, rfl⟩ := abs_some h
      exact abs_some_intro (full_read_more m h0) h1 (ih _ _ _ h2)

theorem stack_rel_more {α β : Type} {bm : List (word α)} (m : List (word α)) {k hd : Nat} {xs : List (stack_frame α)}
    {th : Option (word_loc β)} {rest n lens}
    (h : stack_rel k hd xs th rest n bm lens) : stack_rel k hd xs th rest n (bm ++ m) lens := by
  obtain ⟨h1, r, h2, h3⟩ := h
  exact ⟨h1, r, abs_more m _ _ _ _ h2, h3⟩

theorem dom_union {β : Type} (a b : HOL.num_map β) (n : Nat) :
    sptree.domain (sptree.union a b) n ↔ sptree.domain a n ∨ sptree.domain b n := by
  rw [Aux.domain_iff, Aux.domain_iff, Aux.domain_iff, Aux.lookup_union]
  cases sptree.lookup n a <;> simp

theorem dom_fromAList {β : Type} (l : List (Nat × β)) (n : Nat) :
    sptree.domain (sptree.fromAList l) n ↔ n ∈ l.map Prod.fst := by
  rw [Aux.domain_iff, Aux.lookup_fromAList]
  constructor
  · rintro ⟨v, hv⟩
    exact Classical.byContradiction fun h => by
      rw [(Aux.ALOOKUP_none_iff _ _).2 h] at hv; cases hv
  · intro h
    cases hv : ALOOKUP l n with
    | some v => exact ⟨v, rfl⟩
    | none => exact absurd h ((Aux.ALOOKUP_none_iff _ _).1 hv)

theorem code_shape (qs : List (Nat × stackLang.prog × metadata)) :
    qs.map (fun (k,p,md) => (k,(p,md))) = qs := by
  exact (List.map_congr_left (fun x _ => rfl)).trans (List.map_id qs)

section
variable {α C F : Type}
variable {ac : asm_config} {k f f' extra : Nat} {lens : List Nat}
variable {s s1 s2 : wordSem.state α (Nat × C) F} {t t' t1 : stackSem.state α C F}

theorem comp_Install (ac : asm_config) (perf : Bool) (r1 r2 r3 r4 r5 : Nat) (ns : wordLang.cutsets)
    (bs : misc.app_list Nat × Nat) (kf : Nat × Nat × Nat) : comp ac perf (.Install r1 r2 r3 r4 r5 ns) bs kf =
    (wStackLoad ((wReg1 r4 kf).1 ++ (wReg2 r5 kf).1)
      (.Install (r1/2) (r2/2) (r3/2) (wReg1 r4 kf).2 (wReg2 r5 kf).2 0),bs) := by
  rw [comp.eq_def]

theorem flush_inv {β γ δ : Type} {cb : wordSem.buffer β γ} {w1 w2 d} {db : wordSem.buffer β δ}
    (h : wordSem.buffer_flush cb w1 w2 = some (d,db)) : d = cb.buffer ∧ db.buffer = [] ∧ db.space_left = cb.space_left := by
  unfold wordSem.buffer_flush at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

/-- The state after a stackLang `Install`. -/
def inst_state (t : stackSem.state α C F) (bm : List (word α)) (cb : wordSem.buffer α (Fin 8))
    (db : wordSem.buffer α α) (qs : List (Nat × stackLang.prog × metadata)) (l : Nat) :
    stackSem.state α C F :=
  {t with bitmaps := t.bitmaps ++ bm, code_buffer := cb, data_buffer := db
          code := sptree.union t.code (sptree.fromAList qs)
          regs := HOL.FUPDATE (stackSem.restrict_regs t.regs t.ffi_save_regs) (1,wordSem.Loc l 0)
          fp_regs := HOL.FEMPTY, compile_oracle := misc.shift_seq 1 t.compile_oracle}

/-- `Install` keeps the relation. -/
theorem SRel.install (h : SRel ac k f f' s t lens 0) {ns env} (hcut : wordSem.cut_env ns s.locals = some env)
    (hn : wordLang.every_name (fun x => x ≥ 2*k) ns) {bm0 : Nat} {cfg : C} {progs} (ho : s.compile_oracle 0 = ((bm0,cfg),progs))
    {qs fs bm i2} (hq : compile_word_to_stack ac false k progs (misc.app_list.Nil,bm0) = (qs,fs,bm,i2))
    {c' : C} (ho1 : (s.compile_oracle 1).1 = (i2,c')) (hd : s.data_buffer.buffer = (misc.append bm).map (fun x => n2w x))
    {cb} {db : wordSem.buffer α α} (hdb : db.buffer = [] ∧ db.space_left = s.data_buffer.space_left) {l : Nat} :
    SRel ac k f f' {s with code_buffer := cb, data_buffer := db
                           code := sptree.union s.code (sptree.fromAList progs)
                           locals := sptree.insert 2 (.Loc l 0) env
                           fp_regs := HOL.FEMPTY
                           compile_oracle := misc.shift_seq 1 s.compile_oracle
                           ptr_eq_oracle := s.ptr_eq_oracle.map (misc.shift_seq 1)
                           stack_max := none, stack_size := HOL.LN}
      (inst_state t ((misc.append bm).map (fun x => n2w x)) cb db qs l) lens 0 := by
  have hk := h.k4
  have hcu := h.cutHi hcut hn t.regs
  have o0 := h.oracle_ok 0
  rw [ho] at o0
  dsimp only at o0
  obtain ⟨o1, o2, o3, o4⟩ := o0
  have o4 := o4 rfl
  have hnil : misc.append (misc.app_list.Nil : misc.app_list Nat) = [] := rfl
  have hlen := compile_word_to_stack_IMP_LENGTH _ _ _ _ _ _ _ _ ⟨hq, by rw [hnil]; exact Nat.zero_le _⟩
  rw [hnil] at hlen
  simp only [List.length_nil, Nat.sub_zero] at hlen
  have hfst : qs.map Prod.fst = progs.map Prod.fst := MAP_FST_compile_word_to_stack _ _ _ _ _ _ _ hq
  have hlk : ∀ n v, sptree.lookup n t.code = some v → sptree.lookup n (sptree.union t.code (sptree.fromAList qs)) = some v := by
    intro n v hv; rw [Aux.lookup_union, hv]
  have hml : ((misc.append bm).map (fun x => (n2w x : word α))).length = (misc.append bm).length := List.length_map _
  exact { h with
    fp_regs := rfl, data_buffer := rfl, code_buffer := rfl
    oracle := by
      show misc.shift_seq 1 t.compile_oracle = _
      rw [h.oracle]; rfl
    oracle_ok := by
      intro n
      have h1 := h.oracle_ok (n+1)
      refine ⟨h1.1, h1.2.1, h1.2.2.1, ?_⟩
      rintro rfl
      show (s.compile_oracle 1).1.1 = (t.bitmaps ++ _).length
      rw [List.length_append, hml, ho1]; dsimp only; omega
    code_dom := by
      show sptree.domain (sptree.union t.code (sptree.fromAList qs)) = INSERT _ (INSERT _ (sptree.domain (sptree.union s.code _)))
      funext n
      apply propext
      rw [dom_union, h.code_dom, dom_fromAList, hfst]
      simp only [HOL.INSERT]
      rw [dom_union, dom_fromAList]
      simp only [or_assoc]
    code := by
      intro n wp a md hl
      have hl : sptree.lookup n (sptree.union s.code (sptree.fromAList progs)) = some (a,wp,md) := hl
      rw [Aux.lookup_union] at hl
      cases h1 : sptree.lookup n s.code with
      | some v =>
        simp only [h1] at hl
        cases hl
        obtain ⟨c1, c2, b, i, b2, i3, f0, sp, c3, c4, c5, c6, ⟨md', c7⟩, _⟩ := h.code n wp a md h1
        refine ⟨c1, c2, b, i, b2, i3, f0, sp, c3, c4, ?_, ?_, ⟨md', hlk _ _ c7⟩, ?_⟩
        · show _ ≤ (t.bitmaps ++ _).length
          rw [List.length_append]; omega
        · show isPREFIX _ ((t.bitmaps ++ _).drop _)
          rw [Aux.isPREFIX_iff] at c6 ⊢
          rw [List.drop_append_of_le_length c5]
          exact c6.trans (List.prefix_append _ _)
        · show (sptree.lookup n (HOL.LN : HOL.num_map Nat)).getD f0 = f0
          rw [Aux.lookup_LN]; rfl
      | none =>
        simp only [h1] at hl
        rw [Aux.lookup_fromAList] at hl
        have hmem := Aux.ALOOKUP_some_mem _ _ _ hl
        obtain ⟨b, i, b2, i3, f0, sp, c3, c4, c5, c6, c7⟩ := compile_word_to_stack_IMP_ALOOKUP progs k .Nil bm0 qs fs bm i2 n a wp md
          (t.bitmaps ++ (misc.append bm).map (fun x => (n2w x : word α))) ⟨hq, hl, by rw [hnil]; exact Nat.zero_le _, by
            rw [hnil, List.length_append, o4]; exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _), by
            rw [hnil, Aux.isPREFIX_iff, o4]
            show _ <+: List.drop (t.bitmaps.length - 0) _
            rw [Nat.sub_zero, List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append]
            exact List.prefix_refl _⟩
        have hnt : sptree.lookup n t.code = none := by
          cases h2 : sptree.lookup n t.code with
          | none => rfl
          | some v =>
            have h3 : sptree.domain t.code n := (Aux.domain_iff _ _).2 ⟨v, h2⟩
            rw [h.code_dom] at h3
            obtain ⟨x1, x2⟩ := o3 _ hmem
            rcases h3 with h3 | h3 | h3
            · exact absurd h3 x1
            · exact absurd h3 x2
            · obtain ⟨w, hw⟩ := (Aux.domain_iff _ _).1 h3
              rw [h1] at hw; cases hw
        refine ⟨o1 _ hmem, o2 _ hmem, b, i, b2, i3, f0, sp, c3, c4, c5, c6, ⟨md, ?_⟩, ?_⟩
        · show sptree.lookup n (sptree.union t.code (sptree.fromAList qs)) = _
          rw [Aux.lookup_union, hnt]
          dsimp only
          rw [Aux.lookup_fromAList]; exact c7
        · show (sptree.lookup n (HOL.LN : HOL.num_map Nat)).getD f0 = f0
          rw [Aux.lookup_LN]; rfl
    raise_stub := h.raise_stub.imp fun _ => hlk _ _
    consts_stub := h.consts_stub.imp fun _ => hlk _ _
    bufs := by
      have h1 := h.bufs
      show (t.bitmaps ++ _).length + db.buffer.length + db.space_left + 1 < _
      rw [hdb.1, hdb.2, List.length_append, ← hd]
      simpa using h1
    bm1 := by
      show 1 ≤ (t.bitmaps ++ _).length
      have := h.bm1
      rw [List.length_append]; omega
    bmhd := by
      show HD (t.bitmaps ++ _) = _
      rw [← h.bmhd]
      have := h.bm1
      cases hb : t.bitmaps with
      | nil => rw [hb] at this; exact absurd this (by simp)
      | cons a l => rfl
    size := ⟨h.size.1, h.size.2.1, fun sm hs => by cases hs⟩
    stack := stack_rel_more _ h.stack
    wf := M3PartA.wf_insert _ _ _ (cut_env_get hcut).1
    locals := by
      intro n v hv0
      have hv : sptree.lookup n (sptree.insert 2 (.Loc l 0) env) = some v := hv0
      clear hv0
      rw [Aux.lookup_insert] at hv
      split at hv
      · rename_i hn; subst hn; cases hv
        refine ⟨even_mod.2 rfl, ?_⟩
        rw [if_pos (by omega)]
        show HOL.FLOOKUP (HOL.FUPDATE _ (1,_)) 1 = _
        rw [look_upd, if_pos rfl]
      · obtain ⟨h1, h2⟩ := (cut_env_get hcut).2 n v hv
        obtain ⟨h3, h4⟩ := h.locals n v h1
        have h5 : n ≥ 2*k := h2.elim ((names_get hn).1 n) ((names_get hn).2 n)
        have h6 : ¬ n/2 < k := by omega
        rw [if_neg h6] at h4
        exact ⟨h3, by rw [if_neg h6]; exact h4⟩
    ptr := by
      show s.ptr_eq_oracle.map _ = none
      rw [h.ptr]; rfl }

theorem CC_Install (a b c d e : Nat) (ns : wordLang.cutsets) : CC ac (.Install a b c d e ns) s := by
  intro k f f' res s1 t bs bs' sprog lens he hr h hp hf hc hb _ hm
  obtain ⟨rfl, rfl, rfl⟩ := hp.2.2
  have hk := h.k4
  rw [wordSem.evaluate] at he
  rw [comp_Install] at hc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
  rcases hcut : wordSem.cut_env ns s.locals with _ | env <;> simp only [hcut] at he
  · cases he; exact absurd rfl hr
  revert he
  generalize hci : code_buffer_install (wordSem.get_var 2 s) (wordSem.get_var 4 s) (wordSem.get_var 6 s)
    (wordSem.mem_load_byte_aux s.memory s.mdomain s.be) s.code_buffer = r
  intro he
  rcases r with _ | ⟨bytes, cb⟩ <;> dsimp only at he
  · cases he; exact absurd rfl hr
  rcases h1 : wordSem.get_var d s with _ | (w1 | ⟨_,_⟩) <;> simp only [h1] at he <;>
    first | (cases he; exact absurd rfl hr) | skip
  rcases h2 : wordSem.get_var e s with _ | (w2 | ⟨_,_⟩) <;> simp only [h2] at he <;>
    first | (cases he; exact absurd rfl hr) | skip
  rcases ho : s.compile_oracle 0 with ⟨⟨bm0, cfg⟩, progs⟩
  simp only [ho] at he
  revert he
  generalize hfl : wordSem.buffer_flush s.data_buffer w1 w2 = r
  intro he
  rcases r with _ | ⟨data, db⟩ <;> dsimp only at he
  · cases he; exact absurd rfl hr
  rcases hq : compile_word_to_stack ac false k progs (misc.app_list.Nil,bm0) with ⟨qs, fs, bm, i2⟩
  obtain ⟨t2, e1, s2, f2, _, g1, g2⟩ := load12 h h1 h2
  have hcomp : s.compile (bm0,cfg) progs =
      (t2.compile cfg qs).map (fun bc => (bc.1, (misc.append bm).map (fun n => n2w n), (i2, bc.2))) := by
    rw [s2.compile]; dsimp only; rw [hq]
  rw [hcomp] at he
  rcases hct : t2.compile cfg qs with _ | ⟨bytes', c'⟩
  · simp only [hct, Option.map_none] at he; cases he; exact absurd rfl hr
  simp only [hct, Option.map_some] at he
  rcases progs with _ | ⟨⟨l, n0, p0, md0⟩, progs⟩
  · dsimp only at he; cases he; exact absurd rfl hr
  dsimp only at he
  split at he
  · rename_i hcond
    obtain ⟨rfl, hd, ho1⟩ := hcond
    cases he
    obtain ⟨x1, x2, x3⟩ := flush_inv hfl
    refine .of_eval (t1 := inst_state t2 ((misc.append bm).map (fun n => n2w n)) cb db qs l) ?_
      (s2.install hcut hp.2.1 ho hq ho1 (x1 ▸ hd) ⟨x2, x3⟩)
    have o1 : t2.compile_oracle 0 = (cfg, qs, (misc.append bm).map (fun n => n2w n)) := by
      rw [s2.oracle]
      show ((s.compile_oracle 0).1.2, (compile_word_to_stack ac false k (s.compile_oracle 0).2 (misc.app_list.Nil,(s.compile_oracle 0).1.1)).1,
        (misc.append (compile_word_to_stack ac false k (s.compile_oracle 0).2 (misc.app_list.Nil,(s.compile_oracle 0).1.1)).2.2.1).map (fun x => n2w x)) = _
      rw [ho]; dsimp only; rw [hq]
    have o2 : (misc.shift_seq 1 t2.compile_oracle 0).1 = c' := by
      show (t2.compile_oracle 1).1 = c'
      rw [s2.oracle]
      show (s.compile_oracle 1).1.2 = c'
      have ho1 : (s.compile_oracle 1).1 = (i2,c') := ho1
      rw [ho1]
    have o3 : ∃ q qs', qs = (l,q,md0)::qs' := by
      rw [compile_word_to_stack] at hq
      exact ⟨_, _, (congrArg Prod.fst hq).symm⟩
    obtain ⟨q, qs', rfl⟩ := o3
    have hbe : (t2.be = true) = s.be := propext s2.be
    have hci' : ∀ a b c, wordSem.get_var 2 s = a → wordSem.get_var 4 s = b → wordSem.get_var 6 s = c →
        code_buffer_install (stackSem.get_var (2/2) t2) (stackSem.get_var (4/2) t2) (stackSem.get_var (6/2) t2)
          (wordSem.mem_load_byte_aux t2.memory t2.mdomain (t2.be = true)) t2.code_buffer = some (bytes,cb) := by
      intro a b c ha hb hc
      rw [ha, hb, hc] at hci
      rcases a with _ | a
      · cases hci
      rcases b with _ | b
      · cases a <;> cases hci
      rcases c with _ | c
      · cases a <;> cases b <;> cases hci
      have g3 : stackSem.get_var (2/2) t2 = _ := s2.getLo ha (by omega)
      have g4 : stackSem.get_var (4/2) t2 = _ := s2.getLo hb (by omega)
      have g5 : stackSem.get_var (6/2) t2 = _ := s2.getLo hc (by omega)
      rw [g3, g4, g5, s2.memory, s2.mdomain, hbe, s2.code_buffer]
      exact hci
    have hci' := hci' _ _ _ rfl rfl rfl
    rw [e1, stackSem.evaluate]
    simp only [hci', g1, g2, o1, s2.use_stack, if_true, s2.data_buffer, hfl, hct, o2, hd, and_self]
    rw [code_shape]
    simp only [inst_state, s2.use_stack]
    rfl
  · cases he; exact absurd rfl hr

end
end Aux.M13PartM
