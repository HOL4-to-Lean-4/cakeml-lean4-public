import CakeML.Aux.M12PartA.ColourAtom

/-! Colouring of `ShareInst`, `Install` and `FFI`. -/

set_option pp.maxSteps 40
set_option linter.unusedSimpArgs false
open Classical
noncomputable section
namespace Aux.M12PartA.ColourSim
open HOL wordLang wordSem word_alloc

variable {α C F : Type} {f : Nat → Nat} {live : HOL.num_set}
  {lt : List (HOL.num_set × HOL.num_set)} {bits : Nat}
  {s : state α C F} {L : HOL.num_map (word_loc α)}

/-- Agreement of an auxiliary step on source and target locals. -/
def Same (D : HOL.set Nat) (f : Nat → Nat) (x y : Option (result α) × state α C F) : Prop :=
  x.1 = some .Error ∨ ∃ L', y = (x.1,{x.2 with locals := L'}) ∧
    ((x.1 = none ∧ Rel f D x.2.locals L') ∨ (¬ bad_fun_return x.1 ∧ x.2.locals = L'))

theorem Same.step {p p' : wordLang.prog} {x y : Option (result α) × state α C F}
    (hx : evaluate (p,s) = x) (hy : evaluate (p',{s with locals := L}) = y)
    (h : Same (sptree.domain live) f x y) : Step f live lt p p' s L := by
  obtain ⟨res,rst⟩ := x
  rcases h with h | ⟨L',hyy,h⟩
  · exact Step.err (by rw [hx]; exact h)
  · refine Step.ok res rst L' hx (hy.trans hyy) ?_
    rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · dsimp only at h1; subst h1; exact h2
    · dsimp only at h1 h2; subst h2; exact exit_same h1

theorem set_same {D : HOL.set Nat} {v : Nat} (x : Option (ffi.ffi_result F))
    (hr : ∀ w, Rel f D (sptree.insert v w s.locals) (sptree.insert (f v) w L)) :
    Same D f (sh_mem_set_var (β := α) x v s) (sh_mem_set_var x (f v) {s with locals := L}) := by
  cases x with
  | none => exact Or.inl rfl
  | some x =>
      cases x with
      | FFI_final o =>
          refine Or.inr ⟨HOL.LN,?_,Or.inr ⟨fun h => h,?_⟩⟩
          · simp only [sh_mem_set_var,flush_state,if_true]
          · simp only [sh_mem_set_var,flush_state,if_true]
      | FFI_return n b =>
          exact Or.inr ⟨sptree.insert (f v) _ L,rfl,Or.inl ⟨rfl,hr _⟩⟩

theorem store_same {D : HOL.set Nat} (hr : Rel f D s.locals L)
    (c : Prop) (x : ffi.ffi_result F)
    (g : state α C F → Option (result α) × state α C F)
    (hg : ∀ M, g {s with locals := M} = if c then (match x with
      | ffi.ffi_result.FFI_final outcome => (some (.FinalFFI outcome), flush_state True s)
      | ffi.ffi_result.FFI_return new_ffi _ => (none, {s with locals := M, ffi := new_ffi}))
      else (some .Error,{s with locals := M})) :
    Same D f (g s) (g {s with locals := L}) := by
  rw [show g s = _ from hg s.locals,hg]
  by_cases h : c
  · rw [if_pos h,if_pos h]
    cases x with
    | FFI_final o =>
        refine Or.inr ⟨HOL.LN,?_,Or.inr ⟨fun h => h,?_⟩⟩
        · simp only [flush_state,if_true]
        · simp only [flush_state,if_true]
    | FFI_return n b => exact Or.inr ⟨L,rfl,Or.inl ⟨rfl,hr⟩⟩
  · rw [if_neg h]; exact Or.inl rfl

theorem at_ShareInst (H : ExpLemma α C F) {op : asm.memop} {v : Nat} {e : wordLang.exp}
    (h : Hyp bits f (.ShareInst op v e) live lt s L) :
    Step f live lt (.ShareInst op v e) (apply_colour f (.ShareInst op v e)) s L := by
  rw [colour_unfold]
  simp only [apply_colour_fuel]
  cases hv : word_exp s e with
  | none => exact Step.err (by rw [evaluate]; simp only [hv])
  | some a =>
  have hv' := we H h.hr (fun n hn => by
    cases op <;> simp only [get_live,Bool.or_eq_true,decide_eq_true_eq,reduceCtorEq,or_false,
      false_or,or_true,true_or,if_true,if_false,domU] <;> exact Or.inl hn) hv
  cases a with
  | Loc l1 l2 => exact Step.err (by rw [evaluate]; simp only [hv])
  | Word a =>
  refine Same.step (x := share_inst op v a s) (y := share_inst op (f v) a {s with locals := L})
    (by rw [evaluate]; simp only [hv]) (by rw [evaluate]; simp only [hv']) ?_
  have hload : (∀ k, sptree.domain live k ∧ k ≠ v →
        sptree.domain (get_live bits (.ShareInst op v e) live lt) k) →
      sptree.domain (sptree.union (get_writes bits (.ShareInst op v e)) live) v →
      ∀ w, Rel f (sptree.domain live) (sptree.insert v w s.locals) (sptree.insert (f v) w L) :=
    fun h1 h2 w => rel_set h.hi h.sub h2 w (h.hr.mono h1)
  have hstore : sptree.domain (get_live bits (.ShareInst op v e) live lt) v →
      (∀ k, sptree.domain live k → sptree.domain (get_live bits (.ShareInst op v e) live lt) k) →
      ∀ (g : HOL.word α → state α C F → Option (result α) × state α C F),
      (∀ w, Same (sptree.domain live) f (g w s) (g w {s with locals := L})) →
      Same (sptree.domain live) f
        (match get_var v s with | some (.Word w) => g w s | _ => (some .Error,s))
        (match get_var (f v) {s with locals := L} with
          | some (.Word w) => g w {s with locals := L} | _ => (some .Error,{s with locals := L})) := by
    intro h1 _ g hg
    cases hw : get_var v s with
    | none => exact Or.inl rfl
    | some w =>
        have hw' := gv h.hr h1 hw
        cases w with
        | Loc l1 l2 => exact Or.inl rfl
        | Word w => simp only [hw']; exact hg w
  cases op with
  | Load =>
      exact set_same _ (hload (fun k hk => by simp [get_live,domU,domD]; exact Or.inr hk)
        (by simp [get_writes,domU,domI]))
  | Load8 =>
      exact set_same _ (hload (fun k hk => by simp [get_live,domU,domD]; exact Or.inr hk)
        (by simp [get_writes,domU,domI]))
  | Load16 =>
      exact set_same _ (hload (fun k hk => by simp [get_live,domU,domD]; exact Or.inr hk)
        (by simp [get_writes,domU,domI]))
  | Load32 =>
      exact set_same _ (hload (fun k hk => by simp [get_live,domU,domD]; exact Or.inr hk)
        (by simp [get_writes,domU,domI]))
  | Store =>
      have hl : ∀ k, sptree.domain live k →
          sptree.domain (get_live bits (.ShareInst .Store v e) live lt) k :=
        fun k hk => by simp [get_live,domU,domI]; exact Or.inr (Or.inr hk)
      exact hstore (by simp [get_live,domU,domI]) hl (fun w s => sh_mem_store a w s)
        (fun w => store_same (h.hr.mono hl) (s.sh_mdomain a)
          (ffi.call_FFI s.ffi (ffi.ffiname.SharedMem ffi.shmem_op.MappedWrite) [HOL.n2w 0] (HOL.word_to_bytes w False ++ HOL.word_to_bytes a False))
          (fun s => sh_mem_store a w s) (fun _ => rfl))
  | Store8 =>
      have hl : ∀ k, sptree.domain live k →
          sptree.domain (get_live bits (.ShareInst .Store8 v e) live lt) k :=
        fun k hk => by simp [get_live,domU,domI]; exact Or.inr (Or.inr hk)
      exact hstore (by simp [get_live,domU,domI]) hl (fun w s => sh_mem_store_byte a w s)
        (fun w => store_same (h.hr.mono hl) (s.sh_mdomain (HOL.byte_align a))
          (ffi.call_FFI s.ffi (ffi.ffiname.SharedMem ffi.shmem_op.MappedWrite) [HOL.n2w 1] ([HOL.get_byte (HOL.n2w 0) w False] ++ HOL.word_to_bytes a False))
          (fun s => sh_mem_store_byte a w s) (fun _ => rfl))
  | Store16 =>
      have hl : ∀ k, sptree.domain live k →
          sptree.domain (get_live bits (.ShareInst .Store16 v e) live lt) k :=
        fun k hk => by simp [get_live,domU,domI]; exact Or.inr (Or.inr hk)
      exact hstore (by simp [get_live,domU,domI]) hl (fun w s => sh_mem_store16 a w s)
        (fun w => store_same (h.hr.mono hl) (s.sh_mdomain (HOL.byte_align a))
          (ffi.call_FFI s.ffi (ffi.ffiname.SharedMem ffi.shmem_op.MappedWrite) [HOL.n2w 2] ((HOL.word_to_bytes w False).take 2 ++ HOL.word_to_bytes a False))
          (fun s => sh_mem_store16 a w s) (fun _ => rfl))
  | Store32 =>
      have hl : ∀ k, sptree.domain live k →
          sptree.domain (get_live bits (.ShareInst .Store32 v e) live lt) k :=
        fun k hk => by simp [get_live,domU,domI]; exact Or.inr (Or.inr hk)
      exact hstore (by simp [get_live,domU,domI]) hl (fun w s => sh_mem_store32 a w s)
        (fun w => store_same (h.hr.mono hl) (s.sh_mdomain (HOL.byte_align a))
          (ffi.call_FFI s.ffi (ffi.ffiname.SharedMem ffi.shmem_op.MappedWrite) [HOL.n2w 4] ((HOL.word_to_bytes w False).take 4 ++ HOL.word_to_bytes a False))
          (fun s => sh_mem_store32 a w s) (fun _ => rfl))

theorem inj_univ {D E : HOL.set Nat} (h : Inj f D) (hs : ∀ k, E k → D k) :
    HOL.INJ f E HOL.UNIV :=
  ⟨fun _ _ => trivial,fun a b ha hb => h a b (hs a ha) (hs b hb)⟩

theorem install_args {β γ δ ε : Type} {ptr : Option (word_loc α)} {len cptr : Option (word_loc β)}
    {m : HOL.word α → Option γ} {cb : buffer β δ} {r : List γ × buffer β ε}
    (h : code_buffer_install ptr len cptr m cb = some r) :
    (∃ a, ptr = some a) ∧ (∃ a, len = some a) ∧ ∃ a, cptr = some a := by
  cases ptr with
  | none => simp [code_buffer_install] at h
  | some a =>
      cases len with
      | none => simp [code_buffer_install] at h
      | some b =>
          cases cptr with
          | none => simp [code_buffer_install] at h
          | some c => exact ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩

theorem at_Install (K : CutLemma α) {r1 r2 r3 r4 r5 : Nat} {c : cutsets}
    (h : Hyp bits f (.Install r1 r2 r3 r4 r5 c) live lt s L) :
    Step f live lt (.Install r1 r2 r3 r4 r5 c) (apply_colour f (.Install r1 r2 r3 r4 r5 c)) s L := by
  rw [colour_unfold]
  simp only [apply_colour_fuel]
  have hsub : ∀ k, HOL.UNION (sptree.domain c.1) (sptree.domain c.2) k →
      sptree.domain (get_live bits (.Install r1 r2 r3 r4 r5 c) live lt) k := by
    intro k hk; simp only [get_live,domLI,domU]; exact Or.inr hk
  cases hc : cut_env c s.locals with
  | none => exact Step.err (by rw [evaluate]; simp only [hc])
  | some env =>
  obtain ⟨env',hc',hrel,_⟩ := cut_both K (inj_univ h.hl hsub) hc (h.hr.mono hsub)
  cases hi : code_buffer_install (ε := Fin 8) (get_var r1 s) (get_var r2 s) (get_var r3 s)
      (mem_load_byte_aux s.memory s.mdomain s.be) s.code_buffer with
  | none => exact Step.err (by rw [evaluate]; simp only [hc,hi])
  | some q =>
  obtain ⟨bytes,cb⟩ := q
  obtain ⟨⟨a1,h1⟩,⟨a2,h2⟩,⟨a3,h3⟩⟩ := install_args hi
  have h1' := gv h.hr (by simp only [get_live,domLI]; simp) h1
  have h2' := gv h.hr (by simp only [get_live,domLI]; simp) h2
  have h3' := gv h.hr (by simp only [get_live,domLI]; simp) h3
  have hi' := hi
  rw [h1,h2,h3] at hi'
  cases h4 : get_var r4 s with
  | none => exact Step.err (by rw [evaluate]; simp only [hc,hi,h4])
  | some a4 =>
  have h4' := gv h.hr (by simp only [get_live,domLI]; simp) h4
  cases a4 with
  | Loc l1 l2 => exact Step.err (by rw [evaluate]; simp only [hc,hi,h4])
  | Word a4 =>
  cases h5 : get_var r5 s with
  | none => exact Step.err (by rw [evaluate]; simp only [hc,hi,h4,h5])
  | some a5 =>
  have h5' := gv h.hr (by simp only [get_live,domLI]; simp) h5
  cases a5 with
  | Loc l1 l2 => exact Step.err (by rw [evaluate]; simp only [hc,hi,h4,h5])
  | Word a5 =>
  obtain ⟨cfg,progs,ho⟩ : ∃ cfg progs, s.compile_oracle 0 = (cfg,progs) := ⟨_,_,rfl⟩
  cases h6 : buffer_flush (γ := α) s.data_buffer a4 a5 with
  | none => exact Step.err (by rw [evaluate]; simp only [hc,hi,h4,h5,ho,h6])
  | some q =>
  obtain ⟨data,db⟩ := q
  cases h7 : s.compile cfg progs with
  | none => exact Step.err (by rw [evaluate]; simp only [hc,hi,h4,h5,ho,h6,h7])
  | some q =>
  obtain ⟨bytes',data',cfg'⟩ := q
  cases progs with
  | nil => exact Step.err (by rw [evaluate]; simp only [hc,hi,h4,h5,ho,h6,h7])
  | cons pr rest =>
  obtain ⟨k,pr⟩ := pr
  by_cases h8 : bytes = bytes' ∧ data = data' ∧ (misc.shift_seq 1 s.compile_oracle 0).1 = cfg'
  · refine Step.ok none
      {s with code_buffer := cb, data_buffer := db, code := sptree.union s.code (sptree.fromAList ((k,pr) :: rest)), locals := sptree.insert r1 (.Loc k 0) env, fp_regs := HOL.FEMPTY, compile_oracle := misc.shift_seq 1 s.compile_oracle, ptr_eq_oracle := s.ptr_eq_oracle.map (misc.shift_seq 1), stack_max := none, stack_size := HOL.LN}
      (sptree.insert (f r1) (.Loc k 0) env')
      (by rw [evaluate]; simp only [hc,hi,h4,h5,ho,h6,h7]; rw [if_pos h8])
      (by rw [evaluate]; simp only [hc',h1',h2',h3',hi',h4',h5',ho,h6,h7]; rw [if_pos h8]) ?_
    exact rel_set h.hi h.sub (by simp only [get_writes,domU,domI]; simp) _ hrel.to
  · exact Step.err (by rw [evaluate]; simp only [hc,hi,h4,h5,ho,h6,h7]; rw [if_neg h8])

theorem at_FFI (K : CutLemma α) {i : mlstring.mlstring} {p1 n1 p2 n2 : Nat} {c : cutsets}
    (h : Hyp bits f (.FFI i p1 n1 p2 n2 c) live lt s L) :
    Step f live lt (.FFI i p1 n1 p2 n2 c) (apply_colour f (.FFI i p1 n1 p2 n2 c)) s L := by
  rw [colour_unfold]
  simp only [apply_colour_fuel]
  have hsub : ∀ k, HOL.UNION (sptree.domain c.1) (sptree.domain c.2) k →
      sptree.domain (get_live bits (.FFI i p1 n1 p2 n2 c) live lt) k := by
    intro k hk; simp only [get_live,domI,domU]; exact Or.inr (Or.inr (Or.inr (Or.inr hk)))
  cases h1 : get_var n1 s with
  | none => exact Step.err (by rw [evaluate]; simp only [h1])
  | some a1 =>
  have h1' := gv h.hr (by simp only [get_live,domI]; simp) h1
  cases a1 with
  | Loc l1 l2 => exact Step.err (by rw [evaluate]; simp only [h1])
  | Word a1 =>
  cases h2 : get_var p1 s with
  | none => exact Step.err (by rw [evaluate]; simp only [h1,h2])
  | some a2 =>
  have h2' := gv h.hr (by simp only [get_live,domI]; simp) h2
  cases a2 with
  | Loc l1 l2 => exact Step.err (by rw [evaluate]; simp only [h1,h2])
  | Word a2 =>
  cases h3 : get_var n2 s with
  | none => exact Step.err (by rw [evaluate]; simp only [h1,h2,h3])
  | some a3 =>
  have h3' := gv h.hr (by simp only [get_live,domI]; simp) h3
  cases a3 with
  | Loc l1 l2 => exact Step.err (by rw [evaluate]; simp only [h1,h2,h3])
  | Word a3 =>
  cases h4 : get_var p2 s with
  | none => exact Step.err (by rw [evaluate]; simp only [h1,h2,h3,h4])
  | some a4 =>
  have h4' := gv h.hr (by simp only [get_live,domI]; simp) h4
  cases a4 with
  | Loc l1 l2 => exact Step.err (by rw [evaluate]; simp only [h1,h2,h3,h4])
  | Word a4 =>
  cases hc : cut_env c s.locals with
  | none => exact Step.err (by rw [evaluate]; simp only [h1,h2,h3,h4,hc])
  | some env =>
  obtain ⟨env',hc',hrel,_⟩ := cut_both K (inj_univ h.hl hsub) hc (h.hr.mono hsub)
  cases h5 : misc.read_bytearray a2 (HOL.w2n a1) (mem_load_byte_aux s.memory s.mdomain s.be) with
  | none => exact Step.err (by rw [evaluate]; simp only [h1,h2,h3,h4,hc,h5])
  | some b1 =>
  cases h6 : misc.read_bytearray a4 (HOL.w2n a3) (mem_load_byte_aux s.memory s.mdomain s.be) with
  | none => exact Step.err (by rw [evaluate]; simp only [h1,h2,h3,h4,hc,h5,h6])
  | some b2 =>
  cases h7 : ffi.call_FFI s.ffi (.ExtCall i) b1 b2 with
  | FFI_final o =>
      refine Step.ok (some (.FinalFFI o)) (flush_state True s) HOL.LN
        (by rw [evaluate]; simp only [h1,h2,h3,h4,hc,h5,h6,h7])
        (by rw [evaluate]; simp only [h1',h2',h3',h4',hc',h5,h6,h7,flush_state,if_true])
        (by simp only [flush_state,if_true]; exact rfl)
  | FFI_return n b =>
      exact Step.ok none
        {s with memory := write_bytearray a4 b s.memory s.mdomain s.be, locals := env, fp_regs := HOL.FEMPTY, ffi := n}
        env' (by rw [evaluate]; simp only [h1,h2,h3,h4,hc,h5,h6,h7])
        (by rw [evaluate]; simp only [h1',h2',h3',h4',hc',h5,h6,h7]) hrel.to

end Aux.M12PartA.ColourSim
