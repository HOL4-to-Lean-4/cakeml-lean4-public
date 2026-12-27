import CakeML.Compiler.Backend.Semantics.StackProps
import CakeML.Compiler.Backend.StackRawcall
import CakeML.Prelude.M16Library
import CakeML.Aux.M20PartQ.Whole
import CakeML.Aux.M20PartS.Preservation
import CakeML.Aux.M20PartU.Semantics

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace stack_rawcallProof
open HOL
open backend_common (metadata)
open sptree (domain lookup)
open stackLang (StackAlloc prog)
open stackSem (state)
open stack_rawcall (comp_top)

/- HOL4: ∀i code. state_ok i code ⇔ ∀n v. lookup n i = SOME v ⇒ ∃p md. lookup n code = SOME (Seq (StackAlloc v) p,md) -/
def state_ok {α : Type} (i : spt Nat) (code : spt (prog × α)) : Prop :=
  ∀ (n v : Nat), lookup n i = some v → ∃ p md, lookup n code = some (stackLang.Seq (StackAlloc v) p, md)

/- HOL4: ∀i s t.
    state_rel i s t ⇔
    ∃c. domain c = domain s.code ∧ t = s with code := c ∧ state_ok i s.code ∧
        ∀n b. lookup n s.code = SOME b ⇒ ∃i. state_ok i s.code ∧ lookup n c = SOME (comp_top i (FST b),SND b) -/
def state_rel {α β γ : Type} (i : spt Nat) (s : state α β γ) (t : state α β γ) : Prop :=
  ∃ c,
    domain c = domain (state.code s) ∧
      t = { s with code := c } ∧
        state_ok i (state.code s) ∧
          ∀ (n : Nat) (b : prog × metadata),
            lookup n (state.code s) = some b →
              ∃ i, state_ok i (state.code s) ∧ lookup n c = some (comp_top i (Prod.fst b), Prod.snd b)

end stack_rawcallProof

namespace stack_rawcallProof
open HOL
open asm (asm_config inst)
open backend_common (metadata)
open ffi (Fail behaviour ffi_state)
open sptree (domain fromAList lookup)
open stackLang (Call Inst StackFree prog store_name)
open stackProps (alloc_arg call_args extract_labels reg_bound stack_asm_name stack_asm_remove stack_get_handler_labels)
open stackSem (evaluate find_code get_labels result semantics state)
open stack_rawcall (collect_info comp comp_seq comp_top compile)
open wordSem (Word buffer word_loc)

/- HOL4: ∀i s t.
    state_rel i s t ⇔
    domain t.code = domain s.code ∧ t.regs = s.regs ∧ t.fp_regs = s.fp_regs ∧ t.store = s.store ∧ t.stack = s.stack ∧
    t.stack_space = s.stack_space ∧ t.memory = s.memory ∧ t.mdomain = s.mdomain ∧ t.sh_mdomain = s.sh_mdomain ∧
    t.bitmaps = s.bitmaps ∧ t.compile = s.compile ∧ t.compile_oracle = s.compile_oracle ∧
    t.code_buffer = s.code_buffer ∧ t.data_buffer = s.data_buffer ∧ t.gc_fun = s.gc_fun ∧ (t.use_stack ⇔ s.use_stack) ∧
    (t.use_store ⇔ s.use_store) ∧ (t.use_alloc ⇔ s.use_alloc) ∧ t.clock = s.clock ∧ t.ffi = s.ffi ∧
    t.ffi_save_regs = s.ffi_save_regs ∧ (t.be ⇔ s.be) ∧ state_ok i s.code ∧
    ∀n b. lookup n s.code = SOME b ⇒ ∃i. state_ok i s.code ∧ lookup n t.code = SOME (comp_top i (FST b),SND b) -/
theorem state_rel_thm {α β γ : Type} (i : spt Nat) (s : state α β γ) (t : state α β γ) :
    state_rel i s t =
      (domain (state.code t) = domain (state.code s) ∧
        state.regs t = state.regs s ∧
          state.fp_regs t = state.fp_regs s ∧
            state.store t = state.store s ∧
              state.stack t = state.stack s ∧
                state.stack_space t = state.stack_space s ∧
                  state.memory t = state.memory s ∧
                    state.mdomain t = state.mdomain s ∧
                      state.sh_mdomain t = state.sh_mdomain s ∧
                        state.bitmaps t = state.bitmaps s ∧
                          state.compile t = state.compile s ∧
                            state.compile_oracle t = state.compile_oracle s ∧
                              state.code_buffer t = state.code_buffer s ∧
                                state.data_buffer t = state.data_buffer s ∧
                                  state.gc_fun t = state.gc_fun s ∧
                                    (state.use_stack t = true) = (state.use_stack s = true) ∧
                                      (state.use_store t = true) = (state.use_store s = true) ∧
                                        (state.use_alloc t = true) = (state.use_alloc s = true) ∧
                                          state.clock t = state.clock s ∧
                                            state.ffi t = state.ffi s ∧
                                              state.ffi_save_regs t = state.ffi_save_regs s ∧
                                                (state.be t = true) = (state.be s = true) ∧
                                                  state_ok i (state.code s) ∧
                                                    ∀ (n : Nat) (b : prog × metadata),
                                                      lookup n (state.code s) = some b →
                                                        ∃ i,
                                                          state_ok i (state.code s) ∧
                                                            lookup n (state.code t) =
                                                              some (comp_top i (Prod.fst b), Prod.snd b)) := by
  apply propext
  constructor
  · rintro ⟨c, d, rfl, ok, h⟩
    exact ⟨d,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,ok,h⟩
  · rintro ⟨d,a,b,c,e,f,g,h,j,k,l,m,n,o,p,q,u,v,w,x,y,z,ok,H⟩
    refine ⟨t.code,d,?_,ok,H⟩
    have boolEq (x y : Bool) (h : (x = true) = (y = true)) : x = y := by
      cases x <;> cases y <;> simp at h ⊢ <;> contradiction
    have a1 := boolEq _ _ q
    have a2 := boolEq _ _ u
    have a3 := boolEq _ _ v
    have a4 := boolEq _ _ z
    rw [← a,← b,← c,← e,← f,← g,← h,← j,← k,← l,← m,← n,← o,← p,← a1,← a2,← a3,← w,← x,← y,← a4]

/- HOL4: state_rel i s t ∧ find_code dest regs s.code = SOME prog ⇒ ∃j. state_ok j s.code ∧ find_code dest regs t.code = SOME (comp_top j prog) -/
theorem state_rel_find_code {ε δ γ β α : Type} (i : spt Nat) (s : state α β γ) (t : state α β γ) (dest : Nat ⊕ δ) (regs : fmap δ (word_loc ε)) (prog : stackLang.prog) :
    state_rel i s t ∧ find_code dest regs (state.code s) = some prog →
      ∃ j, state_ok j (state.code s) ∧ find_code dest regs (state.code t) = some (comp_top j prog) := by
  rintro ⟨⟨c,_,rfl,_,h⟩,e⟩
  have go (n : Nat) (a : (lookup n s.code).map Prod.fst = some prog) :
      ∃ j, state_ok j s.code ∧ (lookup n c).map Prod.fst = some (comp_top j prog) := by
    obtain ⟨⟨p,md⟩,hp,rfl⟩ := Option.map_eq_some_iff.mp a
    obtain ⟨j,ok,hj⟩ := h _ _ hp
    exact ⟨j,ok,by rw [hj]; rfl⟩
  cases dest with
  | inl n => exact go n e
  | inr r =>
    simp only [find_code] at e ⊢
    split at e
    · rename_i l hl
      exact go l e
    · contradiction

/- HOL4: t1 with stack_space := t1.stack_space = t1 -/
theorem with_stack_space {γ β α : Type} (t1 : state α β γ) :
    { t1 with stack_space := state.stack_space t1 } = t1 := by
  rfl

/- HOL4: ∀i b. comp_top LN b = b ∧ comp LN b = b -/
theorem comp_LN (i : spt Nat) (b : prog) : comp_top LN b = b ∧ comp LN b = b := by
  have aux : ∀ p : prog, comp_top LN p = p ∧ comp LN p = p := by
    intro p
    let auxN : ∀ n : Nat, ∀ q : prog, stackLang.prog_size q = n →
        comp_top LN q = q ∧ comp LN q = q := fun n =>
      Nat.strongRecOn n (fun n ih => by
        intro q hq
        cases q with
        | Seq p q =>
            simp only [comp_top, comp, stackLang.prog_size] at hq ⊢
            have hp := ih (stackLang.prog_size p) (by omega) p rfl
            have hq' := ih (stackLang.prog_size q) (by omega) q rfl
            simp [comp_seq, stack_rawcall.dest_case, sptree.lookup, HOL.LN, hp, hq']
            split <;> rfl
        | If c r ri p q =>
            simp only [comp_top, comp, stackLang.prog_size] at hq ⊢
            simp [ih (stackLang.prog_size p) (by omega) p rfl, ih (stackLang.prog_size q) (by omega) q rfl]
        | Loop p =>
            simp only [comp_top, comp, stackLang.prog_size] at hq ⊢
            simp [ih (stackLang.prog_size p) (by omega) p rfl]
        | Call ret dest hh =>
            cases ret with
            | none => simp [comp_top, comp]
            | some val =>
                cases val with
                | mk p vals =>
                    cases vals with
                    | mk lr vals =>
                        cases vals with
                        | mk l1 l2 =>
                            cases hh with
                            | none =>
                                have hp := ih (stackLang.prog_size p) (by simp [stackLang.prog_size] at hq; omega) p rfl
                                simp [comp_top, comp, hp]
                            | some val2 =>
                                cases val2 with
                                | mk hp' vals2 =>
                                    cases vals2 with
                                    | mk k1 k2 =>
                                        have h1 := ih (stackLang.prog_size p) (by simp [stackLang.prog_size] at hq; omega) p rfl
                                        have h2 := ih (stackLang.prog_size hp') (by simp [stackLang.prog_size] at hq; omega) hp' rfl
                                        simp [comp_top, comp, h1, h2]
        | _ => simp [comp_top, comp]
      )
    exact auxN (stackLang.prog_size p) p rfl
  exact aux b

/- HOL4: comp_seq p1 p2 i default ≠ default ⇒ ∃k dest. p1 = StackFree k ∧ p2 = Call NONE (INL dest) NONE -/
theorem comp_seq_neq_IMP (p1 : prog) (p2 : prog) (i : spt Nat) (default : prog) :
    ¬comp_seq p1 p2 i default = default → ∃ k dest, p1 = StackFree k ∧ p2 = Call none (Sum.inl dest) none := by
  cases p1 with
  | StackFree k =>
      cases p2 with
      | Call ret dest h =>
          cases ret with
          | none =>
              cases dest with
              | inl d =>
                  cases h with
                  | none => simp [comp_seq, stack_rawcall.dest_case]
                  | some hp => simp [comp_seq, stack_rawcall.dest_case]
              | inr r => simp [comp_seq, stack_rawcall.dest_case]
          | some ret => simp [comp_seq, stack_rawcall.dest_case]
      | _ => simp [comp_seq, stack_rawcall.dest_case]
  | _ => simp [comp_seq, stack_rawcall.dest_case]

/- HOL4: ∀i e. get_labels (comp i e) = get_labels e ∧ get_labels (comp_top i e) = get_labels e -/
theorem get_labels_comp (i : spt Nat) (e : prog) :
    get_labels (comp i e) = get_labels e ∧ get_labels (comp_top i e) = get_labels e := by
  cases e with
  | Seq p q =>
    have hp := (get_labels_comp i p).1
    have hq := (get_labels_comp i q).1
    simp only [comp_top,comp,get_labels,hp,hq,and_true]
    by_cases h : comp_seq p q i (.Seq (comp i p) (comp i q)) = .Seq (comp i p) (comp i q)
    · rw [h,get_labels,hp,hq]
    obtain ⟨k,d,rfl,rfl⟩ := comp_seq_neq_IMP _ _ _ _ h
    simp only [comp_seq,stack_rawcall.dest_case,comp]
    split <;> repeat' split
    all_goals funext x; simp [get_labels,UNION,EMPTY]
  | If c r ri p q =>
    simp [comp_top,comp,get_labels,(get_labels_comp i p).1,(get_labels_comp i q).1]
  | Loop p => simp [comp_top,comp,get_labels,(get_labels_comp i p).1]
  | Call ret d h =>
    rcases ret with _|⟨p,a,b,c⟩
    · simp [comp_top,comp]
    rcases h with _|⟨q,x,y⟩
    · simp [comp_top,comp,get_labels,(get_labels_comp i p).1]
    · simp [comp_top,comp,get_labels,(get_labels_comp i p).1,(get_labels_comp i q).1]
  | _ => simp [comp_top,comp]
termination_by sizeOf e
decreasing_by all_goals simp_wf <;> omega

/- HOL4: evaluate (Inst i,s) = (r,s1) ∧ r ≠ SOME Error ∧ state_rel i' s t ⇒
  ∃ck t1 k1.
    state_rel i' s1 t1 ∧ evaluate (comp i' (Inst i),t with clock := ck + t.clock) = (r,t1 with stack_space := k1) ∧
    (r ≠ SOME TimeOut ∧ r ≠ SOME (Halt (Word 2w)) ⇒ k1 = t1.stack_space) -/
theorem evaluate_comp_Inst {α β γ : Type} (i : asm.inst) (s : state α β γ) (r : Option (result α)) (s1 : state α β γ) (i' : spt Nat) (t : state α β γ) :
    evaluate (Inst i, s) = (r, s1) ∧ ¬r = some result.Error ∧ state_rel i' s t →
      ∃ ck t1 k1,
        state_rel i' s1 t1 ∧
          evaluate (comp i' (Inst i), { t with clock := ck + state.clock t }) = (r, { t1 with stack_space := k1 }) ∧
            (¬r = some result.TimeOut ∧ ¬r = some (result.Halt (Word (n2w 2))) → k1 = state.stack_space t1) := by
  rintro ⟨ev,ne,⟨c,d,rfl,ok,h⟩⟩
  rw [evaluate, Aux.M13PartO.inst_form] at ev
  cases hi : stackSem.inst i (Aux.M13PartO.instN s) with
  | none => rw [hi] at ev; cases ev; exact (ne rfl).elim
  | some u =>
    rw [hi] at ev
    cases ev
    refine ⟨0, {Aux.M13PartO.instB s u with code := c}, s.stack_space, ⟨c,d,rfl,ok,h⟩, ?_, fun _ => rfl⟩
    simp only [comp,Nat.zero_add]
    rw [evaluate, Aux.M13PartO.inst_form]
    change stackSem.inst i (Aux.M13PartO.instN {s with code := c}) = some u at hi
    rw [hi]
    rfl

/- HOL4: ∀p s t i r s1.
    evaluate (p,s) = (r,s1) ∧ r ≠ SOME Error ∧ state_rel i s t ⇒
    (∃ck t1 k1.
       state_rel i s1 t1 ∧ evaluate (comp_top i p,t with clock := t.clock + ck) = (r,t1 with stack_space := k1) ∧
       (r ≠ SOME TimeOut ∧ r ≠ SOME (Halt (Word 2w)) ⇒ k1 = t1.stack_space)) ∧
    ∃ck t1 k1.
      state_rel i s1 t1 ∧ evaluate (comp i p,t with clock := t.clock + ck) = (r,t1 with stack_space := k1) ∧
      (r ≠ SOME TimeOut ∧ r ≠ SOME (Halt (Word 2w)) ⇒ k1 = t1.stack_space) -/
theorem comp_correct {α β γ : Type} (p : prog) (s : state α γ β) (t : state α γ β) (i : spt Nat) (r : Option (result α)) (s1 : state α γ β) :
    evaluate (p, s) = (r, s1) ∧ ¬r = some result.Error ∧ state_rel i s t →
      (∃ ck t1 k1,
          state_rel i s1 t1 ∧
            evaluate (comp_top i p, { t with clock := state.clock t + ck }) = (r, { t1 with stack_space := k1 }) ∧
              (¬r = some result.TimeOut ∧ ¬r = some (result.Halt (Word (n2w 2))) → k1 = state.stack_space t1)) ∧
        ∃ ck t1 k1,
          state_rel i s1 t1 ∧
            evaluate (comp i p, { t with clock := state.clock t + ck }) = (r, { t1 with stack_space := k1 }) ∧
      (¬r = some result.TimeOut ∧ ¬r = some (result.Halt (Word (n2w 2))) → k1 = state.stack_space t1) := by
  rintro ⟨ev,ne,⟨b,dom,rfl,ok,entries⟩⟩
  let D : Aux.M20PartQ.Facts := {
    labels := fun j q => (get_labels_comp j q).2
    empty := fun q => (comp_LN LN q).1
    seq := comp_seq_neq_IMP }
  have sim := Aux.M20PartQ.whole D p s b i ⟨dom,entries⟩ ok
  have ok' := Aux.M20PartQ.okAfter (i := i) ok ev
  constructor
  · obtain ⟨d,c,k,⟨dc,hc⟩,ec,ek⟩ := sim.1 ev ne
    exact ⟨d,{s1 with code := c},k,⟨c,dc,rfl,ok',hc⟩,ec,ek⟩
  · obtain ⟨d,c,k,⟨dc,hc⟩,ec,ek⟩ := sim.2 ev ne
    exact ⟨d,{s1 with code := c},k,⟨c,dc,rfl,ok',hc⟩,ec,ek⟩

/- HOL4: compile code = MAP (λ(n,y). (n,(comp_top (collect_info code LN) ## I) y)) code -/
theorem compile_eta {α : Type} (code : List (Nat × prog × α)) :
    compile code = MAP (fun (n, y) => (n, PAIR_MAP (comp_top (collect_info code LN)) I y)) code := by
  rfl

/- HOL4: domain (fromAList (compile code)) = domain (fromAList code) -/
theorem domain_fromAList_compile {α : Type} (code : List (Nat × prog × α)) :
    domain (fromAList (compile code)) = domain (fromAList code) := by
  funext n
  simp only [Aux.domain_iff, Aux.lookup_fromAList, compile]
  apply propext
  have aux : ∀ (xs : List (Nat × prog × α))
      (f : Nat × prog × α → Nat × prog × α),
      (∀ x, (f x).fst = x.fst) →
      ((∃ v, ALOOKUP (xs.map f) n = some v) ↔ ∃ v, ALOOKUP xs n = some v) := by
    intro xs
    induction xs with
    | nil => intro f hf; simp
    | cons x xs ih =>
        intro f hf
        simp only [List.map_cons, ALOOKUP]
        by_cases h : x.fst = n
        · have h' : (f x).fst = n := by simpa [hf x] using h
          simp [h, h']
        · have h' : (f x).fst ≠ n := by simpa [hf x] using h
          simpa only [h, h', ↓reduceIte] using ih f hf
  exact aux code (fun x => (x.fst, comp_top (collect_info code LN) x.2.fst, x.2.snd)) (fun _ => rfl)

/- HOL4: ∀xs n rest.
    ALL_DISTINCT (MAP FST xs) ⇒
    lookup n (collect_info xs rest) =
    case ALOOKUP xs n of NONE => lookup n rest | SOME body => lookup n (collect_info [(n,body)] rest) -/
theorem lookup_collect_info {α : Type} (xs : List (Nat × prog × α)) (n : Nat) (rest : spt Nat) :
    ALL_DISTINCT (MAP Prod.fst xs) →
      lookup n (collect_info xs rest) =
        match ALOOKUP xs n with
        | none => lookup n rest
        | some body => lookup n (collect_info [(n, body)] rest) := by
  induction xs generalizing rest with
  | nil => simp [collect_info,ALOOKUP]
  | cons x xs ih =>
    obtain ⟨m,p,md⟩ := x
    simp only [MAP,List.map_cons,ALL_DISTINCT]
    rintro ⟨fresh,dist⟩
    simp only [collect_info,ih _ dist,ALOOKUP]
    by_cases h : m = n
    · subst m
      have miss : ALOOKUP xs n = none := by
        clear ih dist
        induction xs with
        | nil => rfl
        | cons y ys hy =>
          simp only [List.map_cons,List.mem_cons,not_or] at fresh
          simpa only [ALOOKUP,if_neg (Ne.symm fresh.1)] using hy fresh.2
      simp [miss,collect_info]
    · simp only [if_neg h]
      cases ALOOKUP xs n with
      | none =>
        cases stack_rawcall.seq_stack_alloc p <;> simp [Aux.lookup_insert,Ne.symm h]
      | some b =>
        obtain ⟨q,md'⟩ := b
        simp only [collect_info]
        cases stack_rawcall.seq_stack_alloc p <;> cases stack_rawcall.seq_stack_alloc q <;>
          simp [Aux.lookup_insert,Ne.symm h]

/- HOL4: ALL_DISTINCT (MAP FST code) ⇒ state_ok (collect_info code LN) (fromAList code) -/
theorem state_ok_collect_info {α : Type} (code : List (Nat × prog × α)) :
    ALL_DISTINCT (MAP Prod.fst code) → state_ok (collect_info code LN) (fromAList code) := by
  intro dist n v hv
  rw [lookup_collect_info _ _ _ dist] at hv
  rw [Aux.lookup_fromAList]
  cases he : ALOOKUP code n with
  | none => simp [he,LN,lookup] at hv
  | some b =>
    obtain ⟨p,md⟩ := b
    simp only [he,collect_info] at hv
    split at hv
    · simp [LN,lookup] at hv
    · rename_i k hk
      rw [Aux.lookup_insert_same] at hv
      cases hv
      unfold stack_rawcall.seq_stack_alloc at hk
      split at hk
      · cases hk
        exact ⟨_,md,rfl⟩
      · contradiction

/- HOL4: ALL_DISTINCT (MAP FST code) ∧ s.use_stack ∧ s.code = fromAList code ∧ semantics start s ≠ Fail ⇒
  semantics start (s with code := fromAList (compile code)) = semantics start s -/
theorem compile_semantics {α β γ : Type} (code : List (Nat × prog × metadata)) (s : state α β γ) (start : Nat) :
    ALL_DISTINCT (MAP Prod.fst code) ∧
        state.use_stack s = true ∧ state.code s = fromAList code ∧ ¬semantics start s = Fail →
      semantics start { s with code := fromAList (compile code) } = semantics start s := by
  rintro ⟨dist, _, hs, nf⟩
  let i := collect_info code LN
  let p := prog.Call none (.inl start) none
  have ok : state_ok i (fromAList code) := state_ok_collect_info code dist
  obtain ⟨dom, mapCode⟩ := Aux.M20PartU.codesCompile code ok (domain_fromAList_compile code)
  have good := Aux.M20PartU.noBad s start nf
  apply Aux.M20PartU.preserve
  intro k
  have rel : state_rel i {s with clock := k}
      {s with code := fromAList (compile code), clock := k} := by
    refine ⟨fromAList (compile code), ?_, rfl, ?_, ?_⟩
    · change domain _ = domain s.code
      rw [hs]
      exact dom
    · change state_ok i s.code
      rw [hs]
      exact ok
    · dsimp only
      rw [hs]
      exact mapCode
  have ne : (evaluate (p,{s with clock := k})).1 ≠ some result.Error := by
    intro e
    apply good
    refine ⟨k, ?_⟩
    change Aux.M20PartU.bad (evaluate (p,{s with clock := k})).1
    simp [e, Aux.M20PartU.bad]
  obtain ⟨d, t, m, ht, ev, _⟩ :=
    (comp_correct p _ _ i _ _ ⟨(Prod.eta _).symm, ne, rel⟩).1
  obtain ⟨c, _, rfl, _⟩ := ht
  rw [show comp_top i p = p by simp [p, comp_top, comp]] at ev
  refine ⟨d, ?_⟩
  unfold Aux.M20PartU.run
  dsimp only [p] at ev ⊢
  rw [ev]

/- HOL4: ∀i p. extract_labels (comp i p) = extract_labels p ∧ extract_labels (comp_top i p) = extract_labels p -/
theorem extract_labels_comp (i : spt Nat) (p : prog) :
    extract_labels (comp i p) = extract_labels p ∧ extract_labels (comp_top i p) = extract_labels p := by
  apply Aux.M20PartS.preserves (extract_labels) i p <;>
    intros <;> simp_all +zetaDelta [extract_labels]

/- HOL4: ∀i p.
    ((stack_asm_name c (comp i p) ⇔ stack_asm_name c p) ∧ (stack_asm_name c (comp_top i p) ⇔ stack_asm_name c p)) ∧
    (stack_asm_remove c (comp i p) ⇔ stack_asm_remove c p) ∧ (stack_asm_remove c (comp_top i p) ⇔ stack_asm_remove c p) -/
theorem stack_asm_name_comp (c : asm_config) (i : spt Nat) (p : prog) :
    (stack_asm_name c (comp i p) = stack_asm_name c p ∧ stack_asm_name c (comp_top i p) = stack_asm_name c p) ∧
      stack_asm_remove c (comp i p) = stack_asm_remove c p ∧ stack_asm_remove c (comp_top i p) = stack_asm_remove c p := by
  constructor
  · apply Aux.M20PartS.preserves (stack_asm_name c) i p <;>
      intros <;> simp_all +zetaDelta [stack_asm_name]
  · apply Aux.M20PartS.preserves (stack_asm_remove c) i p <;>
      intros <;> simp_all +zetaDelta [stack_asm_remove]

/- HOL4: (EVERY (λ(n,p,md). stack_asm_name c p) (compile prog) ⇔ EVERY (λ(n,p,md). stack_asm_name c p) prog) ∧
  (EVERY (λ(n,p,md). stack_asm_remove c p) (compile prog) ⇔ EVERY (λ(n,p,md). stack_asm_remove c p) prog) -/
theorem stack_alloc_stack_asm_convs {α : Type} (c : asm_config) (prog : List (Nat × stackLang.prog × α)) :
    EVERY (fun (_, (p, _)) => stack_asm_name c p) (compile prog) = EVERY (fun (_, (p, _)) => stack_asm_name c p) prog ∧
      EVERY (fun (_, (p, _)) => stack_asm_remove c p) (compile prog) =
        EVERY (fun (_, (p, _)) => stack_asm_remove c p) prog := by
  simp only [compile]
  generalize collect_info prog LN = i
  induction prog with
  | nil => exact ⟨rfl, rfl⟩
  | cons entry xs ih =>
    rcases entry with ⟨n, p, md⟩
    simp only [List.map_cons, EVERY, (stack_asm_name_comp c i p).1.2, (stack_asm_name_comp c i p).2.2, ih.1, ih.2, and_self]

/- HOL4: ∀i p. (reg_bound (comp i p) s ⇔ reg_bound p s) ∧ (reg_bound (comp_top i p) s ⇔ reg_bound p s) -/
theorem reg_bound_comp (s : Nat) (i : spt Nat) (p : prog) :
    reg_bound (comp i p) s = reg_bound p s ∧ reg_bound (comp_top i p) s = reg_bound p s := by
  apply Aux.M20PartS.preserves (fun q => reg_bound q s) i p <;>
    intros <;> simp_all +zetaDelta [reg_bound]

/- HOL4: EVERY (λp. reg_bound p sp) (MAP (FST ∘ SND) (compile prog1)) ⇔ EVERY (λp. reg_bound p sp) (MAP (FST ∘ SND) prog1) -/
theorem stack_rawcall_reg_bound {α : Type} (sp : Nat) (prog1 : List (Nat × prog × α)) :
    EVERY (fun p => reg_bound p sp) (MAP (Prod.fst ∘ Prod.snd) (compile prog1)) =
      EVERY (fun p => reg_bound p sp) (MAP (Prod.fst ∘ Prod.snd) prog1) := by
  simp only [compile]
  generalize collect_info prog1 LN = i
  induction prog1 with
  | nil => rfl
  | cons entry xs ih =>
    rcases entry with ⟨n, p, md⟩
    simp only [MAP, Function.comp_apply, List.map_cons, EVERY, (reg_bound_comp sp i p).2, ih]

/- HOL4: ∀i p.
    (call_args (comp i p) r1 r2 r3 r4 r5 ⇔ call_args p r1 r2 r3 r4 r5) ∧
    (call_args (comp_top i p) r1 r2 r3 r4 r5 ⇔ call_args p r1 r2 r3 r4 r5) -/
theorem call_args_comp (r1 : Nat) (r2 : Nat) (r3 : Nat) (r4 : Nat) (r5 : Nat) (i : spt Nat) (p : prog) :
    call_args (comp i p) r1 r2 r3 r4 r5 = call_args p r1 r2 r3 r4 r5 ∧
      call_args (comp_top i p) r1 r2 r3 r4 r5 = call_args p r1 r2 r3 r4 r5 := by
  apply Aux.M20PartS.preserves (fun q => call_args q r1 r2 r3 r4 r5) i p <;>
    intros <;> simp_all +zetaDelta [call_args]

/- HOL4: EVERY (λp. call_args p 1 2 3 4 0) (MAP (FST ∘ SND) (compile prog1)) ⇔
  EVERY (λp. call_args p 1 2 3 4 0) (MAP (FST ∘ SND) prog1) -/
theorem stack_alloc_call_args {α : Type} (prog1 : List (Nat × prog × α)) :
    EVERY (fun p => call_args p 1 2 3 4 0) (MAP (Prod.fst ∘ Prod.snd) (compile prog1)) =
      EVERY (fun p => call_args p 1 2 3 4 0) (MAP (Prod.fst ∘ Prod.snd) prog1) := by
  simp only [compile]
  generalize collect_info prog1 LN = i
  induction prog1 with
  | nil => rfl
  | cons entry xs ih =>
    rcases entry with ⟨n, p, md⟩
    simp only [MAP, Function.comp_apply, List.map_cons, EVERY, (call_args_comp 1 2 3 4 0 i p).2, ih]

/- HOL4: MAP FST (compile code) = MAP FST code -/
theorem MAP_FST_compile {α : Type} (code : List (Nat × prog × α)) :
    MAP Prod.fst (compile code) = MAP Prod.fst code := by
  simp [compile, MAP]

/- HOL4: ∀i p. (alloc_arg (comp i p) ⇔ alloc_arg p) ∧ (alloc_arg (comp_top i p) ⇔ alloc_arg p) -/
theorem call_arg_comp (i : spt Nat) (p : prog) :
    alloc_arg (comp i p) = alloc_arg p ∧ alloc_arg (comp_top i p) = alloc_arg p := by
  apply Aux.M20PartS.preserves (alloc_arg) i p <;>
    intros <;> simp_all +zetaDelta [alloc_arg]

/- HOL4: ∀i p k.
    stack_get_handler_labels k (comp i p) = stack_get_handler_labels k p ∧
    stack_get_handler_labels k (comp_top i p) = stack_get_handler_labels k p -/
theorem stack_get_handler_labels_comp (i : spt Nat) (p : prog) (k : Nat) :
    stack_get_handler_labels k (comp i p) = stack_get_handler_labels k p ∧
      stack_get_handler_labels k (comp_top i p) = stack_get_handler_labels k p := by
  have empty : UNION (EMPTY : HOL.set (Nat × Nat)) EMPTY = EMPTY := by
    funext x
    simp [UNION, EMPTY]
  apply Aux.M20PartS.preserves (stack_get_handler_labels k) i p <;>
    intros <;> simp_all +zetaDelta [stack_get_handler_labels]

end stack_rawcallProof
