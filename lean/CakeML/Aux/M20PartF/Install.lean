import CakeML.Aux.M20PartF.Store
noncomputable section
open Classical HOL stack_alloc stackSem stackProps stackLang
open wordSem (Word Loc word_loc)
open backend_common (metadata)
open sptree (lookup fromAList toAList)
namespace Aux.M20PartF
set_option maxHeartbeats 1500000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false
variable {α C F : Type} {e : Params α C} {s t : state α C F}
    {R : fmap Nat (word_loc α)} {p q : prog} {r : Option (result α)}

theorem union_compile (e : Params α C) (code : spt (prog × metadata))
    (xs : List (Nat × prog × metadata)) :
    sptree.union (fromAList (compile e.aw e.conf (toAList code))) (fromAList (MAP prog_comp xs)) =
    fromAList (compile e.aw e.conf (toAList (sptree.union code (fromAList xs)))) := by
  apply Aux.M3PartA.tree_eq_of_lookup
    (Aux.M12PartA.wf_union _ _ (Aux.M12PartE.wf_fromAList _) (Aux.M12PartE.wf_fromAList _))
    (Aux.M12PartE.wf_fromAList _)
  intro k
  simp only [Aux.lookup_union,compile,stubs,List.singleton_append,Aux.lookup_fromAList,ALOOKUP,
    alook_comp,Aux.M12PartE.ALOOKUP_toAList]
  by_cases h : gc_stub_location = k <;> simp only [if_pos,if_neg,h,↓reduceIte] <;> cases lookup k code <;> rfl

theorem new_code (h : okCode s.code) {xs : List (Nat × prog × metadata)}
    (ho : ∀ k p md, MEM (k,p,md) xs → k ≠ gc_stub_location ∧ alloc_arg p) :
    okCode (sptree.union s.code (fromAList xs)) := by
  intro k p hk
  rw [Aux.lookup_union,Aux.lookup_fromAList] at hk
  cases he : lookup k s.code with
  | none =>
    rw [he] at hk
    exact ho _ _ _ (Aux.ALOOKUP_some_mem _ _ _ hk)
  | some v =>
    rw [he] at hk
    cases hk
    exact h _ _ he

theorem code_bytes (e : Params α C) (hr : SUBMAP s.regs R) (a b c : Nat)
    {xs : List (word (Fin 8))} {cb : wordSem.buffer α (Fin 8)}
    (h : wordSem.code_buffer_install (get_var a s) (get_var b s) (get_var c s)
      (wordSem.mem_load_byte_aux s.memory s.mdomain (s.be = true)) s.code_buffer = some (xs,cb)) :
    let t := transState e s R
    wordSem.code_buffer_install (get_var a t) (get_var b t) (get_var c t)
      (wordSem.mem_load_byte_aux t.memory t.mdomain (t.be = true)) t.code_buffer = some (xs,cb) := by
  unfold wordSem.code_buffer_install at h ⊢
  split at h <;> try contradiction
  rename_i ha hb hc
  dsimp only
  rw [extend_read e hr ha,extend_read e hr hb,extend_read e hr hc]
  exact h

theorem pack_eta (xs : List (Nat × prog × metadata)) :
    xs.map (fun (k,p,md) => (k,(p,md))) = xs := by
  exact List.map_id _

theorem sim_install (a b c d f g : Nat) : Sim e (.Install a b c d f g) (.Install a b c d f g) s := by
  intro r t R h hr he hn
  obtain ⟨hcode,ho,hg,hua,hus,hcomp,haw,hb,hl⟩ := h
  rw [evaluate] at he
  split at he <;> try cases he; contradiction
  rename_i bytes cb hcb
  split at he <;> try cases he; contradiction
  rename_i w1 w2 h1 h2
  obtain ⟨cfg,xs,bm,hor⟩ : ∃ cfg xs bm, s.compile_oracle 0 = (cfg,xs,bm) := ⟨_,_,_,rfl⟩
  rw [hor] at he
  simp only [if_pos hus] at he
  split at he <;> try cases he; contradiction
  rename_i bs db hdb
  cases xs with
  | nil => simp at he; exact (hn he.1.symm).elim
  | cons hd tl =>
    rcases hd with ⟨k,p,md⟩
    let xs := (k,p,md)::tl
    change s.compile_oracle 0 = (cfg,xs,bm) at hor
    cases hcc : s.compile cfg xs with
    | none =>
      unfold xs at hcc
      simp [hcc] at he
      exact (hn he.1.symm).elim
    | some w =>
      rcases w with ⟨ys,cfg'⟩
      have hcc' : e.cc cfg (MAP prog_comp xs) = some (ys,cfg') := by
        rw [hcomp] at hcc
        exact hcc
      unfold xs at hcc
      simp only [hcc] at he
      split at he <;> try cases he; contradiction
      rename_i hcheck
      obtain ⟨hy,hbm,hcfg⟩ := hcheck
      rw [pack_eta] at he
      cases he
      have hc : okCode (sptree.union s.code (fromAList xs)) := by
        apply new_code hcode
        simpa only [hor] using ho 0
      have newBound : (s.bitmaps ++ bm).length + db.buffer.length + db.space_left < dimword α - 1 := by
        unfold wordSem.buffer_flush at hdb
        split at hdb <;> try contradiction
        cases hdb
        simp only [List.length_append,List.length_nil]
        rw [← hbm]
        omega
      refine post_zero ?_ (by exact upd (res_regs hr) a (Loc k 0)) ?_
      · exact ⟨hc,fun n => ho (n+1),hg,hua,hus,hcomp,haw,newBound,hl⟩
      have hcb' := code_bytes e hr a b c hcb
      dsimp only at hcb'
      rw [evaluate,hcb',extend_read e hr h1,extend_read e hr h2]
      have ht : (transState e s R).compile_oracle 0 = (cfg,MAP prog_comp xs,bm) := by
        simp [transState,PAIR_MAP,hor,I]
      simp only [ht,if_pos (show (transState e s R).use_stack = true from rfl)]
      have hb' : wordSem.buffer_flush (transState e s R).data_buffer w1 w2 = some (bs,db) := hdb
      rw [hb']
      change (transState e s R).compile cfg (MAP prog_comp xs) = _ at hcc'
      rw [hcc']
      have hc' : (misc.shift_seq 1 (transState e s R).compile_oracle 0).1 = cfg' := hcfg
      have hx : MAP prog_comp xs = (k,(comp k (next_lab p 2) p).1,md)::MAP prog_comp tl := rfl
      simp only [hx,if_pos (And.intro hy (And.intro hbm hc')),pack_eta]
      have hu := union_compile e s.code xs
      rw [hx] at hu
      simp only [transState,hu]
      rfl

theorem sim_comp (ha : AllocSim e F) (p : prog) (s : state α C F)
    (n m : Nat) (hp : alloc_arg p) : Sim e p (comp n m p).1 s := by
  have ih : Below e s := fun q i j u hu hq => sim_comp ha q u i j hq
  intro r t R
  cases p
  case Seq p q =>
    simp only [comp]
    rw [alloc_arg] at hp
    exact sim_seq (sim_comp ha p s n m hp.1)
      (fun u hu => sim_comp ha q u n (comp n m p).2 hp.2)
  case If c j v p q =>
    simp only [comp]
    rw [alloc_arg] at hp
    exact sim_if c j v (sim_comp ha p s n m hp.1)
      (sim_comp ha q s n (comp n m p).2 hp.2)
  case Loop p =>
    simp only [comp]
    rw [alloc_arg] at hp
    refine sim_loop (sim_comp ha p s n m hp) ?_
    intro u hu
    have hi : Sim e (.Loop p) (comp n m (.Loop p)).1 u := ih (.Loop p) n m u hu (by simp [alloc_arg,hp])
    simp only [comp] at hi
    intro _ _ _
    exact hi
  case Call ret dest exc =>
    rcases ret with _ | ⟨p,j,l,v⟩
    · rw [comp]
      exact sim_tail dest exc ih
    rw [alloc_arg.eq_def] at hp
    dsimp only at hp
    rcases exc with _ | ⟨q,b,c⟩
    · simp only [comp]
      exact sim_call j l v dest (exc := none) (exc' := none) (fun u hu => ih p n m u hu hp.1) trivial ih
    · simp only [comp]
      exact sim_call j l v dest (exc := some (q,b,c)) (exc' := some ((comp n (comp n m p).2 q).1,b,c))
        (fun u hu => ih p n m u hu hp.1) ⟨rfl,rfl,fun u hu => ih q n (comp n m p).2 u hu hp.2⟩ ih
  case StoreConsts => exact sim_store _ _ _ _ _
  case Alloc j =>
    rw [alloc_arg] at hp
    subst j
    rw [comp]
    exact sim_alloc ha n m
  all_goals simp only [comp,reduceCtorEq,not_false_eq_true,implies_true]
  case Skip => exact sim_skip
  case Inst => exact sim_inst _
  case Get => exact sim_get _ _
  case Set => exact sim_set _ _
  case OpCurrHeap => exact sim_op _ _ _
  case JumpLower => exact sim_lower _ _ _ ih
  case Raise => exact sim_raise _
  case Return => exact sim_return _
  case Break => exact sim_break _
  case Continue => exact sim_continue _
  case FFI => exact sim_ffi _ _ _ _ _ _
  case Tick => exact sim_tick
  case LocValue => exact sim_location _ _ _
  case Install => exact sim_install _ _ _ _ _ _
  case ShMemOp op j ad => cases ad; exact sim_sh _ _ _ _
  case DataBufferWrite => exact sim_buffer _ _
  case RawCall => exact sim_raw _ ih
  case StackAlloc => exact sim_stackalloc _
  case StackFree => exact sim_stackfree _
  case StackStore => exact sim_stackstore _ _
  case StackStoreAny => exact sim_stackstoreany _ _
  case StackLoad => exact sim_stackload _ _
  case StackLoadAny => exact sim_stackloadany _ _
  case StackGetSize => exact sim_stackgetsize _
  case StackSetSize => exact sim_stacksetsize _
  case BitmapLoad => exact sim_bitmapload _ _
  case Halt => exact sim_halt _
termination_by (s.clock,sizeOf p)
decreasing_by
  all_goals simp_wf
  all_goals try exact Prod.Lex.left _ _ (by omega)
  all_goals subst p
  all_goals try apply Prod.Lex.right; simp <;> omega
  rcases Nat.lt_or_eq_of_le hu with ht | ht
  · exact Prod.Lex.left _ _ ht
  · rw [ht]; apply Prod.Lex.right; simp <;> omega

end Aux.M20PartF
