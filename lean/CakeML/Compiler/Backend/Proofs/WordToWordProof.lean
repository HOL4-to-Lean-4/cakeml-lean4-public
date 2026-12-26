import CakeML.Compiler.Backend.WordToWord
import CakeML.Compiler.Backend.Semantics.WordSem
import CakeML.Compiler.Backend.Semantics.WordConvs
import CakeML.Compiler.Backend.Proofs.WordSimpProof
import CakeML.Compiler.Backend.Proofs.WordAllocProof
import CakeML.Aux.M13PartJ.WordConvsBridge
import CakeML.Aux.M13PartJ.CompileConv
import CakeML.Aux.M13PartJ.WordRemoveSim

open Classical
noncomputable section

namespace word_to_wordProof
open HOL wordLang word_to_word asm wordSem wordConvs
open wordProps

/- HOL4: code_rel bits stc ttc ⇔
  (!n v. lookup n stc = SOME v ⇒
    ∃col t k a c. isa_bits c = bits ∧
      lookup n ttc = SOME (SND (compile_single bits t k a c ((n,v),col)))) -/
def code_rel {α : Type} (bits : Nat)
    (stc ttc : HOL.num_map (Nat × wordLang.prog × α)) : Prop :=
  ∀ n v, sptree.lookup n stc = some v →
    ∃ col t k a c,
      asm.isa_bits c = bits ∧
      sptree.lookup n ttc = some (word_to_word.compile_single bits t k a c ((n, v), col)).2

/- HOL4: code_rel_ext bits code l ⇔
  (∀n p_1 p_2. SOME (p_1,p_2) = lookup n code ⇒
    ∃t' k' a' c' col. isa_bits c' = bits ∧
      SOME (SND (full_compile_single bits t' k' a' c' ((n,p_1,p_2),col))) = lookup n l) -/
def code_rel_ext {α : Type} (bits : Nat)
    (code l : HOL.num_map (Nat × wordLang.prog × α)) : Prop :=
  ∀ n p₁ p₂, some (p₁, p₂) = sptree.lookup n code →
    ∃ t' k' a' c' col,
      asm.isa_bits c' = bits ∧
      some (word_to_word.full_compile_single bits t' k' a' c'
        ((n, p₁, p₂), col)).2 = sptree.lookup n l

/- HOL4: FST (compile_single bits a b c d e) = FST (FST e) -/
theorem FST_compile_single {α : Type} (bits : Nat) (a : Prop) (b d : Nat) (c : asm.asm_config)
    (e : (Nat × Nat × wordLang.prog × α) × Option (HOL.num_map Nat)) :
    (compile_single bits a b d c e).1 = e.1.1 := by
  simp [compile_single]
/- HOL4: ∀bits prog n st. bits = dimindex (:α) ∧ isa_bits c = bits ∧ domain st.locals = set(even_list n) ∧ gc_fun_const_ok st.gc_fun ⇒ ∃perm'. let (res,rst) = evaluate(prog,st with permute:=perm') in let (_,_,cprog,_) = compile_single bits t k a c ((name,n,prog,md),col) in if res = SOME Error then T else let (res',rcst) = evaluate(cprog,st) in res = res' ∧ word_state_eq_rel rst rcst ∧ case res of NONE => T | SOME (Break _) => T | SOME (Continue _) => T | SOME _ => rst.locals = rcst.locals -/
theorem compile_single_lem {α B C F : Type} (bits n : Nat) (prog : wordLang.prog) (st : wordSem.state α C F)
    (c : asm.asm_config) (t : Prop) (k a name : Nat) (md : B) (col : Option (HOL.num_map Nat)) :
    bits = dimindex α ∧ asm.isa_bits c = bits ∧ sptree.domain st.locals = HOL.LIST_TO_SET (word_alloc.even_list n) ∧ word_simpProof.gc_fun_const_ok st.gc_fun →
    ∃ perm', let (res,rst) := wordSem.evaluate (prog, {st with permute := perm'})
      let (_,_,cprog,_) := word_to_word.compile_single bits t k a c ((name,n,prog,md),col)
      if res = some .Error then True else
        let (res',rcst) := wordSem.evaluate (cprog,st)
        res = res' ∧ word_allocProof.word_state_eq_rel rst rcst ∧
          (match res with | none => True | some (.Break _) => True | some (.Continue _) => True | some _ => rst.locals = rcst.locals) := by
  rintro ⟨hb, hc, hd, hg⟩
  obtain ⟨perm', H⟩ := Aux.M13PartJ.cs_lem bits n prog st c t k a name md col hb hc hd hg
  refine ⟨perm', ?_⟩
  dsimp only
  rcases H with H | ⟨l, p, H, h2⟩
  · rw [if_pos H]; trivial
  · split
    · trivial
    · rw [H]
      exact ⟨rfl, Aux.M13PartJ.wser_mk _ _ _, Aux.M13PartJ.rl_match.mpr h2⟩
/- HOL4: s with permute:= s.permute = s -/
theorem rm_perm {α C F : Type} (s : wordSem.state α C F) : {s with permute := s.permute} = s := by
  cases s <;> rfl
/- HOL4: code_rel bits st l ∧ find_code o1 (add_ret_loc o' x) st.code st.stack_size = SOME (args,prog,locsize) ⇒ ∃... -/
theorem find_code_thm {α ε β γ δ C F η : Type} [Nonempty η] (bits : Nat) (st : wordSem.state α C F)
    (l : HOL.num_map (Nat × wordLang.prog × backend_common.metadata))
    (o1 : Option Nat) (o' : Option (β × γ × δ × Nat × Nat))
    (x : List (wordSem.word_loc ε)) (args : List (wordSem.word_loc ε)) (prog : wordLang.prog) (locsize : Option Nat) :
    code_rel bits st.code l → wordSem.find_code o1 (add_ret_loc o' x) st.code st.stack_size = some (args,prog,locsize) →
    ∃ (t : Prop) (k a n : Nat) (c : asm.asm_config) (col : Option (HOL.num_map Nat))
      (md : η) (prog' : wordLang.prog), asm.isa_bits c = bits ∧
      (word_to_word.compile_single bits t k a c ((n,args.length,prog,md),col)).2 = (args.length,prog',md) ∧
      wordSem.find_code o1 (add_ret_loc o' x) l st.stack_size = some (args,prog',locsize) := by
  intro h hf
  obtain ⟨t, k, a, n, c, col, hb, h2⟩ := Aux.M13PartJ.fc_crel h hf
  exact ⟨t, k, a, n, c, col, Classical.choice inferInstance, _, hb, rfl, h2⟩
/- HOL4: pop_env rst = SOME x ⇒ x.termdep = rst.termdep -/
theorem pop_env_termdep {α C F : Type} (rst : wordSem.state α C F) (x : wordSem.state α C F) : wordSem.pop_env rst = some x → x.termdep = rst.termdep := by
  intro h
  cases hs : rst.stack with
  | nil => simp [wordSem.pop_env, hs] at h
  | cons hd tl =>
    cases hd with
    | StackFrame m e0 e handler =>
      cases handler with
      | none =>
        simp [wordSem.pop_env, hs] at h
        cases h
        rfl
      | some hinfo =>
        simp [wordSem.pop_env, hs] at h
        cases h
        rfl
/- HOL4: compile_single bits t k a c ((p,x),y) = (p,SND (compile_single bits t k a c ((p,x),y))) -/
theorem compile_single_eta {α B : Type} (bits k a p : Nat) (t : Prop) (c : asm.asm_config) (x : Nat × wordLang.prog × B) (y : Option (HOL.num_map Nat)) :
    word_to_word.compile_single bits t k a c ((p,x),y) = (p, (word_to_word.compile_single bits t k a c ((p,x),y)).2) := by
  simp [word_to_word.compile_single]
/- HOL4: ∀s l ls. isa_bits c = bits ∧ code_rel bits s l ∧ domain s = domain l ⇒ code_rel bits (union s (fromAList ls)) (union l (fromAList (MAP (λp. compile_single bits t k a c (p,NONE)) ls))) -/
theorem code_rel_union_fromAList {α B : Type} (bits : Nat) (s l : HOL.num_map (Nat × wordLang.prog × B)) (ls : List (Nat × Nat × wordLang.prog × B)) (c : asm.asm_config) (t : Prop) (k a : Nat) :
    asm.isa_bits c = bits ∧ code_rel bits s l ∧ sptree.domain s = sptree.domain l →
      code_rel bits (sptree.union s (sptree.fromAList ls)) (sptree.union l (sptree.fromAList (ls.map (fun p => word_to_word.compile_single bits t k a c (p,none))))) := by
  rintro ⟨hbits, hrel, hdom⟩
  have hmap : ∀ (xs : List (Nat × Nat × wordLang.prog × B)) (n arg : Nat)
      (p : wordLang.prog) (md : B), HOL.ALOOKUP xs n = some (arg,p,md) →
      HOL.ALOOKUP (xs.map (fun z => word_to_word.compile_single bits t k a c (z,none))) n =
        some (word_to_word.compile_single bits t k a c ((n,arg,p,md),none)).2 := by
    intro xs
    induction xs with
    | nil => simp [HOL.ALOOKUP]
    | cons x xs ih =>
      intro n arg p md h
      obtain ⟨xn, xa, xp, xmd⟩ := x
      have hfst : (word_to_word.compile_single bits t k a c ((xn,xa,xp,xmd),none)).1 = xn := by
        simp [word_to_word.compile_single]
      by_cases hk : xn = n
      · subst n
        simp only [HOL.ALOOKUP, if_pos rfl] at h
        have hval : (xa,xp,xmd) = (arg,p,md) := Option.some.inj h
        simp [HOL.ALOOKUP, hfst, hval, word_to_word.compile_single]
      · simp only [HOL.ALOOKUP, if_neg hk] at h
        have hh := ih n arg p md h
        simp [HOL.ALOOKUP, hfst, hk, hh]
  intro n v hn
  rw [Aux.lookup_union] at hn ⊢
  by_cases hs : sptree.lookup n s = none
  · have hls : sptree.lookup n (sptree.fromAList ls) = some v := by simpa [hs] using hn
    rw [Aux.lookup_fromAList] at hls
    obtain ⟨ar, p, md⟩ := v
    have hcol := hmap ls n ar p md hls
    have hl : sptree.lookup n l = none := by
      cases hq : sptree.lookup n l with
      | none => rfl
      | some q =>
        exfalso
        have hdq : sptree.domain l n := (Aux.domain_iff _ _).mpr ⟨q, hq⟩
        have hds : sptree.domain s n := by rw [hdom]; exact hdq
        obtain ⟨q', hq'⟩ := (Aux.domain_iff _ _).mp hds
        simp [hs] at hq'
    refine ⟨none, t, k, a, c, hbits, ?_⟩
    simp [hs, hl, Aux.lookup_fromAList, hcol]
  · cases hq : sptree.lookup n s with
    | none => exact (hs hq).elim
    | some q =>
      simp [hq] at hn
      cases hn
      obtain ⟨col, t', k', a', c', hb, hlook⟩ := hrel n v hq
      refine ⟨col, t', k', a', c', hb, ?_⟩
      simp [hq, hlook]
/- HOL4: ∀prog st l coracle cc.
  bits = dimindex (:α) ∧ isa_bits co = bits ∧ code_rel bits st.code l ∧
  (domain st.code = domain l) ∧
  (st.compile = λconf progs. cc conf (MAP (λp. compile_single bits tt kk aa co (p,NONE)) progs)) ∧
  (coracle = (I ## MAP (λp. compile_single bits tt kk aa co (p,NONE))) o st.compile_oracle) ∧
  gc_fun_const_ok st.gc_fun ⇒ ... -/
theorem compile_single_correct {α C F : Type}
    (prog : wordLang.prog) (st : wordSem.state α C F)
    (l : HOL.num_map (Nat × wordLang.prog × backend_common.metadata))
    (coracle : Nat → C × List (Nat × Nat × wordLang.prog × backend_common.metadata))
    (cc : C → List (Nat × Nat × wordLang.prog × backend_common.metadata) →
      Option (List word8 × List (HOL.word α) × C))
    (bits : Nat) (co : asm.asm_config) (tt : Prop) (kk aa : Nat) :
    bits = dimindex α ∧ asm.isa_bits co = bits ∧ code_rel bits st.code l ∧
    sptree.domain st.code = sptree.domain l ∧
    st.compile = (fun conf progs => cc conf (progs.map (fun p =>
      word_to_word.compile_single bits tt kk aa co (p, none)))) ∧
    coracle = (fun n => let q := st.compile_oracle n
      (q.1, q.2.map (fun p => word_to_word.compile_single bits tt kk aa co (p, none)))) ∧
    word_simpProof.gc_fun_const_ok st.gc_fun →
    ∃ perm', let (res,rst) := wordSem.evaluate (prog, {st with permute := perm'})
      if res = some .Error then True else
        let (res1,rst1) := wordSem.evaluate
          (prog, {{ {st with code := l} with compile_oracle := coracle} with compile := cc})
        res1 = res ∧ code_rel bits rst.code rst1.code ∧
        sptree.domain rst.code = sptree.domain rst1.code ∧
        rst1 = {{ {rst with code := rst1.code} with
          compile_oracle := (fun n => ((rst.compile_oracle n).1,
            ((rst.compile_oracle n).2).map (fun p => word_to_word.compile_single bits tt kk aa co (p, none))))} with
          compile := cc} := by
  rintro ⟨hb, hbc, hrel, hdom, hcomp, rfl, hgc⟩
  have hC : Aux.M13PartJ.Cfg bits False
      (List.map (fun p => word_to_word.compile_single bits tt kk aa co (p, none))) cc st.compile := by
    refine ⟨hb, fun _ => hcomp, fun _ k x ps => ⟨_, _, rfl⟩, fun _ s l ls h1 h2 =>
      ⟨code_rel_union_fromAList (α := α) bits s l ls co tt kk aa ⟨hbc, h1, h2⟩, ?_⟩⟩
    refine Aux.M13PartJ.dom_union _ _ _ _ h2 (Aux.M13PartJ.dom_fromAList _ _ ?_)
    rw [List.map_map]
    rfl
  obtain ⟨perm', H⟩ := Aux.M13PartJ.sim_all hC prog st st.permute l
    ⟨hrel, hdom, hgc, rfl, fun h => h.elim⟩ (fun h => h.elim)
  refine ⟨perm', ?_⟩
  dsimp only
  rcases H with H | ⟨l', H, h1, h2⟩
  · rw [if_pos H]; trivial
  · split
    · trivial
    · have H' : evaluate (prog, {{ {st with code := l} with
          compile_oracle := (fun n => ((st.compile_oracle n).1, (st.compile_oracle n).2.map
            (fun p => word_to_word.compile_single bits tt kk aa co (p, none))))} with
          compile := cc}) = _ := H
      rw [H']
      exact ⟨rfl, h1, h2, rfl⟩
/- HOL4: bits = dimindex (:α) ∧ isa_bits co = bits ∧ ... ⇒ ∃perm' clk. ... -/
theorem compile_word_to_word_thm {α C F : Type}
    (st : wordSem.state α C F)
    (l : HOL.num_map (Nat × wordLang.prog × backend_common.metadata))
    (bits : Nat) (co : asm.asm_config) (tt : Prop) (kk aa : Nat)
    (coracle : Nat → C × List (Nat × Nat × wordLang.prog × backend_common.metadata))
    (cc : C → List (Nat × Nat × wordLang.prog × backend_common.metadata) →
      Option (List word8 × List (HOL.word α) × C)) (start : Nat) :
    bits = dimindex α ∧ asm.isa_bits co = bits ∧ code_rel bits st.code l ∧
    sptree.domain st.code = sptree.domain l ∧
    st.compile = (fun conf progs => cc conf (progs.map (fun p =>
      word_to_word.full_compile_single bits tt kk aa co (p, none)))) ∧
    coracle = (fun n => let q := st.compile_oracle n
      (q.1, q.2.map (fun p => word_to_word.full_compile_single bits tt kk aa co (p, none)))) ∧
    word_simpProof.gc_fun_const_ok st.gc_fun →
    ∃ (perm' : Nat → Nat → Nat) (clk : Nat), let prog := wordLang.Call none (some start) [0] none
      let (res,rst) := wordSem.evaluate (prog, {st with permute := perm'})
      if res = some .Error then True else
        let (res1,rst1) := wordSem.evaluate (prog,
          ({{{{{st with code := sptree.map (fun (p : Nat × wordLang.prog × backend_common.metadata) =>
            (p.1, word_remove.remove_must_terminate p.2.1, p.2.2)) l} with
            clock := st.clock + clk} with termdep := 0} with compile := cc} with compile_oracle := coracle}))
        res1 = res ∧ rst1.clock = rst.clock ∧ rst1.ffi = rst.ffi ∧ rst1.stack_max = rst.stack_max := by
  rintro ⟨hb, hbc, hrel, hdom, hcomp, rfl, hgc⟩
  have hcomp' : st.compile = (fun conf progs =>
      (fun cfg => cc cfg ∘ List.map Aux.M13PartJ.rmO) conf (progs.map (fun p =>
        word_to_word.compile_single bits tt kk aa co (p, none)))) := by
    rw [hcomp]
    funext conf progs
    simp only [Function.comp, List.map_map]
    rfl
  obtain ⟨perm', H⟩ := compile_single_correct (.Call none (some start) [0] none) st l _
    (fun cfg => cc cfg ∘ List.map Aux.M13PartJ.rmO) bits co tt kk aa
    ⟨hb, hbc, hrel, hdom, hcomp', rfl, hgc⟩
  refine ⟨perm', ?_⟩
  dsimp only at H ⊢
  by_cases he : (evaluate (.Call none (some start) [0] none, {st with permute := perm'})).1 = some .Error
  · exact ⟨0, by rw [if_pos he]; trivial⟩
  rw [if_neg he] at H
  simp only [if_neg he]
  obtain ⟨h1, _, _, h4⟩ := H
  obtain ⟨clk, K⟩ := Aux.M13PartJ.rm_correct (c := cc) (.Call none (some start) [0] none) _
    rfl (by rw [h1]; exact he)
  refine ⟨clk, ?_⟩
  rw [show word_remove.remove_must_terminate (.Call none (some start) [0] none) =
    .Call none (some start) [0] none from by rw [word_remove.remove_must_terminate_pmatch]; rfl] at K
  have eo: (fun n => ((st.compile_oracle n).1, (st.compile_oracle n).2.map (fun p =>
      word_to_word.full_compile_single bits tt kk aa co (p, none)))) =
      (fun n => ((st.compile_oracle n).1, ((st.compile_oracle n).2.map (fun p =>
        word_to_word.compile_single bits tt kk aa co (p, none))).map Aux.M13PartJ.rmO)) := by
    funext n
    simp only [List.map_map]
    rfl
  rw [eo]
  have K' : evaluate (.Call none (some start) [0] none,
      ({{{{{st with code := sptree.map (fun (p : Nat × wordLang.prog × backend_common.metadata) =>
        (p.1, word_remove.remove_must_terminate p.2.1, p.2.2)) l} with
        clock := st.clock + clk} with termdep := 0} with compile := cc} with compile_oracle :=
          (fun n => ((st.compile_oracle n).1, ((st.compile_oracle n).2.map (fun p =>
            word_to_word.compile_single bits tt kk aa co (p, none))).map Aux.M13PartJ.rmO))})) = _ := K
  rw [K']
  refine ⟨h1, ?_, ?_, ?_⟩
  · exact congrArg (fun z => z.clock) h4
  · exact congrArg (fun z => z.ffi) h4
  · exact congrArg (fun z => z.stack_max) h4
/- HOL4: x = inst_select_exp bits c t1 t2 exp ⇒ (no_share_inst x ∨ c.ISA ≠ Ag32) -/
theorem cond16bit_inst_select_exp' (x : wordLang.prog) (bits t1 t2 : Nat) (c : asm.asm_config) (exp : wordLang.exp) :
  x = word_inst.inst_select_exp bits c t1 t2 exp → (no_share_inst x ∨ c.ISA ≠ .Ag32) := by
  intro hx
  by_cases hi : c.ISA = .Ag32
  · left
    rw [hx]
    exact wordConvsProof.inst_select_exp_not_created_subprogs
      (fun q => q ≠ .ShareInst (HOL.ARB : memop) 0 (.Var 0)) bits c t1 t2 exp
  · exact Or.inr hi
/- HOL4: x = inst_select bits c n p ∧ (no_share_inst p ∨ c.ISA ≠ Ag32) ⇒ (no_share_inst x ∨ c.ISA ≠ Ag32) -/
theorem cond16bit_inst_select (x p : wordLang.prog) (bits n : Nat) (c : asm.asm_config) :
  x = word_inst.inst_select bits c n p ∧ (no_share_inst p ∨ c.ISA ≠ .Ag32) → (no_share_inst x ∨ c.ISA ≠ .Ag32) := by
  rintro ⟨hx, hp⟩
  by_cases hi : c.ISA = .Ag32
  · left
    rw [hx]
    exact wordConvsProof.inst_select_not_created_subprogs
      (fun q => q ≠ .ShareInst (HOL.ARB : memop) 0 (.Var 0)) bits c n p
      (hp.resolve_right (by intro hn; exact hn hi))
  · exact Or.inr hi
/- HOL4: no_share_inst p ⇒ no_share_inst (remove_must_terminate p) -/
theorem remove_must_terminate_no_share_inst (p : wordLang.prog) : no_share_inst p → no_share_inst (word_remove.remove_must_terminate p) := by
  induction p using (_root_.measure (fun q : wordLang.prog => sizeOf q)).wf.induction with
  | h p ih =>
    intro hp
    rw [word_remove.remove_must_terminate_pmatch]
    cases p with
    | MustTerminate q =>
      simp only [no_share_inst, not_created_subprogs] at hp ⊢
      exact ih q (by change sizeOf q < sizeOf (wordLang.MustTerminate q); simp [wordLang.prog._sizeOf_inst]) hp.2
    | Seq p q =>
      simp only [no_share_inst, not_created_subprogs] at hp ⊢
      constructor
      · exact ih p (by change sizeOf p < sizeOf (wordLang.Seq p q); simp [wordLang.prog._sizeOf_inst]; omega) hp.1
      · exact ih q (by change sizeOf q < sizeOf (wordLang.Seq p q); simp [wordLang.prog._sizeOf_inst]; omega) hp.2
    | If cmp r ri p q =>
      simp only [no_share_inst, not_created_subprogs] at hp ⊢
      constructor
      · exact ih p (by change sizeOf p < sizeOf (wordLang.If cmp r ri p q); simp [wordLang.prog._sizeOf_inst]; omega) hp.1
      · exact ih q (by change sizeOf q < sizeOf (wordLang.If cmp r ri p q); simp [wordLang.prog._sizeOf_inst]; omega) hp.2
    | Loop names p exits =>
      simp only [no_share_inst, not_created_subprogs] at hp ⊢
      exact ih p (by change sizeOf p < sizeOf (wordLang.Loop names p exits); simp [wordLang.prog._sizeOf_inst]; omega) hp
    | Call ret dest args handler =>
      rcases ret with _ | ⟨v, cuts, rp, l1, l2⟩ <;>
        rcases handler with _ | ⟨hv, hp', hl1, hl2⟩ <;>
        simp only [no_share_inst, not_created_subprogs, Option.map] at hp ⊢
      · exact hp
      · exact ⟨hp.1, hp.2.1, hp.2.2.1, ih hp' (by change sizeOf hp' < sizeOf (wordLang.Call none dest args (some (hv,hp',hl1,hl2))); simp [wordLang.prog._sizeOf_inst]; omega) hp.2.2.2⟩
      · exact ⟨hp.1, ⟨ih rp (by change sizeOf rp < sizeOf (wordLang.Call (some (v,cuts,rp,l1,l2)) dest args none); simp [wordLang.prog._sizeOf_inst]; omega) hp.2.1, trivial⟩⟩
      · exact ⟨hp.1, ih rp (by change sizeOf rp < sizeOf (wordLang.Call (some (v,cuts,rp,l1,l2)) dest args (some (hv,hp',hl1,hl2))); simp [wordLang.prog._sizeOf_inst]; omega) hp.2.1, hp.2.2.1, ih hp' (by change sizeOf hp' < sizeOf (wordLang.Call (some (v,cuts,rp,l1,l2)) dest args (some (hv,hp',hl1,hl2))); simp [wordLang.prog._sizeOf_inst]; omega) hp.2.2.2⟩
    | _ => simp_all [no_share_inst, not_created_subprogs]
/- HOL4: no_share_inst (FST (SND (SND (FST prog_info)))) ⇒ ... -/
theorem full_compile_single_no_share_inst {α : Type}
    (prog_info : (Nat × Nat × wordLang.prog × α) × Option (HOL.num_map Nat))
    (bits : Nat) (two_reg_arith : Prop) (reg_count alg : Nat) (c : asm.asm_config) :
    no_share_inst prog_info.1.2.2.1 →
      no_share_inst (word_to_word.full_compile_single bits two_reg_arith
        reg_count alg c prog_info).2.2.1 := by
  intro hp
  have hc : no_share_inst (word_to_word.compile_single bits two_reg_arith reg_count alg c prog_info).2.2.1 :=
    Aux.M13PartJ.compile_single_not_created_subprogs_bridge
      (fun q => q ≠ .ShareInst (HOL.ARB : memop) 0 (.Var 0)) prog_info bits two_reg_arith reg_count alg c hp
  unfold word_to_word.full_compile_single
  cases hq : word_to_word.compile_single bits two_reg_arith reg_count alg c prog_info with
  | mk n rest =>
    rcases rest with ⟨a, p, md⟩
    rw [hq] at hc
    exact remove_must_terminate_no_share_inst p hc
/- HOL4: EVERY (...) p ⇒ let (_,progs) = compile wc ac p in ... -/
theorem compile_to_word_conventions {α : Type} (wc : word_to_word.config) (ac : asm.asm_config)
    (p : List (Nat × Nat × wordLang.prog × backend_common.metadata)) :
    (∀ q, List.Mem q p → no_share_inst q.2.2.1 ∨ ac.ISA ≠ .Ag32) →
    let (_,progs) := word_to_word.compile wc ac p
    progs.map Prod.fst = p.map Prod.fst ∧
    HOL.LIST_REL labels_rel
      (p.map (fun q => extract_labels q.2.2.1))
      (progs.map (fun q => extract_labels q.2.2.1)) ∧
    (∀ q, List.Mem q progs →
      flat_exp_conventions q.2.2.1 ∧
      post_alloc_conventions (asm.isa_bits ac) (ac.reg_count - (5 + ac.avoid_regs.length)) q.2.2.1 ∧
      (asm.isa_bits ac = dimindex α ∧
        (∀ r, List.Mem r p → every_inst (inst_ok_less ac) r.2.2.1) ∧
        addr_offset_ok ac 0 ∧ hw_offset_ok ac 0 ∧ byte_offset_ok ac 0 →
        full_inst_ok_less ac q.2.2.1) ∧
      (ac.two_reg_arith → every_inst two_reg_inst q.2.2.1) ∧
      (no_share_inst q.2.2.1 ∨ ac.ISA ≠ .Ag32)) := by
  intro hsh
  dsimp only [word_to_word.compile]
  have hlen := (Aux.M12PartH.next_oracle_length p.length wc.col_oracle).symm
  generalize (word_to_word.next_n_oracle p.length wc.col_oracle).1 = os at hlen ⊢
  generalize ac.reg_count - (5 + ac.avoid_regs.length) = k
  generalize wc.reg_alg = a
  have H := fun (x : Nat × Nat × wordLang.prog × backend_common.metadata) o =>
    Aux.M13PartJ.fcs_conv x.1 x.2.1 x.2.2.1 x.2.2.2 o ac.two_reg_arith k a ac _ rfl
  refine ⟨?_, ?_, ?_⟩
  · clear hsh
    induction p generalizing os with
    | nil => rfl
    | cons x xs ih =>
      cases os with
      | nil => cases hlen
      | cons o os =>
        simp only [List.zip_cons_cons, List.map_cons]
        rw [ih os (Nat.succ.inj hlen)]
        rfl
  · clear hsh
    induction p generalizing os with
    | nil => exact trivial
    | cons x xs ih =>
      cases os with
      | nil => cases hlen
      | cons o os =>
        exact ⟨(H x o).1, ih os (Nat.succ.inj hlen)⟩
  · intro q hq
    obtain ⟨⟨x, o⟩, hm, rfl⟩ := List.mem_map.mp hq
    have hx : x ∈ p := (List.of_mem_zip hm).1
    obtain ⟨_, h2, h3, h4, h5⟩ := H x o
    refine ⟨h2, h3, fun h => h4 ⟨h.2.1 x hx, h.2.2⟩, h5, ?_⟩
    rcases hsh x hx with h | h
    · exact Or.inl (full_compile_single_no_share_inst (x,o) _ _ _ _ _ h)
    · exact Or.inr h
/- HOL4: find_code op args c1 sz = SOME v ∧ code_rel bits c1 c2 ∧ ... ⇒ ... -/
theorem code_rel_not_created_subprogs {α M S : Type}
    (op : Option Nat) (args : List (wordSem.word_loc α))
    (c1 c2 : HOL.num_map (Nat × wordLang.prog × M)) (sz : HOL.num_map S)
    (v v' : List (wordSem.word_loc α) × wordLang.prog × Option S)
    (bits : Nat) (P : wordLang.prog → Prop) :
    wordSem.find_code op args c1 sz = some v ∧ code_rel bits c1 c2 ∧
    not_created_subprogs P v.2.1 ∧ wordSem.find_code op args c2 sz = some v' →
    not_created_subprogs P v'.2.1 := by
  rintro ⟨hf1, hrel, hp, hf2⟩
  have transfer (key arity : Nat) (p : wordLang.prog) (md : M)
      (hlookup : sptree.lookup key c1 = some (arity,p,md))
      (hp : not_created_subprogs P p) :
      ∃ out, sptree.lookup key c2 = some out ∧ not_created_subprogs P out.2.1 := by
    obtain ⟨col, t, k, a, c, hbits, hout⟩ := hrel key (arity,p,md) hlookup
    refine ⟨(word_to_word.compile_single bits t k a c ((key,arity,p,md),col)).2, hout, ?_⟩
    exact wordConvsProof.compile_single_not_created_subprogs P ((key,arity,p,md),col) bits t k a c hp
  cases op with
  | some key =>
    cases hlookup : sptree.lookup key c1 with
    | none => simp [wordSem.find_code, hlookup] at hf1
    | some z =>
      rw [wordSem.find_code, hlookup] at hf1
      have hlen : args.length = z.1 := by
        by_cases hn : args.length = z.1
        · exact hn
        · exfalso
          simpa [wordSem.find_code, hlookup, hn] using hf1
      have hv : (args, z.2.1, sptree.lookup key sz) = v := by
        simpa [wordSem.find_code, hlookup, hlen] using hf1
      have hpz : not_created_subprogs P z.2.1 := by
        have heq : z.2.1 = v.2.1 := by simpa using congrArg (fun x => x.2.1) hv
        rw [heq]
        exact hp
      obtain ⟨out, hout, houtp⟩ := transfer key z.1 z.2.1 z.2.2 hlookup hpz
      rw [wordSem.find_code, hout] at hf2
      have hlen' : args.length = out.1 := by
        by_cases hn : args.length = out.1
        · exact hn
        · exfalso
          simpa [wordSem.find_code, hout, hn] using hf2
      have hv' : (args, out.2.1, sptree.lookup key sz) = v' := by
        simpa [wordSem.find_code, hout, hlen'] using hf2
      have heq' : out.2.1 = v'.2.1 := by simpa using congrArg (fun x => x.2.1) hv'
      rw [← heq']
      exact houtp
  | none =>
    cases args with
    | nil => simp [wordSem.find_code] at hf1
    | cons first rest =>
      cases hlast : (first :: rest).getLast? with
      | none => simp [wordSem.find_code, hlast] at hf1
      | some last =>
        cases last with
        | Word w => simp [wordSem.find_code, hlast] at hf1
        | Loc key n =>
          cases n with
          | zero =>
            cases hlookup : sptree.lookup key c1 with
            | none => simp [wordSem.find_code, hlast, hlookup] at hf1
            | some z =>
              simp [wordSem.find_code, hlast, hlookup] at hf1
              have hlen : (first :: rest).length = z.1 + 1 := by
                simpa [List.length_cons] using congrArg Nat.succ hf1.1
              have hv : (HOL.FRONT (first :: rest), z.2.1, sptree.lookup key sz) = v := by
                exact hf1.2
              have hpz : not_created_subprogs P z.2.1 := by
                have heq : z.2.1 = v.2.1 := by simpa using congrArg (fun x => x.2.1) hv
                rw [heq]
                exact hp
              obtain ⟨out, hout, houtp⟩ := transfer key z.1 z.2.1 z.2.2 hlookup hpz
              simp [wordSem.find_code, hlast, hout] at hf2
              have hlen' : (first :: rest).length = out.1 + 1 := by
                simpa [List.length_cons] using congrArg Nat.succ hf2.1
              have hv' : (HOL.FRONT (first :: rest), out.2.1, sptree.lookup key sz) = v' := by
                exact hf2.2
              have heq' : out.2.1 = v'.2.1 := by simpa using congrArg (fun x => x.2.1) hv'
              rw [← heq']
              exact houtp
          | succ n => simp [wordSem.find_code, hlast] at hf1
/- HOL4: code_rel_P = Q.GEN `P` code_rel_not_created_subprogs -/
theorem code_rel_P {α M S : Type}
    (op : Option Nat) (args : List (wordSem.word_loc α))
    (c1 c2 : HOL.num_map (Nat × wordLang.prog × M)) (sz : HOL.num_map S)
    (v v' : List (wordSem.word_loc α) × wordLang.prog × Option S)
    (bits : Nat) (P : wordLang.prog → Prop) :
    wordSem.find_code op args c1 sz = some v ∧ code_rel bits c1 c2 ∧
    not_created_subprogs P v.2.1 ∧ wordSem.find_code op args c2 sz = some v' →
    not_created_subprogs P v'.2.1 := by
  exact code_rel_not_created_subprogs op args c1 c2 sz v v' bits P
/- HOL4: code_rel_no_alloc -/
theorem code_rel_no_alloc {α M S : Type}
    (op : Option Nat) (args : List (wordSem.word_loc α))
    (c1 c2 : HOL.num_map (Nat × wordLang.prog × M)) (sz : HOL.num_map S)
    (v v' : List (wordSem.word_loc α) × wordLang.prog × Option S) (bits : Nat) :
    wordSem.find_code op args c1 sz = some v ∧ code_rel bits c1 c2 ∧
    no_alloc v.2.1 ∧ wordSem.find_code op args c2 sz = some v' → no_alloc v'.2.1 := by
  intro h
  apply code_rel_not_created_subprogs op args c1 c2 sz v v' bits
    (fun q => q ≠ .Alloc 0 (.LN,.LN))
  exact h
/- HOL4: code_rel_no_install -/
theorem code_rel_no_install {α M S : Type}
    (op : Option Nat) (args : List (wordSem.word_loc α))
    (c1 c2 : HOL.num_map (Nat × wordLang.prog × M)) (sz : HOL.num_map S)
    (v v' : List (wordSem.word_loc α) × wordLang.prog × Option S) (bits : Nat) :
    wordSem.find_code op args c1 sz = some v ∧ code_rel bits c1 c2 ∧
    no_install v.2.1 ∧ wordSem.find_code op args c2 sz = some v' → no_install v'.2.1 := by
  intro h
  apply code_rel_not_created_subprogs op args c1 c2 sz v v' bits
    (fun q => q ≠ .Install 0 0 0 0 0 (.LN,.LN))
  exact h
/- HOL4: no_install_no_alloc_compile_single_correct -/
theorem no_install_no_alloc_compile_single_correct {α C F : Type}
    (prog : wordLang.prog) (st : wordSem.state α C F)
    (l : HOL.num_map (Nat × wordLang.prog × backend_common.metadata))
    (bits : Nat) (tt : Prop) (kk aa : Nat) (co : asm.asm_config)
    (cc : C → List (Nat × Nat × wordLang.prog × backend_common.metadata) →
      Option (List word8 × List (HOL.word α) × C)) :
    bits = dimindex α ∧ code_rel bits st.code l ∧ no_install prog ∧ no_alloc prog ∧
    no_install_code st.code ∧ no_alloc_code st.code ∧ sptree.domain st.code = sptree.domain l ∧
    word_simpProof.gc_fun_const_ok st.gc_fun →
    ∃ perm', let (res,rst) := wordSem.evaluate (prog, {st with permute := perm'})
      if res = some .Error then True else
        let (res1,rst1) := wordSem.evaluate (prog, {st with code := l})
        res1 = res ∧ code_rel bits rst.code rst1.code ∧
        sptree.domain rst.code = sptree.domain rst1.code ∧ rst1 = {rst with code := rst1.code} := by
  rintro ⟨hb, hrel, p1, _, hni, _, hdom, hgc⟩
  have hC : Aux.M13PartJ.Cfg bits True id st.compile st.compile :=
    ⟨hb, fun h => (h trivial).elim, fun h => (h trivial).elim, fun h => (h trivial).elim⟩
  obtain ⟨perm', H⟩ := Aux.M13PartJ.sim_all hC prog st st.permute l
    ⟨hrel, hdom, hgc, rfl, fun _ => hni⟩ (fun _ => p1)
  refine ⟨perm', ?_⟩
  dsimp only
  rcases H with H | ⟨l', H, h1, h2⟩
  · rw [if_pos H]; trivial
  · split
    · trivial
    · have H' : evaluate (prog, {st with code := l}) = _ := H
      have hc : (evaluate (prog, {st with permute := perm'})).2.compile = st.compile :=
        (Aux.M12PartC.ev_cR prog {st with permute := perm'}).2.2.2.2.2.2.1.symm
      rw [H']
      exact ⟨rfl, h1, h2, Aux.M13PartJ.tr_id hc⟩
/- HOL4: no_mt prog ⇒ remove_must_terminate prog = prog -/
theorem no_mt_remove_must_terminate_const (prog : wordLang.prog) :
    no_mt prog → word_remove.remove_must_terminate prog = prog := by
  induction prog using (_root_.measure (fun q : wordLang.prog => sizeOf q)).wf.induction with
  | h p ih =>
    intro hp
    rw [word_remove.remove_must_terminate_pmatch]
    cases p with
    | MustTerminate q => simp [no_mt, not_created_subprogs] at hp
    | Seq p q =>
      simp only [no_mt, not_created_subprogs] at hp
      simp only [ih p (by change sizeOf p < sizeOf (wordLang.Seq p q); simp [wordLang.prog._sizeOf_inst]; omega) hp.1,
        ih q (by change sizeOf q < sizeOf (wordLang.Seq p q); simp [wordLang.prog._sizeOf_inst]; omega) hp.2]
    | If cmp r ri p q =>
      simp only [no_mt, not_created_subprogs] at hp
      simp only [ih p (by change sizeOf p < sizeOf (wordLang.If cmp r ri p q); simp [wordLang.prog._sizeOf_inst]; omega) hp.1,
        ih q (by change sizeOf q < sizeOf (wordLang.If cmp r ri p q); simp [wordLang.prog._sizeOf_inst]; omega) hp.2]
    | Loop names p exits =>
      simp only [no_mt, not_created_subprogs] at hp
      simp only [ih p (by change sizeOf p < sizeOf (wordLang.Loop names p exits); simp [wordLang.prog._sizeOf_inst]; omega) hp]
    | Call ret dest args handler =>
      rcases ret with _ | ⟨v, cuts, rp, l1, l2⟩ <;>
        rcases handler with _ | ⟨hv, hp', hl1, hl2⟩ <;>
        simp only [no_mt, not_created_subprogs, Option.map] at hp ⊢
      · have hh := ih hp' (by change sizeOf hp' < sizeOf (wordLang.Call none dest args (some (hv,hp',hl1,hl2))); simp [wordLang.prog._sizeOf_inst]; omega) hp.2.2.2
        simp [hh]
      · have hr := ih rp (by change sizeOf rp < sizeOf (wordLang.Call (some (v,cuts,rp,l1,l2)) dest args none); simp [wordLang.prog._sizeOf_inst]; omega) hp.2.1
        simp [hr]
      · have hr := ih rp (by change sizeOf rp < sizeOf (wordLang.Call (some (v,cuts,rp,l1,l2)) dest args (some (hv,hp',hl1,hl2))); simp [wordLang.prog._sizeOf_inst]; omega) hp.2.1
        have hh := ih hp' (by change sizeOf hp' < sizeOf (wordLang.Call (some (v,cuts,rp,l1,l2)) dest args (some (hv,hp',hl1,hl2))); simp [wordLang.prog._sizeOf_inst]; omega) hp.2.2.2
        simp [hr, hh]
    | _ => rfl
/- HOL4: no_mt (...) ⇒ full_compile_single ... = compile_single ... -/
theorem no_mt_full_compile_single {α : Type}
    (x : (Nat × Nat × wordLang.prog × α) × Option (HOL.num_map Nat))
    (bits : Nat) (tt : Prop) (kk aa : Nat) (c : asm.asm_config) :
    no_mt x.1.2.2.1 →
      word_to_word.full_compile_single bits tt kk aa c x = word_to_word.compile_single bits tt kk aa c x := by
  intro h
  have hc : no_mt (word_to_word.compile_single bits tt kk aa c x).2.2.1 :=
    Aux.M13PartJ.compile_single_not_created_subprogs_bridge
      (fun q => q ≠ .MustTerminate .Skip) x bits tt kk aa c h
  unfold word_to_word.full_compile_single
  cases hq : word_to_word.compile_single bits tt kk aa c x with
  | mk n rest =>
    rcases rest with ⟨a, p, md⟩
    rw [hq] at hc
    change (n, a, word_remove.remove_must_terminate p, md) = (n, a, p, md)
    rw [no_mt_remove_must_terminate_const p hc]
/- HOL4: no_mt_code ... ⇒ MAP full_compile_single ... = MAP compile_single ... -/
theorem no_mt_code_full_compile_single {α : Type}
    (progs : List (Nat × Nat × wordLang.prog × α))
    (x : List (Option (HOL.num_map Nat))) (bits : Nat) (tt : Prop) (kk aa : Nat)
    (co : asm.asm_config) :
    no_mt_code (sptree.fromAList progs) ∧ HOL.ALL_DISTINCT (progs.map Prod.fst) ∧
    x.length = progs.length →
    (progs.zip x).map (fun p => word_to_word.full_compile_single bits tt kk aa co (p.1,p.2)) =
    (progs.zip x).map (fun p => word_to_word.compile_single bits tt kk aa co (p.1,p.2)) := by
  induction progs generalizing x with
  | nil => intro h; simp at h ⊢
  | cons p ps ih =>
    intro h
    cases x with
    | nil => simp at h
    | cons o os =>
      have hcode := h.1
      have hdist := (Aux.ALL_DISTINCT_iff ((p :: ps).map Prod.fst)).mp h.2.1
      have hlen := h.2.2
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hpmt : no_mt p.2.2.1 := by
        apply hcode p.1 p.2.1 p.2.2.1 p.2.2.2
        simp [sptree.fromAList, Aux.lookup_insert]
      have htail : no_mt_code (sptree.fromAList ps) := by
        intro k n q md hk
        have hk' : HOL.ALOOKUP (ps.map (fun z => (z.1, (z.2.1, z.2.2.1, z.2.2.2)))) k = some (n,q,md) := by
          simpa [Aux.lookup_fromAList] using hk
        have hm := Aux.ALOOKUP_some_mem _ _ _ hk'
        have hmem : k ∈ ps.map Prod.fst := by
          rcases List.mem_map.mp hm with ⟨z, hz, heq⟩
          have hz' : z.1 = k := by simpa using congrArg Prod.fst heq
          exact List.mem_map.mpr ⟨z, hz, hz'⟩
        have hne : k ≠ p.1 := by
          intro he
          subst k
          exact (List.nodup_cons.mp hdist).1 hmem
        apply hcode k n q md
        simp [sptree.fromAList, Aux.lookup_insert, hne, hk]
      have hrest := ih (x := os) ⟨htail, (Aux.ALL_DISTINCT_iff _).mpr (List.nodup_cons.mp hdist).2, hlen⟩
      simp only [List.zip_cons_cons, List.map_cons]
      rw [no_mt_full_compile_single (x := (p,o)) bits tt kk aa co hpmt]
      exact congrArg (List.cons (word_to_word.compile_single bits tt kk aa co (p,o))) hrest
/- HOL4: compile c1 c2 code = (col,code') ⇒ code_rel_ext ... -/
theorem code_rel_ext_word_to_word {α : Type}
    (c1 : word_to_word.config) (c2 : asm.asm_config)
    (code : List (Nat × Nat × wordLang.prog × α))
    (col : List (Option (HOL.num_map Nat)))
    (code' : List (Nat × Nat × wordLang.prog × α)) :
    word_to_word.compile c1 c2 code = (col,code') →
      code_rel_ext (asm.isa_bits c2) (sptree.fromAList code) (sptree.fromAList code') := by
  intro hc
  have hcode : code' =
      (code.zip (word_to_word.next_n_oracle code.length c1.col_oracle).1).map
        (fun p => word_to_word.full_compile_single (asm.isa_bits c2) c2.two_reg_arith
          (c2.reg_count - (5 + c2.avoid_regs.length)) c1.reg_alg c2 (p.1,p.2)) := by
    unfold word_to_word.compile at hc
    simpa using (congrArg Prod.snd hc).symm
  have hzip : ∀ (xs : List (Nat × Nat × wordLang.prog × α))
      (ys : List (Option (HOL.num_map Nat))), xs.length = ys.length →
      ∀ n a p md, HOL.ALOOKUP xs n = some (a,p,md) →
        ∃ o, HOL.ALOOKUP
          ((xs.zip ys).map (fun q => word_to_word.full_compile_single (asm.isa_bits c2)
            c2.two_reg_arith (c2.reg_count - (5 + c2.avoid_regs.length)) c1.reg_alg c2 (q.1,q.2))) n =
          some (word_to_word.full_compile_single (asm.isa_bits c2) c2.two_reg_arith
            (c2.reg_count - (5 + c2.avoid_regs.length)) c1.reg_alg c2 ((n,a,p,md),o)).2 := by
    intro xs
    induction xs with
    | nil =>
      intro ys hlen n a p md h
      simp [HOL.ALOOKUP] at h
    | cons x xs ih =>
      intro ys hlen n a p md h
      cases ys with
      | nil => simp at hlen
      | cons o ys =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        obtain ⟨xn, xa, xp, xmd⟩ := x
        have hfst : (word_to_word.full_compile_single (asm.isa_bits c2) c2.two_reg_arith
            (c2.reg_count - (5 + c2.avoid_regs.length)) c1.reg_alg c2
            ((xn,xa,xp,xmd),o)).1 = xn := by
          simp [word_to_word.full_compile_single, word_to_word.compile_single]
        by_cases hk : xn = n
        · subst n
          simp only [HOL.ALOOKUP, if_pos rfl] at h
          cases h
          refine ⟨o, ?_⟩
          simp [HOL.ALOOKUP, hfst, word_to_word.full_compile_single,
            word_to_word.compile_single]
        · simp only [HOL.ALOOKUP, if_neg hk] at h
          obtain ⟨o', ho'⟩ := ih ys hlen n a p md h
          refine ⟨o', ?_⟩
          simp [HOL.ALOOKUP, hfst, hk, ho']
  unfold code_rel_ext
  intro n p₁ p₂ hp
  rw [Aux.lookup_fromAList] at hp ⊢
  obtain ⟨o, ho⟩ := hzip code (word_to_word.next_n_oracle code.length c1.col_oracle).1
    (Aux.M12PartH.next_oracle_length code.length c1.col_oracle).symm n p₁ p₂.1 p₂.2 hp.symm
  rw [hcode]
  exact ⟨c2.two_reg_arith, c2.reg_count - (5 + c2.avoid_regs.length), c1.reg_alg, c2, o, rfl, ho.symm⟩
/- HOL4: no_mt_code cd1 ∧ code_rel_ext bits cd1 cd2 ⇒ code_rel bits cd1 cd2 -/
theorem no_mt_code_rel_ext {α : Type}
    (cd1 cd2 : HOL.num_map (Nat × wordLang.prog × α)) (bits : Nat) :
    no_mt_code cd1 ∧ code_rel_ext bits cd1 cd2 → code_rel bits cd1 cd2 := by
  rintro ⟨hmt, hext⟩ n v hlookup
  have hv : some v = sptree.lookup n cd1 := hlookup.symm
  obtain ⟨t, k, a, c, col, hbits, hfull⟩ := hext n v.1 (v.2.1, v.2.2) hv
  refine ⟨col, t, k, a, c, hbits, ?_⟩
  have hnp : no_mt v.2.1 := hmt n v.1 v.2.1 v.2.2 hlookup
  rw [no_mt_full_compile_single (x := ((n, v.1, v.2.1, v.2.2), col)) bits t k a c hnp] at hfull
  exact hfull.symm
/- HOL4: code_rel_no_share_inst -/
theorem code_rel_no_share_inst {α M S : Type}
    (op : Option Nat) (args : List (wordSem.word_loc α))
    (c1 c2 : HOL.num_map (Nat × wordLang.prog × M)) (sz : HOL.num_map S)
    (v v' : List (wordSem.word_loc α) × wordLang.prog × Option S) (bits : Nat) :
    wordSem.find_code op args c1 sz = some v ∧ code_rel bits c1 c2 ∧
    no_share_inst v.2.1 ∧ wordSem.find_code op args c2 sz = some v' → no_share_inst v'.2.1 := by
  intro h
  apply code_rel_not_created_subprogs op args c1 c2 sz v v' bits
    (fun q => q ≠ .ShareInst (HOL.ARB : memop) 0 (.Var 0))
  exact h
/- HOL4: panLang_compile_word_to_word_thm -/
theorem panLang_compile_word_to_word_thm {α C F : Type}
    (st : wordSem.state α C F)
    (l : HOL.num_map (Nat × wordLang.prog × backend_common.metadata))
    (bits start : Nat) :
    bits = dimindex α ∧ code_rel bits st.code l ∧ no_install_code st.code ∧
    no_alloc_code st.code ∧ no_mt_code st.code ∧ sptree.domain st.code = sptree.domain l ∧
    word_simpProof.gc_fun_const_ok st.gc_fun →
    ∃ (perm' : Nat → Nat → Nat) (clk : Nat), let prog := wordLang.Call none (some start) [0] none
      let (res,rst) := wordSem.evaluate (prog, {st with permute := perm'})
      if res = some .Error then True else
        let (res1,rst1) := wordSem.evaluate (prog, {st with code := l})
        res1 = res ∧ rst1.clock = rst.clock ∧ rst1.ffi = rst.ffi ∧ rst1.stack_max = rst.stack_max := by
  rintro ⟨hb, hrel, hni, hna, _, hdom, hgc⟩
  have p1 : no_install (.Call none (some start) [0] none) := ⟨by simp, trivial, trivial⟩
  have hC : Aux.M13PartJ.Cfg bits True id st.compile st.compile :=
    ⟨hb, fun h => (h trivial).elim, fun h => (h trivial).elim, fun h => (h trivial).elim⟩
  obtain ⟨perm', H⟩ := Aux.M13PartJ.sim_all hC (.Call none (some start) [0] none) st st.permute l
    ⟨hrel, hdom, hgc, rfl, fun _ => hni⟩ (fun _ => p1)
  refine ⟨perm', 0, ?_⟩
  dsimp only
  rcases H with H | ⟨l', H, _, _⟩
  · rw [if_pos H]; trivial
  · split
    · trivial
    · have H' : evaluate (.Call none (some start) [0] none, {st with code := l}) = _ := H
      rw [H']
      exact ⟨rfl, rfl, rfl, rfl⟩
/- HOL4: word_to_word_compile_semantics -/
theorem word_to_word_compile_semantics {α B F : Type}
    (acomf : asm.asm_config) (wconf : word_to_word.config)
    (wprog0 wprog : List (Nat × Nat × wordLang.prog × backend_common.metadata))
    (col : List (Option (HOL.num_map Nat))) (s t : wordSem.state α B F) (start : Nat) :
    asm.isa_bits acomf = dimindex α ∧ word_to_word.compile wconf acomf wprog0 = (col,wprog) ∧
    word_simpProof.gc_fun_const_ok s.gc_fun ∧ no_install_code (sptree.fromAList wprog0) ∧
    no_alloc_code (sptree.fromAList wprog0) ∧ no_install_code s.code ∧ no_alloc_code s.code ∧
    no_mt_code (sptree.fromAList wprog0) ∧ HOL.ALL_DISTINCT (wprog0.map Prod.fst) ∧
    s.stack = [] ∧ t.code = sptree.fromAList wprog ∧ sptree.lookup 0 t.locals = some (.Loc 1 0) ∧
    t = {s with code := t.code} ∧ s.code = sptree.fromAList wprog0 ∧
    wordSem.semantics s start ≠ ffi.Fail → wordSem.semantics s start = wordSem.semantics t start := by
  rintro ⟨hb, hcomp, hgc, hni, hna, _, _, hmt, _, hstk, htc, _, ht, hsc, hsem⟩
  rw [htc] at ht
  clear htc
  subst ht
  haveI : Nonempty B := ⟨(s.compile_oracle 0).1⟩
  haveI : Nonempty F := ⟨s.ffi.ffi_state⟩
  have hrel : code_rel (asm.isa_bits acomf) s.code (sptree.fromAList wprog) := by
    rw [hsc]
    exact no_mt_code_rel_ext _ _ _ ⟨hmt, code_rel_ext_word_to_word _ _ _ _ _ hcomp⟩
  have hdom : sptree.domain s.code = sptree.domain (sptree.fromAList wprog) := by
    rw [hsc]
    exact Aux.M13PartJ.dom_fromAList _ _ (Aux.M13PartJ.compile_names _ _ _ _ _ hcomp).symm
  rw [← hsc] at hni hna
  apply Aux.M13PartJ.semantics_congr
  intro k
  have hne : (evaluate (.Call none (some start) [0] none, {s with clock := k})).1 ≠ some .Error := by
    intro he
    apply hsem
    unfold wordSem.semantics
    exact if_pos ⟨k, by rw [he]; trivial⟩
  have p1 : no_install (.Call none (some start) [0] none) :=
    ⟨by simp, trivial, trivial⟩
  have p2 : no_alloc (.Call none (some start) [0] none) :=
    ⟨by simp, trivial, trivial⟩
  obtain ⟨perm', H⟩ := no_install_no_alloc_compile_single_correct
    (.Call none (some start) [0] none) {s with clock := k} (sptree.fromAList wprog)
    (asm.isa_bits acomf) True 0 0 acomf s.compile ⟨hb, hrel, p1, p2, hni, hna, hdom, hgc⟩
  obtain ⟨perm2, stk, W, _⟩ := permute_swap_lemma3 (.Call none (some start) [0] none)
    {s with clock := k} perm' [] ⟨hne, hna, p2, hni, p1, by
      intro sf hsf
      have hsf' : sf ∈ s.stack := hsf
      rw [hstk] at hsf'
      cases hsf'⟩
  rw [W] at H
  dsimp only at H
  rw [if_neg hne] at H
  exact ⟨H.1.symm, (congrArg (fun z => z.ffi.io_events) H.2.2.2).symm⟩

end word_to_wordProof
