import CakeML.Aux.M12PartJ.DeadInst
import CakeML.Aux.M12PartA.Trees

open Classical
noncomputable section
namespace Aux.M12PartJ
open HOL wordSem wordLang word_alloc wordConvs
set_option pp.structureInstances false

abbrev snames := List stackLang.store_name
abbrev cuts := List (HOL.num_set × HOL.num_set)

/-- Two stores agree outside a list of dead names. -/
def srel {β : Type} (nl : snames) (s t : HOL.fmap stackLang.store_name β) : Prop :=
  ∀ n, ¬ List.Mem n nl → HOL.FLOOKUP s n = HOL.FLOOKUP t n

/-- What remains true after a run of a program without its dead code. -/
def dead_post {α C F : Type} (live : HOL.num_set) (nlive : snames) (lt : cuts) (res : Option (result α))
    (rst : state α C F) (t : HOL.num_map (word_loc α)) (ts : HOL.fmap stackLang.store_name (word_loc α)) : Prop :=
  match res with
  | none => agree live rst.locals t ∧ srel nlive rst.store ts
  | some (.Break n) => rst.store = ts ∧ (match oEL n lt with | none => True | some (_,e) => agree e rst.locals t)
  | some (.Continue n) => rst.store = ts ∧ (match oEL n lt with | none => True | some (e,_) => agree e rst.locals t)
  | some _ => rst.locals = t ∧ rst.store = ts

/-- `p'` run on fewer locals and fewer store entries does what `p` does. -/
def Sim (α C F : Type) (p p' : wordLang.prog) (live : HOL.num_set) (nlive : snames) (lt : cuts)
    (livein : HOL.num_set) (nlivein : snames) : Prop :=
  ∀ (st : state α C F) t ts res rst, agree livein st.locals t → srel nlivein st.store ts →
    evaluate (p,st) = (res,rst) → res ≠ some .Error →
    ∃ t' ts', evaluate (p',{st with locals := t, store := ts}) =
        (res,{rst with locals := t', store := ts'}) ∧ dead_post live nlive lt res rst t' ts'

theorem agree_refl {β : Type} (L : HOL.num_set) (s : HOL.num_map β) : agree L s s := fun _ _ _ h => h

theorem srel_refl {β : Type} (nl : snames) (s : HOL.fmap stackLang.store_name β) : srel nl s s := fun _ _ => rfl

theorem srel_nil {β : Type} {s t : HOL.fmap stackLang.store_name β} (h : srel [] s t) : s = t :=
  Aux.fmap_ext (fun n => h n (fun hm => nomatch hm))

theorem post_refl {α C F : Type} (live : HOL.num_set) (nlive : snames) (lt : cuts) (res : Option (result α))
    (rst : state α C F) : dead_post live nlive lt res rst rst.locals rst.store := by
  cases res with
  | none => exact ⟨agree_refl _ _,srel_refl _ _⟩
  | some r =>
    cases r <;> first
      | exact ⟨rfl,rfl⟩
      | (refine ⟨rfl,?_⟩; split <;> first | trivial | exact agree_refl _ _)

theorem post_some {α C F : Type} {live live' : HOL.num_set} {nlive nlive' : snames} {lt : cuts} {r : result α}
    {rst : state α C F} {t ts} (h : dead_post live nlive lt (some r) rst t ts) :
    dead_post live' nlive' lt (some r) rst t ts := by
  cases r <;> exact h

theorem sim_skip (α C F : Type) (live nlive lt) : Sim α C F .Skip .Skip live nlive lt live nlive := by
  intro st t ts res rst ha hs h _
  rw [evaluate] at h
  cases h
  exact ⟨t,ts,by rw [evaluate],ha,hs⟩

theorem sim_seq {α C F : Type} {p p' q q' : wordLang.prog} {live m li : HOL.num_set} {nlive nm nli : snames}
    {lt : cuts} (hp : Sim α C F p p' m nm lt li nli) (hq : Sim α C F q q' live nlive lt m nm) :
    Sim α C F (.Seq p q) (.Seq p' q') live nlive lt li nli := by
  intro st t ts res rst ha hs h he
  rw [evaluate] at h
  generalize h1 : evaluate (p,st) = e at h
  obtain ⟨r,u⟩ := e
  simp only [fix_clock] at h
  by_cases hr : r = none
  · subst r
    simp only [if_true] at h
    obtain ⟨t1,ts1,h2,ha1,hs1⟩ := hp st t ts none u ha hs h1 (by simp)
    obtain ⟨t2,ts2,h3,hpost⟩ := hq {u with clock := min st.clock u.clock, termdep := st.termdep}
      t1 ts1 res rst ha1 hs1 h he
    refine ⟨t2,ts2,?_,hpost⟩
    rw [evaluate,h2]
    simp only [fix_clock,if_true]
    exact h3
  · simp only [if_neg hr] at h
    cases h
    obtain ⟨t1,ts1,h2,hpost⟩ := hp st t ts res u ha hs h1 he
    refine ⟨t1,ts1,?_,?_⟩
    · rw [evaluate,h2]
      simp only [fix_clock,if_neg hr]
    · cases res with
      | none => exact absurd rfl hr
      | some r => cases r <;> exact hpost

theorem evaluate_skip_seq {α C F : Type} (q : wordLang.prog) (s : state α C F) :
    evaluate (.Seq .Skip q,s) = evaluate (q,s) := by
  rw [evaluate,evaluate]
  simp only [fix_clock,if_true,Nat.min_self]

theorem evaluate_seq_skip {α C F : Type} (p : wordLang.prog) (s : state α C F) :
    evaluate (.Seq p .Skip,s) = evaluate (p,s) := by
  rw [evaluate,fix_clock_evaluate]
  generalize evaluate (p,s) = e
  obtain ⟨r,u⟩ := e
  dsimp only
  split
  next h => subst r; rw [evaluate]
  next => rfl

theorem sim_eval {α C F : Type} {p p' p'' : wordLang.prog} {live li nlive nli lt}
    (h : Sim α C F p p' live nlive lt li nli)
    (he : ∀ s : state α C F, evaluate (p'',s) = evaluate (p',s)) : Sim α C F p p'' live nlive lt li nli := by
  intro st t ts res rst ha hs h1 h2
  rw [he]
  exact h st t ts res rst ha hs h1 h2

theorem sim_must {α C F : Type} {p p' : wordLang.prog} {live li nlive nli lt}
    (h : Sim α C F p p' live nlive lt li nli) :
    Sim α C F (.MustTerminate p) (.MustTerminate p') live nlive lt li nli := by
  intro st t ts res rst ha hs h1 h2
  rw [evaluate] at h1
  split at h1
  next => cases h1; exact absurd rfl h2
  next htd =>
    generalize h3 : evaluate (p,{st with clock := MustTerminate_limit α, termdep := st.termdep - 1}) = e at h1
    obtain ⟨r,u⟩ := e
    dsimp only at h1
    split at h1
    next => cases h1; exact absurd rfl h2
    next hto =>
      cases h1
      obtain ⟨t1,ts1,h4,hpost⟩ := h
        {st with clock := MustTerminate_limit α, termdep := st.termdep - 1} t ts res u ha hs h3 h2
      refine ⟨t1,ts1,?_,?_⟩
      · rw [evaluate]
        simp only [if_neg htd]
        rw [h4]
        simp only [if_neg hto]
      · cases res with
        | none => exact hpost
        | some r => cases r <;> exact hpost

theorem agree_mono {β : Type} {L L' : HOL.num_set} {s t : HOL.num_map β} (h : agree L' s t)
    (hl : ∀ n, sptree.lookup n L = some () → sptree.lookup n L' = some ()) : agree L s t :=
  fun n v hn hv => h n v (hl n hn) hv

theorem agree_get {α C F : Type} {L : HOL.num_set} {st : state α C F} {t ts} {n : Nat}
    (h : agree L st.locals t) (hn : sptree.lookup n L = some ()) {v : word_loc α}
    (hv : get_var n st = some v) : get_var n {st with locals := t, store := ts} = some v := h n v hn hv

theorem sim_if {α C F : Type} {p p' q q' : wordLang.prog} {live lp lq li : HOL.num_set}
    {nlive np nq ni : snames} {lt : cuts} (c : asm.cmp) (r : Nat) (ri : asm.reg_imm)
    (hp : Sim α C F p p' live nlive lt lp np) (hq : Sim α C F q q' live nlive lt lq nq)
    (hr : sptree.lookup r li = some ()) (hri : ∀ n, ri = .Reg n → sptree.lookup n li = some ())
    (hlp : ∀ n, sptree.lookup n lp = some () → sptree.lookup n li = some ())
    (hlq : ∀ n, sptree.lookup n lq = some () → sptree.lookup n li = some ())
    (hn : ∀ n, n ∈ ni → n ∈ np ∧ n ∈ nq) :
    Sim α C F (.If c r ri p q) (.If c r ri p' q') live nlive lt li ni ∧
    (p' = .Skip → q' = .Skip → Sim α C F (.If c r ri p q) .Skip live nlive lt li ni) := by
  have key : ∀ (st : state α C F) t ts res rst, agree li st.locals t → srel ni st.store ts →
    evaluate (.If c r ri p q,st) = (res,rst) → res ≠ some .Error →
    ∃ t' ts', evaluate (.If c r ri p' q',{st with locals := t, store := ts}) =
        (res,{rst with locals := t', store := ts'}) ∧ dead_post live nlive lt res rst t' ts' ∧
      (p' = .Skip → q' = .Skip → evaluate (.Skip,{st with locals := t, store := ts}) =
        (res,{rst with locals := t', store := ts'})) := by
    intro st t ts res rst ha hs h he
    rw [evaluate] at h
    split at h
    case h_2 => cases h; exact absurd rfl he
    rename_i a b hga hgb
    have hgb' : get_var_imm ri {st with locals := t, store := ts} = some b := by
      cases ri with
      | Reg n => exact agree_get ha (hri n rfl) hgb
      | Imm w => exact hgb
    split at h
    case h_2 => cases h; exact absurd rfl he
    rename_i b hc
    split at h
    next hb =>
      obtain ⟨t1,ts1,h1,hpost⟩ := hp st t ts res rst (agree_mono ha hlp) (fun n hh => hs n (fun hm => hh (hn n hm).1)) h he
      refine ⟨t1,ts1,?_,hpost,fun e _ => e ▸ h1⟩
      rw [evaluate,agree_get ha hr hga,hgb']
      simp only [hc,if_pos hb,h1]
    next hb =>
      obtain ⟨t1,ts1,h1,hpost⟩ := hq st t ts res rst (agree_mono ha hlq) (fun n hh => hs n (fun hm => hh (hn n hm).2)) h he
      refine ⟨t1,ts1,?_,hpost,fun _ e => e ▸ h1⟩
      rw [evaluate,agree_get ha hr hga,hgb']
      simp only [hc,if_neg hb,h1]
  constructor
  · intro st t ts res rst ha hs h he
    obtain ⟨t1,ts1,h1,h2,_⟩ := key st t ts res rst ha hs h he
    exact ⟨t1,ts1,h1,h2⟩
  · intro e1 e2 st t ts res rst ha hs h he
    obtain ⟨t1,ts1,_,h2,h3⟩ := key st t ts res rst ha hs h he
    exact ⟨t1,ts1,h3 e1 e2,h2⟩

theorem cut_names_agree {β : Type} {names : HOL.num_set} {s t x : HOL.num_map β} (hr : agree names s t)
    (he : cut_names names s = some x) : cut_names names t = some x := by
  unfold cut_names at he ⊢
  split at he
  next hs =>
    have ht : HOL.SUBSET (sptree.domain names) (sptree.domain t) := by
      intro n hn
      obtain ⟨v,hv⟩ := (Aux.mem_domain _ _).mp (hs n hn)
      obtain ⟨_,hu⟩ := (Aux.domain_iff _ _).mp hn
      exact (Aux.mem_domain _ _).mpr ⟨v,hr n v hu hv⟩
    rw [if_pos ht]
    cases he
    congr 1
    apply Aux.M12PartA.tree_ext (Aux.M12PartA.wf_inter _ _) (Aux.M12PartA.wf_inter _ _)
    intro n
    rw [Aux.lookup_inter,Aux.lookup_inter]
    cases hn : sptree.lookup n names with
    | none => rfl
    | some v =>
      obtain ⟨w,hw⟩ := (Aux.mem_domain _ _).mp (hs n ((Aux.mem_domain _ _).mpr ⟨v,hn⟩))
      exact (hr n w hn hw).trans hw.symm
  next => cases he

theorem cut_envs_agree {β : Type} {names : wordLang.cutsets} {s t : HOL.num_map β} {x}
    (hr : agree (sptree.union names.1 names.2) s t)
    (he : cut_envs names s = some x) : cut_envs names t = some x := by
  have h1 : agree names.1 s t := agree_mono hr (fun n hn => by simp [Aux.lookup_union,hn])
  have h2 : agree names.2 s t := agree_mono hr (fun n hn => by
    rw [Aux.lookup_union]; cases h : sptree.lookup n names.1 <;> simp [hn])
  unfold cut_envs at he ⊢
  cases ha : cut_names names.1 s with
  | none => simp [ha] at he
  | some a =>
    cases hb : cut_names names.2 s with
    | none => simp [ha,hb] at he
    | some b =>
      rw [cut_names_agree h1 ha,cut_names_agree h2 hb]
      simpa only [ha,hb] using he

theorem cut_env_agree {β : Type} {names : wordLang.cutsets} {s t : HOL.num_map β} {x}
    (hr : agree (sptree.union names.1 names.2) s t)
    (he : cut_env names s = some x) : cut_env names t = some x := by
  unfold cut_env at he ⊢
  cases h : cut_envs names s with
  | none => simp [h] at he
  | some p => rw [cut_envs_agree hr h]; simpa only [h] using he

theorem agree_union_LN {β : Type} {names : HOL.num_set} {s t : HOL.num_map β} (hr : agree names s t) :
    agree (sptree.union names HOL.LN) s t := agree_mono hr (fun n hn => by
  rw [Aux.lookup_union] at hn
  cases h : sptree.lookup n names with
  | none => rw [h] at hn; simp [Aux.lookup_LN] at hn
  | some _ => rfl)

theorem sim_loop {α C F : Type} {body body' : wordLang.prog} {names exits li : HOL.num_set} {ni : snames}
    {lt : cuts} (live nlive) (hb : Sim α C F body body' names [] ((names,exits) :: lt) li ni) :
    Sim α C F (.Loop names body exits) (.Loop names body' exits) live nlive lt names [] := by
  have main : ∀ k (st : state α C F) t ts res rst, st.clock = k → agree names st.locals t →
      st.store = ts → evaluate (.Loop names body exits,st) = (res,rst) → res ≠ some .Error →
      ∃ t' ts', evaluate (.Loop names body' exits,{st with locals := t, store := ts}) =
        (res,{rst with locals := t', store := ts'}) ∧ dead_post live nlive lt res rst t' ts' := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro st t ts res rst hk ha hs h he
      subst hs
      rw [evaluate] at h
      split at h
      next => cases h; exact absurd rfl he
      next env henv =>
        dsimp only at h
        generalize h1 : evaluate (body,{st with locals := env}) = e at h
        obtain ⟨r,u⟩ := e
        have hcut := cut_env_agree (names := (names,HOL.LN)) (agree_union_LN ha) henv
        have hrn : r ≠ some .Error := by
          intro hh
          subst r
          simp [fix_clock,cont_loop,exit_loop] at h
          exact he h.1.symm
        obtain ⟨t1,ts1,h2,hpost⟩ := hb {st with locals := env} env st.store r u (agree_refl _ _) (srel_refl _ _) h1 hrn
        have hst : u.store = ts1 := by
          cases r with
          | none => exact srel_nil hpost.2
          | some r => cases r <;> first | exact hpost.1 | exact hpost.2
        subst hst
        rw [evaluate]
        simp only [hcut]
        dsimp only at h2
        rw [h2]
        simp only [fix_clock] at h ⊢
        split at h
        next hc =>
          rw [if_pos hc]
          have hag : agree names u.locals t1 := by
            cases r with
            | none => exact hpost.1
            | some r =>
              cases r <;> try exact hc.elim
              have hz := hc
              simp only [cont_loop] at hz
              subst hz
              simpa [oEL] using hpost.2
          split at h
          next hz =>
            cases h
            rw [if_pos hz]
            exact ⟨HOL.LN,HOL.FEMPTY,by simp [flush_state],by simp [dead_post,flush_state]⟩
          next hz =>
            rw [if_neg hz]
            exact ih (min st.clock u.clock - 1) (by omega)
              (dec_clock {u with clock := min st.clock u.clock, termdep := st.termdep})
              t1 u.store res rst rfl hag rfl h he
        next hc =>
          rw [if_neg hc]
          split at h
          next hbr =>
            rw [if_pos hbr]
            subst hbr
            have hag : agree exits u.locals t1 := by simpa [oEL] using hpost.2
            unfold cut_state at h ⊢
            cases hx : cut_env (exits,HOL.LN) u.locals with
            | none => simp only [hx,Option.map_none] at h; cases h; exact absurd rfl he
            | some x =>
              simp only [hx,Option.map_some] at h
              cases h
              simp only [cut_env_agree (names := (exits,HOL.LN)) (agree_union_LN hag) hx,Option.map_some]
              exact ⟨x,u.store,rfl,agree_refl _ _,srel_refl _ _⟩
          next hbr =>
            rw [if_neg hbr]
            cases h
            refine ⟨t1,u.store,rfl,?_⟩
            cases r with
            | none => exact (hc trivial).elim
            | some r =>
              cases r with
              | Break n =>
                cases n with
                | zero => exact absurd rfl hbr
                | succ n => exact ⟨rfl,by simpa [oEL] using hpost.2⟩
              | Continue n =>
                cases n with
                | zero => exact (hc rfl).elim
                | succ n => exact ⟨rfl,by simpa [oEL] using hpost.2⟩
              | _ => exact hpost
  intro st t ts res rst ha hs h he
  exact main st.clock st t ts res rst rfl ha (srel_nil hs) h he

end Aux.M12PartJ
