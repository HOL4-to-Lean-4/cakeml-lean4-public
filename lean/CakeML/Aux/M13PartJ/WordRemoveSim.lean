import CakeML.Compiler.Backend.WordRemove
import CakeML.Compiler.Backend.Semantics.WordProps

/-! Simulation for `remove_must_terminate`. -/

open Classical
noncomputable section
namespace Aux.M13PartJ
open wordSem wordLang word_remove Aux.M12PartC

/-! ### Structural facts about `sptree.map` -/

theorem map_insert {α β : Type} (f : α → β) (k : Nat) (a : α) (t : HOL.spt α) :
    sptree.map f (sptree.insert k a t) = sptree.insert k (f a) (sptree.map f t) := by
  induction k using Nat.strongRecOn generalizing t with
  | _ k ih =>
    rcases Aux.key_cases k with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [Aux.insert_zero, Aux.insert_zero]
      cases t <;> simp only [sptree.map]
    · have ih := ih m (by omega)
      rw [Aux.insert_odd, Aux.insert_odd]
      cases t <;> simp only [sptree.map, ih]
    · have ih := ih m (by omega)
      rw [Aux.insert_even, Aux.insert_even]
      cases t <;> simp only [sptree.map, ih]

theorem map_fromAList {α β : Type} (f : α → β) (l : List (Nat × α)) :
    sptree.map f (sptree.fromAList l) = sptree.fromAList (l.map (fun p => (p.1, f p.2))) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨k, a⟩ := p
    simp only [sptree.fromAList, List.map_cons, map_insert, ih]

theorem map_union {α β : Type} (f : α → β) (s t : HOL.spt α) :
    sptree.map f (sptree.union s t) = sptree.union (sptree.map f s) (sptree.map f t) := by
  induction s generalizing t with
  | LN => simp only [sptree.union, sptree.map]
  | LS a => cases t <;> simp only [sptree.union, sptree.map]
  | BN s1 s2 h1 h2 => cases t <;> simp only [sptree.union, sptree.map, h1, h2]
  | BS s1 a s2 h1 h2 => cases t <;> simp only [sptree.union, sptree.map, h1, h2]

theorem domain_map {α β : Type} (f : α → β) (t : HOL.spt α) :
    sptree.domain (sptree.map f t) = sptree.domain t := by
  induction t with
  | LN => rfl
  | LS a => rfl
  | BN s1 s2 h1 h2 => simp only [sptree.domain, sptree.map, h1, h2]
  | BS s1 a s2 h1 h2 => simp only [sptree.domain, sptree.map, h1, h2]

/-! ### The simulation -/

abbrev rmC (p : Nat × prog × backend_common.metadata) : Nat × prog × backend_common.metadata :=
  (p.1, remove_must_terminate p.2.1, p.2.2)

abbrev rmO (p : Nat × Nat × prog × backend_common.metadata) :
    Nat × Nat × prog × backend_common.metadata :=
  (p.1, p.2.1, remove_must_terminate p.2.2.1, p.2.2.2)

/-- The state transformation, the same as `word_removeProof.compile_state`. -/
def rmS {α C F : Type} (clk : Nat)
    (c : C → List (Nat × Nat × prog × backend_common.metadata) →
      Option (List HOL.word8 × List (HOL.word α) × C))
    (s : state α C F) : state α C F :=
  { s with
    clock := s.clock + clk
    termdep := 0
    code := sptree.map rmC s.code
    compile_oracle := fun n => ((s.compile_oracle n).1, (s.compile_oracle n).2.map rmO)
    compile := c }

variable {α C F : Type}
  {c : C → List (Nat × Nat × prog × backend_common.metadata) →
      Option (List HOL.word8 × List (HOL.word α) × C)}

theorem find_code_rm (d : Option Nat) (l : List (word_loc α))
    (t : HOL.num_map (Nat × prog × backend_common.metadata)) (lsz : HOL.num_map Nat) :
    find_code d l (sptree.map rmC t) lsz =
      (find_code d l t lsz).map (fun p => (p.1, remove_must_terminate p.2.1, p.2.2)) := by
  cases d with
  | some p =>
    simp only [find_code, Aux.lookup_map]
    cases h : sptree.lookup p t with
    | none => rfl
    | some v => simp only [Option.map_some]; split <;> rfl
  | none =>
    simp only [find_code]
    split
    · rfl
    · split
      · simp only [Aux.lookup_map]
        rename_i loc _
        cases h : sptree.lookup loc t with
        | none => rfl
        | some v => simp only [Option.map_some]; split <;> rfl
      · rfl

theorem rmS_get_vars (clk : Nat) (s : state α C F) (xs : List Nat) :
    get_vars xs (rmS clk c s) = get_vars xs s := get_vars_congr2 _ _ _ rfl

theorem rmS_pop_env (clk : Nat) (s : state α C F) :
    pop_env (rmS clk c s) = (pop_env s).map (rmS clk c) := by
  unfold pop_env
  simp only [show (rmS clk c s).stack = s.stack from rfl]
  split <;> rfl

theorem rmS_dec (clk : Nat) (s : state α C F) (h : s.clock ≠ 0) :
    dec_clock (rmS clk c s) = rmS clk c (dec_clock s) := by
  have : s.clock + clk - 1 = s.clock - 1 + clk := by omega
  simp only [dec_clock, rmS, this]

theorem rmS_add {p : prog} {clk : Nat} {s s' : state α C F} {r : Option (result α)}
    (h : evaluate (p, rmS clk c s) = (r, rmS 0 c s')) (hr : r ≠ some .TimeOut) (x : Nat) :
    evaluate (p, rmS (clk + x) c s) = (r, rmS x c s') := by
  have e := ev_shift p (rmS clk c s) x 0 (Nat.zero_le _) (by rw [h]; intro ht; exact (hr ht).elim)
  rw [h] at e
  have e1 : sh x 0 (rmS clk c s) = rmS (clk + x) c s := by
    simp only [sh, rmS, Nat.add_assoc, Nat.sub_zero]
  have e2 : sh x 0 (rmS 0 c s') = rmS x c s' := by
    simp only [sh, rmS, Nat.add_zero, Nat.sub_zero]
  rw [e1, e2] at e
  exact e

/-- The property proved by induction. -/
def rmP (c : C → List (Nat × Nat × prog × backend_common.metadata) →
      Option (List HOL.word8 × List (HOL.word α) × C)) (p : prog) (s : state α C F) : Prop :=
  s.compile = (fun cfg => c cfg ∘ List.map rmO) → (evaluate (p,s)).1 ≠ some .Error →
    ∃ clk, evaluate (remove_must_terminate p, rmS clk c s) =
      ((evaluate (p,s)).1, rmS 0 c (evaluate (p,s)).2)

theorem rm_callRet (ns : List Nat)
    (envs : HOL.num_map (word_loc α) × HOL.num_map (word_loc α)) (rh : prog) (l1 l2 : Nat)
    (handler : Option (Nat × prog × Nat × Nat)) (r : Option (result α)) (t : state α C F)
    (h : ∀ q (u : state α C F), u.termdep = t.termdep → u.clock ≤ t.clock → rmP c q u)
    (hc : t.compile = (fun cfg => c cfg ∘ List.map rmO))
    (hn : (callRet ns envs rh l1 l2 handler (r,t)).1 ≠ some .Error) :
    ∃ clk, callRet ns envs (remove_must_terminate rh) l1 l2
        (handler.map (fun (v, p, l1, l2) => (v, remove_must_terminate p, l1, l2))) (r, rmS clk c t) =
      ((callRet ns envs rh l1 l2 handler (r,t)).1, rmS 0 c (callRet ns envs rh l1 l2 handler (r,t)).2) := by
  rcases r with _ | r
  · exact ⟨0, rfl⟩
  · cases r with
    | Result v ys =>
      simp only [callRet, rmS_pop_env] at hn ⊢
      by_cases h1 : v ≠ .Loc l1 l2 ∨ ys.length ≠ ns.length
      · simp only [if_pos h1] at hn; exact (hn rfl).elim
      · simp only [if_neg h1] at hn ⊢
        cases hp : pop_env t with
        | none => simp only [hp] at hn; exact (hn rfl).elim
        | some s1 =>
          simp only [hp, Option.map_some] at hn ⊢
          obtain ⟨c1, c2⟩ := pop_env_clock hp
          have c3 : s1.compile = t.compile := by
            unfold pop_env at hp
            split at hp
            · cases hp; rfl
            · cases hp; rfl
            · cases hp
          by_cases h2 : sptree.domain s1.locals = HOL.UNION (sptree.domain envs.1) (sptree.domain envs.2)
          · simp only [if_pos h2] at hn ⊢
            obtain ⟨clk, e⟩ := h rh (set_vars ns ys s1) c2 (Nat.le_of_eq c1) (c3.trans hc) hn
            refine ⟨clk, ?_⟩
            simp only [show (rmS clk c s1).locals = s1.locals from rfl, if_pos h2]
            exact e
          · simp only [if_neg h2] at hn; exact (hn rfl).elim
    | Exception v w =>
      rcases handler with _ | ⟨n, hh, l1', l2'⟩
      · exact ⟨0, rfl⟩
      · simp only [callRet, Option.map_some] at hn ⊢
        by_cases h1 : v ≠ .Loc l1' l2'
        · simp only [if_pos h1] at hn; exact (hn rfl).elim
        · simp only [if_neg h1] at hn ⊢
          by_cases h2 : sptree.domain t.locals = HOL.UNION (sptree.domain envs.1) (sptree.domain envs.2)
          · simp only [if_pos h2] at hn ⊢
            obtain ⟨clk, e⟩ := h hh (set_var n w t) rfl (Nat.le_refl _) hc hn
            refine ⟨clk, ?_⟩
            simp only [show (rmS clk c t).locals = t.locals from rfl, if_pos h2]
            exact e
          · simp only [if_neg h2] at hn; exact (hn rfl).elim
    | _ => exact ⟨0, rfl⟩

theorem rm_correct (p : prog) (s : state α C F) : rmP c p s := by
  induction p, s using ev_ind with
  | leaf p s h =>
    intro _ _
    refine ⟨0, ?_⟩
    have e : remove_must_terminate p = p := by
      rw [remove_must_terminate_pmatch]
      cases p <;> first | rfl | exact h.elim
    rw [e, leaf_form p s h]
    refine (leaf_form p _ h).trans ?_
    rfl
  | tick s =>
    intro _ _
    refine ⟨0, ?_⟩
    rw [remove_must_terminate_pmatch]
    simp only [evaluate, flush_true, show (rmS 0 c s).clock = s.clock from rfl]
    split
    · rfl
    · rename_i h; rw [rmS_dec 0 s h]
  | locv r l s =>
    intro _ _
    refine ⟨0, ?_⟩
    rw [remove_must_terminate_pmatch]
    simp only [evaluate, show (rmS 0 c s).code = sptree.map rmC s.code from rfl, domain_map]
    split <;> rfl
  | install p1 p2 p3 p4 p5 names s =>
    intro hc hn
    refine ⟨0, ?_⟩
    rw [remove_must_terminate_pmatch]
    simp only [evaluate, hc] at hn ⊢
    simp only [show ∀ x, get_var x (rmS 0 c s) = get_var x s from fun _ => rfl,
      show (rmS 0 c s).locals = s.locals from rfl, show (rmS 0 c s).memory = s.memory from rfl,
      show (rmS 0 c s).mdomain = s.mdomain from rfl, show (rmS 0 c s).be = s.be from rfl,
      show (rmS 0 c s).code_buffer = s.code_buffer from rfl,
      show (rmS 0 c s).data_buffer = s.data_buffer from rfl,
      show (rmS 0 c s).compile_oracle 0 = ((s.compile_oracle 0).1, (s.compile_oracle 0).2.map rmO) from rfl,
      show (rmS 0 c s).compile = c from rfl]
    revert hn
    cases cut_env names s.locals with
    | none => intro hn; exact (hn rfl).elim
    | some env =>
    dsimp only
    generalize (code_buffer_install (get_var p1 s) (get_var p2 s) (get_var p3 s)
      (mem_load_byte_aux s.memory s.mdomain s.be) s.code_buffer : Option (_ × buffer α (Fin 8))) = cbi
    rcases cbi with _ | ⟨bytes, cb⟩
    · intro hn; exact (hn rfl).elim
    dsimp only
    rcases get_var p4 s with _ | (x | x)
    · intro hn; exact (hn rfl).elim
    · rcases get_var p5 s with _ | (y | y)
      · intro hn; exact (hn rfl).elim
      · dsimp only
        generalize (buffer_flush s.data_buffer x y : Option (_ × buffer α α)) = bf
        rcases bf with _ | ⟨data, db⟩
        · intro hn; exact (hn rfl).elim
        dsimp only [Function.comp_apply]
        rcases c (s.compile_oracle 0).1 ((s.compile_oracle 0).2.map rmO) with _ | ⟨b', d', c'⟩
        · intro hn; exact (hn rfl).elim
        · rcases h : (s.compile_oracle 0).2 with _ | ⟨⟨k, k'⟩, ps⟩
          · intro hn; exact (hn rfl).elim
          · dsimp only [List.map_cons]
            have eo : misc.shift_seq 1 (rmS 0 c s).compile_oracle =
              fun n => ((misc.shift_seq 1 s.compile_oracle n).1,
                (misc.shift_seq 1 s.compile_oracle n).2.map rmO) := rfl
            rw [eo]
            dsimp only
            by_cases hh : bytes = b' ∧ data = d' ∧ (misc.shift_seq 1 s.compile_oracle 0).1 = c'
            · intro _
              rw [if_pos hh, if_pos hh]
              have ec : sptree.map rmC (sptree.union s.code (sptree.fromAList ((k,k')::ps))) =
                  sptree.union (sptree.map rmC s.code) (sptree.fromAList (rmO (k,k') :: ps.map rmO)) := by
                rw [map_union, map_fromAList]; rfl
              simp only [rmS, ec]
            · intro hn; rw [if_neg hh] at hn; exact (hn rfl).elim
      · intro hn; exact (hn rfl).elim
    · intro hn; exact (hn rfl).elim
  | ptreq d v1 v2 t f s =>
    intro _ _
    refine ⟨0, ?_⟩
    rw [remove_must_terminate_pmatch]
    simp only [evaluate, show ∀ x, get_var x (rmS 0 c s) = get_var x s from fun _ => rfl,
      show (rmS 0 c s).ptr_eq_oracle = s.ptr_eq_oracle from rfl,
      show (rmS 0 c s).ptr_eq_rel = s.ptr_eq_rel from rfl,
      show (rmS 0 c s).memory = s.memory from rfl,
      show (rmS 0 c s).mdomain = s.mdomain from rfl, show (rmS 0 c s).store = s.store from rfl]
    repeat' split
    all_goals rfl
  | mt p s ih =>
    intro hc hn
    rw [remove_must_terminate_pmatch]
    rw [ev_MT] at hn ⊢
    by_cases h0 : s.termdep = 0
    · simp only [if_pos h0] at hn; exact (hn rfl).elim
    · simp only [if_neg h0] at hn ⊢
      have ih := ih h0 hc
      revert ih hn
      generalize hs1 : ({s with clock := MustTerminate_limit α, termdep := s.termdep - 1} : state α C F) = s1
      generalize evaluate (p, s1) = q
      obtain ⟨r, t⟩ := q
      intro hn ih
      by_cases ht : r = some .TimeOut
      · subst ht; simp only [if_true] at hn; exact (hn rfl).elim
      · simp only [if_neg ht] at hn ⊢
        obtain ⟨clk, e⟩ := ih hn
        simp only at e
        refine ⟨MustTerminate_limit α + clk - t.clock, ?_⟩
        have ck := (evaluate_ck (remove_must_terminate p) (rmS clk c s1)).1
        rw [e] at ck
        have ck' : t.clock ≤ MustTerminate_limit α + clk := by
          have : t.clock + 0 ≤ s1.clock + clk := ck
          rw [← hs1] at this
          exact this
        have e2 := ev_shift (remove_must_terminate p) (rmS clk c s1) s.clock t.clock
          (by rw [e]; exact Nat.le_refl _) (by rw [e]; intro h; exact (ht h).elim)
        rw [e] at e2
        have a1 : sh s.clock t.clock (rmS clk c s1) =
            rmS (MustTerminate_limit α + clk - t.clock) c s := by
          rw [← hs1]
          have : MustTerminate_limit α + clk + s.clock - t.clock =
              s.clock + (MustTerminate_limit α + clk - t.clock) := by omega
          simp only [sh, rmS, this]
        have a2 : sh s.clock t.clock (rmS 0 c t) =
            rmS 0 c {t with clock := s.clock, termdep := s.termdep} := by
          have : t.clock + 0 + s.clock - t.clock = s.clock + 0 := by omega
          simp only [sh, rmS, this]
        rw [a1, a2] at e2
        exact e2
  | seq p q s ih1 ih2 =>
    intro hc hn
    have ck := evaluate_ck p s
    have hc2 := (ev_cR p s).2.2.2.2.2.2.1.symm.trans hc
    rw [remove_must_terminate_pmatch]
    simp only
    rw [ev_Seq] at hn
    by_cases h1 : (evaluate (p,s)).1 = none
    · simp only [if_pos h1] at hn
      obtain ⟨k1, e1⟩ := ih1 hc (by rw [h1]; intro h; cases h)
      obtain ⟨k2, e2⟩ := ih2 _ ck.2 ck.1 hc2 hn
      refine ⟨k1 + k2, ?_⟩
      have e1' := rmS_add e1 (by rw [h1]; intro h; cases h) k2
      rw [ev_Seq, ev_Seq p q s, if_pos h1, e1', if_pos h1]
      exact e2
    · simp only [if_neg h1] at hn
      obtain ⟨k1, e1⟩ := ih1 hc hn
      refine ⟨k1, ?_⟩
      rw [ev_Seq, ev_Seq p q s, if_neg h1, e1, if_neg h1]
  | ite cm r ri p q s ih1 ih2 =>
    intro hc hn
    rw [remove_must_terminate_pmatch]
    simp only
    rw [ev_If] at hn
    simp only [ev_If]
    have e1 : ∀ clk, get_var r (rmS clk c s) = get_var r s := fun _ => rfl
    have e2 : ∀ clk, get_var_imm ri (rmS clk c s) = get_var_imm ri s := by intro _; cases ri <;> rfl
    simp only [e1, e2]
    cases hx : get_var r s with
    | none => simp only [hx] at hn; exact (hn rfl).elim
    | some x =>
      cases hy : get_var_imm ri s with
      | none => simp only [hx, hy] at hn; exact (hn rfl).elim
      | some y =>
        simp only [hx, hy] at hn ⊢
        cases hw : word_cmp cm x y with
        | none => simp only [hw] at hn; exact (hn rfl).elim
        | some w =>
          simp only [hw] at hn ⊢
          by_cases hh : w
          · simp only [if_pos hh] at hn ⊢
            exact ih1 hc hn
          · simp only [if_neg hh] at hn ⊢
            exact ih2 hc hn
  | loop names body exits s ih1 ih2 =>
    intro hc hn
    have hself : remove_must_terminate (.Loop names body exits) =
      .Loop names (remove_must_terminate body) exits := by rw [remove_must_terminate_pmatch]
    rw [hself]
    rw [ev_Loop] at hn
    simp only [ev_Loop _ _ _ s]
    cases hcut : cut_env (names,HOL.LN) s.locals with
    | none => simp only [hcut] at hn; exact (hn rfl).elim
    | some env =>
      simp only [hcut] at hn ⊢
      have ck := evaluate_ck body {s with locals := env}
      have hc2 := (ev_cR body {s with locals := env}).2.2.2.2.2.2.1.symm.trans hc
      have ihb := ih1 env hc
      have step : ∀ clk, evaluate (.Loop names (remove_must_terminate body) exits, rmS clk c s) = _ :=
        fun clk => ev_Loop _ _ _ (rmS clk c s)
      simp only [show ∀ clk, (rmS clk c s).locals = s.locals from fun _ => rfl, hcut] at step
      have ex : ∀ clk, ({rmS clk c s with locals := env} : state α C F) = rmS clk c {s with locals := env} :=
        fun _ => rfl
      simp only [ex] at step
      revert ihb
      generalize evaluate (body, {s with locals := env}) = r at hn ck hc2
      obtain ⟨r, t⟩ := r
      intro ihb
      have ck1 : t.clock ≤ s.clock := ck.1
      have ck2 : t.termdep = s.termdep := ck.2
      simp only at hn ihb hc2 ⊢
      have hne : r ≠ some .Error := by
        rintro rfl
        simp only [cont_loop, if_false] at hn
        rw [if_neg (by intro h; cases h)] at hn
        exact hn rfl
      obtain ⟨k1, e1⟩ := ihb hne
      by_cases h1 : cont_loop r
      · simp only [if_pos h1] at hn ⊢
        have hr : r ≠ some .TimeOut := by rintro rfl; exact h1.elim
        by_cases h2 : t.clock = 0
        · refine ⟨k1, ?_⟩
          rw [step, e1]
          simp only [if_pos h1, if_pos h2, show (rmS 0 c t).clock = t.clock from rfl, flush_true]
          rfl
        · simp only [if_neg h2] at hn ⊢
          obtain ⟨k2, e2⟩ := ih2 _ (dec_clock t) ck2 (by show t.clock - 1 < s.clock; omega) hc2 hn
          refine ⟨k1 + k2, ?_⟩
          rw [step, rmS_add e1 hr k2]
          have h3 : (rmS k2 c t).clock ≠ 0 := by show t.clock + k2 ≠ 0; omega
          simp only [if_pos h1, if_neg h3, rmS_dec k2 t h2]
          rw [← hself]
          exact e2
      · simp only [if_neg h1] at hn ⊢
        refine ⟨k1, ?_⟩
        rw [step, e1]
        simp only [if_neg h1]
        by_cases h2 : r = some (.Break 0)
        · simp only [if_pos h2]
          unfold cut_state
          rw [show (rmS 0 c t).locals = t.locals from rfl]
          cases cut_env (exits,HOL.LN) t.locals <;> rfl
        · simp only [if_neg h2]
  | call ret dest args handler s ih =>
    intro hc hn
    rw [remove_must_terminate_pmatch]
    rcases ret with _ | ⟨ns, names, rh, l1, l2⟩
    · rw [ev_Call_none] at hn
      simp only [Option.map_none, ev_Call_none]
      simp only [rmS_get_vars, show ∀ clk, (rmS clk c s).code = sptree.map rmC s.code from fun _ => rfl,
        show ∀ clk, (rmS clk c s).stack_size = s.stack_size from fun _ => rfl, find_code_rm]
      cases h1 : get_vars args s with
      | none => simp only [h1] at hn; exact (hn rfl).elim
      | some xs =>
        simp only [h1] at hn ⊢
        by_cases h2 : bad_dest_args dest args
        · simp only [if_pos h2] at hn; exact (hn rfl).elim
        · simp only [if_neg h2] at hn ⊢
          cases h3 : find_code dest xs s.code s.stack_size with
          | none => simp only [h3] at hn; exact (hn rfl).elim
          | some q =>
            obtain ⟨args1, callee, ss⟩ := q
            simp only [h3, Option.map_some] at hn ⊢
            by_cases h4 : handler = none
            · subst h4
              simp only [if_true, Option.map_none] at hn ⊢
              by_cases h5 : s.clock = 0
              · refine ⟨0, ?_⟩
                simp only [if_pos h5, show (rmS 0 c s).clock = s.clock from rfl, flush_true]
                rfl
              · simp only [if_neg h5] at hn ⊢
                have hb : ¬ bad_fun_return (evaluate (callee,call_env args1 ss (dec_clock s))).1 := by
                  intro hb; simp only [if_pos hb] at hn; exact hn rfl
                simp only [if_neg hb] at hn ⊢
                obtain ⟨k, e⟩ := ih callee (call_env args1 ss (dec_clock s)) rfl
                  (by show s.clock - 1 < s.clock; omega) hc hn
                refine ⟨k, ?_⟩
                have h6 : (rmS k c s).clock ≠ 0 := by show s.clock + k ≠ 0; omega
                simp only [if_neg h6, rmS_dec k s h5]
                rw [show call_env args1 ss (rmS k c (dec_clock s)) = rmS k c (call_env args1 ss (dec_clock s)) from rfl, e]
                simp only [if_neg hb]
            · simp only [if_neg h4] at hn; exact (hn rfl).elim
    · rw [ev_Call_some] at hn
      simp only [Option.map_some, ev_Call_some]
      simp only [rmS_get_vars, show ∀ clk, (rmS clk c s).code = sptree.map rmC s.code from fun _ => rfl,
        show ∀ clk, (rmS clk c s).stack_size = s.stack_size from fun _ => rfl, find_code_rm,
        show ∀ clk, (rmS clk c s).locals = s.locals from fun _ => rfl]
      cases h1 : get_vars args s with
      | none => simp only [h1] at hn; exact (hn rfl).elim
      | some xs =>
        simp only [h1] at hn ⊢
        by_cases h2 : bad_dest_args dest args
        · simp only [if_pos h2] at hn; exact (hn rfl).elim
        · simp only [if_neg h2] at hn ⊢
          cases h3 : find_code dest (.Loc l1 l2 :: xs) s.code s.stack_size with
          | none => simp only [h3] at hn; exact (hn rfl).elim
          | some q =>
            obtain ⟨args1, callee, ss⟩ := q
            simp only [h3, Option.map_some] at hn ⊢
            by_cases h4 : sptree.domain names.1 = HOL.EMPTY ∨ ¬ HOL.ALL_DISTINCT ns
            · simp only [if_pos h4] at hn; exact (hn rfl).elim
            · simp only [if_neg h4] at hn ⊢
              cases h6 : cut_envs names s.locals with
              | none => simp only [h6] at hn; exact (hn rfl).elim
              | some envs =>
                simp only [h6] at hn ⊢
                have hpush : ∀ (u : state α C F), push_env envs (handler.map
                    (fun (v, p, l1, l2) => (v, remove_must_terminate p, l1, l2))) u = push_env envs handler u := by
                  intro u; rcases handler with _ | ⟨a1, a2, a3, a4⟩ <;> rfl
                by_cases h5 : s.clock = 0
                · refine ⟨0, ?_⟩
                  simp only [if_pos h5, show (rmS 0 c s).clock = s.clock from rfl, flush_true, hpush]
                  rfl
                · simp only [if_neg h5] at hn ⊢
                  have hst : ∀ k, callSt args1 ss envs (handler.map
                    (fun (v, p, l1, l2) => (v, remove_must_terminate p, l1, l2))) (rmS k c s) =
                      rmS k c (callSt args1 ss envs handler s) := by
                    intro k
                    unfold callSt
                    rw [hpush, rmS_dec k s h5]
                    rfl
                  have ck := evaluate_ck callee (callSt args1 ss envs handler s)
                  have hc2 := (ev_cR callee (callSt args1 ss envs handler s)).2.2.2.2.2.2.1.symm.trans hc
                  have ih0 := ih callee (callSt args1 ss envs handler s) rfl
                    (by show s.clock - 1 < s.clock; omega) hc
                  revert ih0
                  generalize evaluate (callee, callSt args1 ss envs handler s) = r at hn ck hc2
                  obtain ⟨r, t⟩ := r
                  intro ih0
                  have ck1 : t.clock ≤ s.clock - 1 := ck.1
                  have ck2 : t.termdep = s.termdep := ck.2
                  have hne : r ≠ some .Error := by rintro rfl; exact hn rfl
                  obtain ⟨k1, e1⟩ := ih0 hne
                  obtain ⟨k2, e2⟩ := rm_callRet ns envs rh l1 l2 handler r t
                    (fun q u a1 a2 => ih q u (a1.trans ck2) (by omega)) hc2 hn
                  have h7 : ∀ k, (rmS k c s).clock ≠ 0 := by intro k; show s.clock + k ≠ 0; omega
                  by_cases ht : r = some .TimeOut
                  · refine ⟨k1, ?_⟩
                    simp only [if_neg (h7 _), hst]
                    rw [e1, ht]
                    rfl
                  · refine ⟨k1 + k2, ?_⟩
                    simp only [if_neg (h7 _), hst]
                    rw [rmS_add e1 ht k2]
                    exact e2

end Aux.M13PartJ
