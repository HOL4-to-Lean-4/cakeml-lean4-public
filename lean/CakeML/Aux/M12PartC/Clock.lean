import CakeML.Aux.M12PartC.Rel

/-! Changing the clock, and monotonicity of the I/O events. -/

open Classical
noncomputable section
namespace Aux.M12PartC
open wordSem wordLang

/-- Add `a` to the clock and take `b` away. -/
def sh {α C F : Type} (a b : Nat) (s : state α C F) : state α C F :=
  {s with clock := s.clock + a - b}

theorem sh_zero {α C F : Type} (s : state α C F) : sh 0 0 s = s := rfl

theorem sh_dec {α C F : Type} (a b : Nat) (s : state α C F) (h0 : s.clock ≠ 0) (h : b ≤ s.clock - 1) :
    dec_clock (sh a b s) = sh a b (dec_clock s) := by
  have : s.clock + a - b - 1 = s.clock - 1 + a - b := by omega
  simp only [dec_clock, sh, this]

theorem sh_ne {α C F : Type} (a b : Nat) (s : state α C F) (h0 : s.clock ≠ 0) (h : b ≤ s.clock - 1) :
    (sh a b s).clock ≠ 0 := by
  show s.clock + a - b ≠ 0
  omega

theorem get_vars_sh {α C F : Type} (a b : Nat) (s : state α C F) (xs : List Nat) :
    get_vars xs (sh a b s) = get_vars xs s := get_vars_congr2 _ _ _ rfl

theorem pop_env_sh {α C F : Type} (a b : Nat) (s : state α C F) :
    pop_env (sh a b s) = (pop_env s).map (sh a b) := by
  unfold pop_env
  simp only [show (sh a b s).stack = s.stack from rfl]
  split <;> rfl

theorem callSt_sh {α C F : Type} (a b : Nat) (args : List (word_loc α)) (ss : Option Nat)
    (envs : HOL.num_map (word_loc α) × HOL.num_map (word_loc α))
    (h : Option (Nat × prog × Nat × Nat)) (s : state α C F) (h0 : s.clock ≠ 0) (hb : b ≤ s.clock - 1) :
    callSt args ss envs h (sh a b s) = sh a b (callSt args ss envs h s) := by
  unfold callSt
  rw [sh_dec a b s h0 hb]
  rfl

/-- The property proved by induction in `ev_shift`. -/
def shOK {α C F : Type} (p : prog) (s : state α C F) : Prop :=
  ∀ a b, b ≤ (evaluate (p,s)).2.clock → ((evaluate (p,s)).1 = some .TimeOut → a = 0) →
    evaluate (p, sh a b s) = ((evaluate (p,s)).1, sh a b (evaluate (p,s)).2)

theorem callRet_sh {α C F : Type} (ns : List Nat)
    (envs : HOL.num_map (word_loc α) × HOL.num_map (word_loc α)) (rh : prog) (l1 l2 : Nat)
    (handler : Option (Nat × prog × Nat × Nat)) (r : Option (result α) × state α C F)
    (h : ∀ q (t : state α C F), t.termdep = r.2.termdep → t.clock ≤ r.2.clock → shOK q t)
    (a b : Nat) (hb : b ≤ (callRet ns envs rh l1 l2 handler r).2.clock)
    (ha : (callRet ns envs rh l1 l2 handler r).1 = some .TimeOut → a = 0) :
    callRet ns envs rh l1 l2 handler (r.1, sh a b r.2) =
      ((callRet ns envs rh l1 l2 handler r).1, sh a b (callRet ns envs rh l1 l2 handler r).2) := by
  obtain ⟨r, t⟩ := r
  rcases r with _ | r
  · rfl
  · cases r with
    | Result v ys =>
      simp only [callRet, pop_env_sh] at hb ha ⊢
      by_cases h1 : v ≠ .Loc l1 l2 ∨ ys.length ≠ ns.length
      · simp only [if_pos h1]
      · simp only [if_neg h1] at hb ha ⊢
        cases hp : pop_env t with
        | none => rfl
        | some s1 =>
          simp only [hp, Option.map_some] at hb ha ⊢
          obtain ⟨c1, c2⟩ := pop_env_clock hp
          have hl : (sh a b s1).locals = s1.locals := rfl
          rw [hl]
          by_cases h2 : sptree.domain s1.locals = HOL.UNION (sptree.domain envs.1) (sptree.domain envs.2)
          · simp only [if_pos h2] at hb ha ⊢
            exact h rh (set_vars ns ys s1) c2 (Nat.le_of_eq c1) a b hb ha
          · simp only [if_neg h2]
    | Exception v w =>
      rcases handler with _ | ⟨n, hh, l1', l2'⟩
      · rfl
      · simp only [callRet] at hb ha ⊢
        by_cases h1 : v ≠ .Loc l1' l2'
        · simp only [if_pos h1]
        · simp only [if_neg h1] at hb ha ⊢
          have hl : (sh a b t).locals = t.locals := rfl
          rw [hl]
          by_cases h2 : sptree.domain t.locals = HOL.UNION (sptree.domain envs.1) (sptree.domain envs.2)
          · simp only [if_pos h2] at hb ha ⊢
            exact h hh (set_var n w t) rfl (Nat.le_refl _) a b hb ha
          · simp only [if_neg h2]
    | _ => rfl

theorem ev_shift {α C F : Type} (p : prog) (s : state α C F) : shOK p s := by
  induction p, s using ev_ind with
  | leaf p s h =>
    intro a b _ _
    refine (leaf_form p _ h).trans ?_
    rw [leaf_form p s h]
    rfl
  | tick s =>
    intro a b hb ha
    simp only [evaluate] at hb ha ⊢
    by_cases h0 : s.clock = 0
    · simp only [if_pos h0] at hb ha ⊢
      have ha := ha trivial
      have hb : b ≤ s.clock := by rw [(flush_clock True s).1] at hb; exact hb
      have hb : b = 0 := by omega
      subst ha; subst hb
      simp only [sh_zero, if_pos h0]
    · simp only [if_neg h0] at hb ha ⊢
      have hb : b ≤ s.clock - 1 := hb
      rw [if_neg (sh_ne a b s h0 hb), sh_dec a b s h0 hb]
  | locv r l s =>
    intro a b _ _
    simp only [evaluate, show (sh a b s).code = s.code from rfl]
    split <;> rfl
  | install p1 p2 p3 p4 p5 names s =>
    intro a b _ _
    refine (install_form _ _ _ _ _ _ _).trans ?_
    rw [install_form _ _ _ _ _ _ s]
    rfl
  | ptreq d v1 v2 t f s =>
    intro a b _ _
    simp only [evaluate, show ∀ x, get_var x (sh a b s) = get_var x s from fun _ => rfl,
      show (sh a b s).ptr_eq_oracle = s.ptr_eq_oracle from rfl,
      show (sh a b s).ptr_eq_rel = s.ptr_eq_rel from rfl,
      show (sh a b s).memory = s.memory from rfl,
      show (sh a b s).mdomain = s.mdomain from rfl, show (sh a b s).store = s.store from rfl]
    repeat' split
    all_goals rfl
  | mt p s ih =>
    intro a b _ _
    have e : ({sh a b s with clock := MustTerminate_limit α, termdep := (sh a b s).termdep - 1} : state α C F)
      = {s with clock := MustTerminate_limit α, termdep := s.termdep - 1} := rfl
    rw [ev_MT, ev_MT, e]
    show (if s.termdep = 0 then _ else _) = _
    split
    · rfl
    · split <;> rfl
  | seq p q s ih1 ih2 =>
    intro a b hb ha
    have ck := evaluate_ck p s
    rw [ev_Seq] at hb ha ⊢
    rw [ev_Seq p q s]
    by_cases h1 : (evaluate (p,s)).1 = none
    · simp only [if_pos h1] at hb ha ⊢
      have ck2 := evaluate_ck q (evaluate (p,s)).2
      have e := ih1 a b (Nat.le_trans hb ck2.1) (by rw [h1]; intro h; cases h)
      rw [e]
      simp only [if_pos h1]
      exact ih2 _ ck.2 ck.1 a b hb ha
    · simp only [if_neg h1] at hb ha ⊢
      have e := ih1 a b hb ha
      rw [e]
      simp only [if_neg h1]
  | ite c r ri p q s ih1 ih2 =>
    intro a b hb ha
    rw [ev_If] at hb ha ⊢
    rw [ev_If c r ri p q s]
    have e1 : get_var r (sh a b s) = get_var r s := rfl
    have e2 : get_var_imm ri (sh a b s) = get_var_imm ri s := by cases ri <;> rfl
    rw [e1, e2]
    split
    · rename_i x y hx hy
      simp only [hx, hy] at hb ha
      split
      · rename_i w hw
        simp only [hw] at hb ha
        by_cases hh : w
        · simp only [if_pos hh] at hb ha ⊢
          exact ih1 a b hb ha
        · simp only [if_neg hh] at hb ha ⊢
          exact ih2 a b hb ha
      · rfl
    · rfl
  | loop names body exits s ih1 ih2 =>
    intro a b hb ha
    rw [ev_Loop] at hb ha ⊢
    rw [ev_Loop _ _ _ s]
    rw [show (sh a b s).locals = s.locals from rfl]
    cases hc : cut_env (names,HOL.LN) s.locals with
    | none => rfl
    | some env =>
      simp only [hc] at hb ha ⊢
      rw [show ({sh a b s with locals := env} : state α C F) = sh a b {s with locals := env} from rfl]
      have ck := evaluate_ck body {s with locals := env}
      have ihb := ih1 env a b
      revert ihb
      generalize evaluate (body, sh a b {s with locals := env}) = r'
      generalize evaluate (body, {s with locals := env}) = r at hb ha ck
      obtain ⟨r, t⟩ := r
      intro ihb
      have ck1 : t.clock ≤ s.clock := ck.1
      have ck2 : t.termdep = s.termdep := ck.2
      simp only at hb ha ihb ⊢
      by_cases h1 : cont_loop r
      · simp only [if_pos h1] at hb ha ⊢
        have hr : r ≠ some .TimeOut := by rintro rfl; exact h1.elim
        by_cases h2 : t.clock = 0
        · simp only [if_pos h2] at hb ha ⊢
          have ha := ha trivial
          have hb : b ≤ t.clock := by rw [(flush_clock True t).1] at hb; exact hb
          have hb' : b = 0 := by omega
          subst ha; subst hb'
          rw [ihb (by omega) (fun h => (hr h).elim)]
          simp only [if_pos h1, sh_zero, if_pos h2]
        · simp only [if_neg h2] at hb ha ⊢
          have ck3 := (evaluate_ck (.Loop names body exits) (dec_clock t)).1
          have hb2 : b ≤ t.clock - 1 := Nat.le_trans hb ck3
          rw [ihb (by omega) (fun h => (hr h).elim)]
          simp only [if_pos h1, if_neg (sh_ne a b t h2 hb2), sh_dec a b t h2 hb2]
          exact ih2 _ (dec_clock t) ck2 (by show t.clock - 1 < s.clock; omega) a b hb ha
      · simp only [if_neg h1] at hb ha ⊢
        by_cases h2 : r = some (.Break 0)
        · subst h2
          have hb2 : b ≤ t.clock := by
            simp only [if_true] at hb
            unfold cut_state at hb
            cases hc2 : cut_env (exits,HOL.LN) t.locals with
            | none => rw [hc2] at hb; exact hb
            | some e => rw [hc2] at hb; exact hb
          rw [ihb hb2 (fun h => by cases h)]
          simp only [if_neg h1, if_true]
          unfold cut_state
          rw [show (sh a b t).locals = t.locals from rfl]
          cases cut_env (exits,HOL.LN) t.locals <;> rfl
        · simp only [if_neg h2] at hb ha ⊢
          rw [ihb hb (fun h => by subst h; exact ha rfl)]
          simp only [if_neg h1, if_neg h2]
  | call ret dest args handler s ih =>
    intro a b hb ha
    rcases ret with _ | ⟨ns, names, rh, l1, l2⟩
    · rw [ev_Call_none] at hb ha ⊢
      rw [ev_Call_none _ _ _ s]
      rw [get_vars_sh, show (sh a b s).code = s.code from rfl,
        show (sh a b s).stack_size = s.stack_size from rfl]
      cases h1 : get_vars args s with
      | none => rfl
      | some xs =>
        simp only [h1] at hb ha ⊢
        by_cases h2 : bad_dest_args dest args
        · simp only [if_pos h2]
        · simp only [if_neg h2] at hb ha ⊢
          cases h3 : find_code dest xs s.code s.stack_size with
          | none => rfl
          | some q =>
            obtain ⟨args1, callee, ss⟩ := q
            simp only [h3] at hb ha ⊢
            by_cases h4 : handler = none
            · simp only [if_pos h4] at hb ha ⊢
              by_cases h5 : s.clock = 0
              · simp only [if_pos h5] at hb ha ⊢
                have ha := ha trivial
                have hb : b ≤ s.clock := by rw [(flush_clock True s).1] at hb; exact hb
                have hb : b = 0 := by omega
                subst ha; subst hb
                simp only [sh_zero, if_pos h5]
              · simp only [if_neg h5] at hb ha ⊢
                have ck := evaluate_ck callee (call_env args1 ss (dec_clock s))
                have ck1 : (evaluate (callee,call_env args1 ss (dec_clock s))).2.clock ≤ s.clock - 1 := ck.1
                have hbr : b ≤ (evaluate (callee,call_env args1 ss (dec_clock s))).2.clock := by
                  revert hb; split <;> exact id
                have hb2 := Nat.le_trans hbr ck1
                rw [if_neg (sh_ne a b s h5 hb2), sh_dec a b s h5 hb2]
                rw [show call_env args1 ss (sh a b (dec_clock s)) = sh a b (call_env args1 ss (dec_clock s)) from rfl]
                have har : (evaluate (callee,call_env args1 ss (dec_clock s))).1 = some .TimeOut → a = 0 := by
                  intro h
                  apply ha
                  rw [h]
                  simp only [bad_fun_return, if_false]
                  exact h
                rw [ih callee (call_env args1 ss (dec_clock s)) rfl
                  (by show s.clock - 1 < s.clock; omega) a b hbr har]
                split <;> rfl
            · simp only [if_neg h4]
    · rw [ev_Call_some] at hb ha ⊢
      rw [ev_Call_some _ _ _ _ _ _ _ _ s]
      rw [get_vars_sh, show (sh a b s).code = s.code from rfl,
        show (sh a b s).stack_size = s.stack_size from rfl, show (sh a b s).locals = s.locals from rfl]
      cases h1 : get_vars args s with
      | none => rfl
      | some xs =>
        simp only [h1] at hb ha ⊢
        by_cases h2 : bad_dest_args dest args
        · simp only [if_pos h2]
        · simp only [if_neg h2] at hb ha ⊢
          cases h3 : find_code dest (.Loc l1 l2 :: xs) s.code s.stack_size with
          | none => rfl
          | some q =>
            obtain ⟨args1, callee, ss⟩ := q
            simp only [h3] at hb ha ⊢
            by_cases h4 : sptree.domain names.1 = HOL.EMPTY ∨ ¬ HOL.ALL_DISTINCT ns
            · simp only [if_pos h4]
            · simp only [if_neg h4] at hb ha ⊢
              cases h6 : cut_envs names s.locals with
              | none => rfl
              | some envs =>
                simp only [h6] at hb ha ⊢
                by_cases h5 : s.clock = 0
                · simp only [if_pos h5] at hb ha ⊢
                  have ha := ha trivial
                  have hb : b ≤ s.clock := by rw [(flush_clock True _).1] at hb; exact hb
                  have hb : b = 0 := by omega
                  subst ha; subst hb
                  simp only [sh_zero, if_pos h5]
                · simp only [if_neg h5] at hb ha ⊢
                  have ck := evaluate_ck callee (callSt args1 ss envs handler s)
                  have ck1 : (evaluate (callee,callSt args1 ss envs handler s)).2.clock ≤ s.clock - 1 := ck.1
                  have ck2 : (evaluate (callee,callSt args1 ss envs handler s)).2.termdep = s.termdep := ck.2
                  have hbr : b ≤ (evaluate (callee,callSt args1 ss envs handler s)).2.clock :=
                    Nat.le_trans hb (callRet_ck ns envs rh l1 l2 handler _
                      (fun q t _ _ => evaluate_ck q t)).1
                  have hb2 := Nat.le_trans hbr ck1
                  have har : (evaluate (callee,callSt args1 ss envs handler s)).1 = some .TimeOut → a = 0 := by
                    intro h
                    apply ha
                    revert h
                    generalize evaluate (callee,callSt args1 ss envs handler s) = r
                    obtain ⟨r, t⟩ := r
                    intro h
                    simp only at h
                    subst h
                    rfl
                  rw [if_neg (sh_ne a b s h5 hb2), callSt_sh a b _ _ _ _ s h5 hb2]
                  rw [ih callee (callSt args1 ss envs handler s) rfl
                    (by show s.clock - 1 < s.clock; omega) a b hbr har]
                  exact callRet_sh ns envs rh l1 l2 handler _
                    (fun q t e1 e2 => ih q t (e1.trans ck2) (by omega)) a b hb ha

/-! ### I/O events -/

theorem call_FFI_mono {F : Type} (st : ffi.ffi_state F) (n : ffi.ffiname) (c b : List HOL.word8)
    (st' : ffi.ffi_state F) (b' : List HOL.word8) (h : ffi.call_FFI st n c b = .FFI_return st' b') :
    st.io_events <+: st'.io_events := by
  unfold ffi.call_FFI at h
  split at h
  · split at h
    · split at h
      · cases h; exact List.prefix_append _ _
      · cases h
    · cases h
  · cases h; exact List.prefix_refl _

/-- I/O events only grow. -/
def ioR {α C F : Type} (s t : state α C F) : Prop := s.ffi.io_events <+: t.ffi.io_events

theorem ioR_set_var {α C F : Type} (n : ffi.ffiname) (c b : List HOL.word8) (P : Prop)
    (v : Nat) (s : state α C F) :
    ioR s (sh_mem_set_var (if P then some (ffi.call_FFI s.ffi n c b) else none) v s
      : Option (result α) × state α C F).2 := by
  split
  · cases h : ffi.call_FFI s.ffi n c b with
    | FFI_return st b' => exact call_FFI_mono _ _ _ _ _ _ h
    | FFI_final o => simp only [sh_mem_set_var, flush_true]; exact List.prefix_refl _
  · exact List.prefix_refl _

theorem ev_io {α C F : Type} (p : prog) (s : state α C F) : ioR s (evaluate (p,s)).2 := by
  refine ev_rel' (R := ioR) (fun _ => List.prefix_refl _) (fun _ _ _ h1 h2 => List.IsPrefix.trans h1 h2)
    ?_ ?_ ?_ ?_ (fun _ _ => List.prefix_refl _) (fun _ _ _ => List.prefix_refl _)
    (fun _ _ _ => List.prefix_refl _) (fun _ _ _ _ _ => List.prefix_refl _) ?_ ?_ p s
  · intro p s h
    revert s
    revert p
    apply leaf_cases
    · intro p h s; rw [quiet_form p s h]; exact List.prefix_refl _
    · intro n names s
      simp only [evaluate]
      split
      · unfold ioR; rw [(alloc_keep _ _ s).1]; exact List.prefix_refl _
      · exact List.prefix_refl _
    · intro n s
      simp only [evaluate]
      split
      · exact List.prefix_refl _
      · unfold jump_exc
        split
        · rename_i h
          split at h
          · split at h
            · cases h; exact List.prefix_refl _
            · cases h
          · cases h
        · exact List.prefix_refl _
    · intro n ms s
      simp only [evaluate, flush_false]
      split <;> exact List.prefix_refl _
    · intro i a b c d n s
      simp only [evaluate, flush_true]
      split
      · split
        · exact List.prefix_refl _
        · split
          · split
            · exact List.prefix_refl _
            · rename_i h; exact call_FFI_mono _ _ _ _ _ _ h
          · exact List.prefix_refl _
      · exact List.prefix_refl _
    · intro op v e s
      simp only [evaluate]
      split
      · cases op with
        | Load => exact ioR_set_var _ _ _ _ _ _
        | Load8 => exact ioR_set_var _ _ _ _ _ _
        | Load16 => exact ioR_set_var _ _ _ _ _ _
        | Load32 => exact ioR_set_var _ _ _ _ _ _
        | Store =>
          simp only [share_inst, sh_mem_store, flush_true]
          split
          · split
            · split
              · exact List.prefix_refl _
              · rename_i h; exact call_FFI_mono _ _ _ _ _ _ h
            · exact List.prefix_refl _
          · exact List.prefix_refl _
        | Store8 =>
          simp only [share_inst, sh_mem_store_byte, flush_true]
          split
          · split
            · split
              · exact List.prefix_refl _
              · rename_i h; exact call_FFI_mono _ _ _ _ _ _ h
            · exact List.prefix_refl _
          · exact List.prefix_refl _
        | Store16 =>
          simp only [share_inst, sh_mem_store16, flush_true]
          split
          · split
            · split
              · exact List.prefix_refl _
              · rename_i h; exact call_FFI_mono _ _ _ _ _ _ h
            · exact List.prefix_refl _
          · exact List.prefix_refl _
        | Store32 =>
          simp only [share_inst, sh_mem_store32, flush_true]
          split
          · split
            · split
              · exact List.prefix_refl _
              · rename_i h; exact call_FFI_mono _ _ _ _ _ _ h
            · exact List.prefix_refl _
          · exact List.prefix_refl _
      · exact List.prefix_refl _
  · intro a b c d e n s
    simp only [evaluate]
    repeat' split
    all_goals exact List.prefix_refl _
  · intro a b c d e s
    simp only [evaluate]
    repeat' split
    all_goals exact List.prefix_refl _
  · intro s; rw [flush_true]; exact List.prefix_refl _
  · intro s t h; unfold ioR; rw [(pop_env_keep h).1]; exact List.prefix_refl _
  · intro s args ss envs h; rw [flush_true]; exact List.prefix_refl _

theorem callRet_io {α C F : Type} (ns : List Nat)
    (envs : HOL.num_map (word_loc α) × HOL.num_map (word_loc α)) (rh : prog) (l1 l2 : Nat)
    (handler : Option (Nat × prog × Nat × Nat)) (r : Option (result α) × state α C F) :
    ioR r.2 (callRet ns envs rh l1 l2 handler r).2 := by
  obtain ⟨r, t⟩ := r
  rcases r with _ | r
  · exact List.prefix_refl _
  · cases r with
    | Result v ys =>
      simp only [callRet]
      split
      · exact List.prefix_refl _
      · split
        · exact List.prefix_refl _
        · rename_i s1 h1
          have e : t.ffi = s1.ffi := (pop_env_keep h1).1.symm
          split
          · unfold ioR; rw [e]; exact ev_io rh (set_vars ns ys s1)
          · unfold ioR; rw [e]; exact List.prefix_refl _
    | Exception v w =>
      simp only [callRet]
      split
      · exact List.prefix_refl _
      · split
        · exact List.prefix_refl _
        · split
          · exact ev_io _ (set_var _ w t)
          · exact List.prefix_refl _
    | _ => exact List.prefix_refl _

theorem ev_shift_io {α C F : Type} (p : prog) (s : state α C F) :
    ∀ k, ioR (evaluate (p,s)).2 (evaluate (p,sh k 0 s)).2 := by
  have easy : ∀ (p : prog) (s : state α C F) k, (evaluate (p,s)).1 ≠ some .TimeOut →
      ioR (evaluate (p,s)).2 (evaluate (p,sh k 0 s)).2 := by
    intro p s k h
    rw [ev_shift p s k 0 (Nat.zero_le _) (fun h' => (h h').elim)]
    exact List.prefix_refl _
  have gen : ∀ (p : prog) (s : state α C F) k, s.ffi = (evaluate (p,s)).2.ffi →
      ioR (evaluate (p,s)).2 (evaluate (p,sh k 0 s)).2 := by
    intro p s k h
    unfold ioR
    rw [← h]
    exact ev_io p (sh k 0 s)
  induction p, s using ev_ind with
  | leaf p s h =>
    intro k
    rw [leaf_form p s h, leaf_form p (sh k 0 s) h]
    exact List.prefix_refl _
  | tick s =>
    intro k; apply gen; simp only [evaluate, flush_true]; split <;> rfl
  | locv r l s =>
    intro k; apply gen; simp only [evaluate]; split <;> rfl
  | install a b c d e n s =>
    intro k; apply gen; simp only [evaluate]; repeat' split
    all_goals rfl
  | ptreq a b c d e s =>
    intro k; apply gen; simp only [evaluate]; repeat' split
    all_goals rfl
  | mt p s ih =>
    intro k
    apply easy
    rw [ev_MT]
    split
    · intro h; cases h
    · split
      · intro h; cases h
      · rename_i h; exact h
  | seq p q s ih1 ih2 =>
    intro k
    have ck := evaluate_ck p s
    have hseq : ∀ s : state α C F, ioR (evaluate (p,s)).2 (evaluate (.Seq p q,s)).2 := by
      intro s; rw [ev_Seq]; split
      · exact ev_io _ _
      · exact List.prefix_refl _
    by_cases h1 : (evaluate (p,s)).1 = none
    · have e := ev_shift p s k 0 (Nat.zero_le _) (by rw [h1]; intro h; cases h)
      rw [ev_Seq, ev_Seq p q (sh k 0 s), e]
      simp only [if_pos h1]
      exact ih2 _ ck.2 ck.1 k
    · have := List.IsPrefix.trans (ih1 k) (hseq (sh k 0 s))
      rw [ev_Seq p q s, if_neg h1]
      exact this
  | ite c r ri p q s ih1 ih2 =>
    intro k
    rw [ev_If, ev_If c r ri p q (sh k 0 s)]
    have e1 : get_var r (sh k 0 s) = get_var r s := rfl
    have e2 : get_var_imm ri (sh k 0 s) = get_var_imm ri s := by cases ri <;> rfl
    rw [e1, e2]
    split
    · split
      · split
        · exact ih1 k
        · exact ih2 k
      · exact List.prefix_refl _
    · exact List.prefix_refl _
  | loop names body exits s ih1 ih2 =>
    intro k
    have hloop : ∀ (s : state α C F) env, cut_env (names,HOL.LN) s.locals = some env →
        ioR (evaluate (body,{s with locals := env})).2 (evaluate (.Loop names body exits,s)).2 := by
      intro s env he
      rw [ev_Loop]
      simp only [he]
      split
      · split
        · rw [flush_true]; exact List.prefix_refl _
        · exact ev_io _ (dec_clock _)
      · split
        · unfold cut_state
          cases cut_env (exits,HOL.LN) (evaluate (body,{s with locals := env})).2.locals <;>
            exact List.prefix_refl _
        · exact List.prefix_refl _
    cases hc : cut_env (names,HOL.LN) s.locals with
    | none =>
      apply easy
      rw [ev_Loop, hc]
      intro h; cases h
    | some env =>
      by_cases hall : (evaluate (.Loop names body exits,s)).1 = some .TimeOut
      · have ck := evaluate_ck body {s with locals := env}
        have h1 := List.IsPrefix.trans (ih1 env k) (hloop (sh k 0 s) env hc)
        by_cases hr : (evaluate (body,{s with locals := env})).1 = some .TimeOut
        · rw [ev_Loop _ _ _ s, hc]
          simp only [hr, cont_loop, if_false, exit_loop]
          rw [if_neg (by intro h; cases h)]
          exact h1
        · by_cases hcl : cont_loop (evaluate (body,{s with locals := env})).1
          · by_cases h0 : (evaluate (body,{s with locals := env})).2.clock = 0
            · rw [ev_Loop _ _ _ s, hc]
              simp only [if_pos hcl, if_pos h0, flush_true]
              exact h1
            · have e := ev_shift body {s with locals := env} k 0 (Nat.zero_le _) (fun h => (hr h).elim)
              rw [ev_Loop _ _ _ s, ev_Loop _ _ _ (sh k 0 s)]
              rw [show (sh k 0 s).locals = s.locals from rfl, hc]
              simp only
              rw [show ({sh k 0 s with locals := env} : state α C F) = sh k 0 {s with locals := env} from rfl, e]
              simp only [if_pos hcl, if_neg h0,
                if_neg (sh_ne k 0 (evaluate (body,{s with locals := env})).2 h0 (Nat.zero_le _)),
                sh_dec k 0 (evaluate (body,{s with locals := env})).2 h0 (Nat.zero_le _)]
              have ck1 : (evaluate (body,{s with locals := env})).2.clock ≤ s.clock := ck.1
              exact ih2 _ (dec_clock (evaluate (body,{s with locals := env})).2) ck.2
                (by show (evaluate (body,{s with locals := env})).2.clock - 1 < s.clock; omega) k
          · exfalso
            rw [ev_Loop, hc] at hall
            simp only [if_neg hcl] at hall
            split at hall
            · split at hall <;> cases hall
            · revert hall hr
              generalize (evaluate (body,{s with locals := env})).1 = r
              intro h1 h2
              rcases r with _ | r
              · cases h2
              · cases r <;> simp_all [exit_loop]
      · exact easy _ _ k hall
  | call ret dest args handler s ih =>
    intro k
    rcases ret with _ | ⟨ns, names, rh, l1, l2⟩
    · rw [ev_Call_none, ev_Call_none _ _ _ (sh k 0 s)]
      rw [get_vars_sh, show (sh k 0 s).code = s.code from rfl,
        show (sh k 0 s).stack_size = s.stack_size from rfl]
      split
      · exact List.prefix_refl _
      · split
        · exact List.prefix_refl _
        · split
          · exact List.prefix_refl _
          · rename_i args1 callee ss _
            split
            · have hio : ∀ t : state α C F, ioR t
                  (if bad_fun_return (evaluate (callee,call_env args1 ss (dec_clock t))).1
                    then (some .Error,(evaluate (callee,call_env args1 ss (dec_clock t))).2)
                    else evaluate (callee,call_env args1 ss (dec_clock t))).2 := by
                intro t
                split <;> exact ev_io callee (call_env args1 ss (dec_clock t))
              by_cases h0 : s.clock = 0
              · simp only [if_pos h0, flush_true]
                split
                · exact List.prefix_refl _
                · exact hio (sh k 0 s)
              · rw [if_neg h0, if_neg (sh_ne k 0 s h0 (Nat.zero_le _)), sh_dec k 0 s h0 (Nat.zero_le _)]
                have := ih callee (call_env args1 ss (dec_clock s)) rfl
                  (by show s.clock - 1 < s.clock; omega) k
                split <;> split <;> exact this
            · exact List.prefix_refl _
    · rw [ev_Call_some, ev_Call_some _ _ _ _ _ _ _ _ (sh k 0 s)]
      rw [get_vars_sh, show (sh k 0 s).code = s.code from rfl,
        show (sh k 0 s).stack_size = s.stack_size from rfl, show (sh k 0 s).locals = s.locals from rfl]
      split
      · exact List.prefix_refl _
      · split
        · exact List.prefix_refl _
        · split
          · exact List.prefix_refl _
          · rename_i args1 callee ss _
            split
            · exact List.prefix_refl _
            · split
              · exact List.prefix_refl _
              · rename_i envs _
                by_cases h0 : s.clock = 0
                · simp only [if_pos h0, flush_true]
                  split
                  · exact List.prefix_refl _
                  · exact List.IsPrefix.trans (ev_io callee (callSt args1 ss envs handler (sh k 0 s)))
                      (callRet_io _ _ _ _ _ _ _)
                · rw [if_neg h0, if_neg (sh_ne k 0 s h0 (Nat.zero_le _)),
                    callSt_sh k 0 _ _ _ _ s h0 (Nat.zero_le _)]
                  have i1 := ih callee (callSt args1 ss envs handler s) rfl
                    (by show s.clock - 1 < s.clock; omega) k
                  have ck := evaluate_ck callee (callSt args1 ss envs handler s)
                  have ck1 : (evaluate (callee,callSt args1 ss envs handler s)).2.clock ≤ s.clock - 1 := ck.1
                  have ck2 : (evaluate (callee,callSt args1 ss envs handler s)).2.termdep = s.termdep := ck.2
                  by_cases hr : (evaluate (callee,callSt args1 ss envs handler s)).1 = some .TimeOut
                  · have := List.IsPrefix.trans i1 (callRet_io ns envs rh l1 l2 handler
                      (evaluate (callee,sh k 0 (callSt args1 ss envs handler s))))
                    revert hr this
                    generalize evaluate (callee,callSt args1 ss envs handler s) = r
                    obtain ⟨r, t⟩ := r
                    intro hr this
                    simp only at hr
                    subst hr
                    exact this
                  · rw [ev_shift callee (callSt args1 ss envs handler s) k 0 (Nat.zero_le _) (fun h => (hr h).elim)]
                    revert ck1 ck2
                    generalize evaluate (callee,callSt args1 ss envs handler s) = r
                    obtain ⟨r, t⟩ := r
                    intro ck1 ck2
                    simp only at ck1 ck2 ⊢
                    rcases r with _ | r
                    · exact List.prefix_refl _
                    · cases r with
                      | Result v ys =>
                        simp only [callRet, pop_env_sh]
                        split
                        · exact List.prefix_refl _
                        · cases hp : pop_env t with
                          | none => exact List.prefix_refl _
                          | some s1 =>
                            obtain ⟨c1, c2⟩ := pop_env_clock hp
                            simp only [Option.map_some, show (sh k 0 s1).locals = s1.locals from rfl]
                            split
                            · exact ih rh (set_vars ns ys s1) (c2.trans ck2)
                                (by show s1.clock < s.clock; omega) k
                            · exact List.prefix_refl _
                      | Exception v w =>
                        simp only [callRet, show (sh k 0 t).locals = t.locals from rfl]
                        split
                        · exact List.prefix_refl _
                        · split
                          · exact List.prefix_refl _
                          · split
                            · exact ih _ (set_var _ w t) ck2
                                (by show t.clock < s.clock; omega) k
                            · exact List.prefix_refl _
                      | _ => exact List.prefix_refl _

end Aux.M12PartC
