import CakeML.Aux.M12PartC.Basic

/-! Leaf form, clock bounds, unfolding equations and an induction principle for `wordSem.evaluate`. -/

open Classical
noncomputable section
namespace Aux.M12PartC
open wordSem wordLang

/-- Programs whose evaluation neither recurses nor touches the constant part of the state. -/
def isLeaf : prog → Prop
  | .Skip | .Alloc .. | .StoreConsts .. | .Move .. | .Inst .. | .Assign .. | .Get .. | .Set ..
  | .OpCurrHeap .. | .Store .. | .Return .. | .Raise .. | .Break .. | .Continue ..
  | .DataBufferWrite .. | .FFI .. | .ShareInst .. => True
  | _ => False

theorem leaf_form {α C F : Type} (p : prog) (s : state α C F) (h : isLeaf p) :
    evaluate (p,s) = ((evaluate (p,lfN s)).1, lfB s (evaluate (p,lfN s)).2) := by
  cases p with
  | MustTerminate | Call | Seq | If | Loop | Tick | LocValue | Install | PtrEq => exact h.elim
  | Skip => simp only [evaluate]; rfl
  | Break => simp only [evaluate]; rfl
  | Continue => simp only [evaluate]; rfl
  | Alloc n names =>
    simp only [evaluate, get_var_lfN]
    split
    · exact alloc_form _ _ _
    · rfl
  | StoreConsts t1 t2 a o ws =>
    simp only [evaluate, get_var_lfN, show (lfN s).mdomain = s.mdomain from rfl]
    split
    · split <;> rfl
    · rfl
  | Move n ms =>
    simp only [evaluate, get_vars_lfN]
    split
    · split <;> rfl
    · rfl
  | Inst i =>
    simp only [evaluate]
    have h1 : inst i (lfN s) = (inst i (instN s)).map (instB (lfN s)) := inst_form i (lfN s)
    rw [inst_form i s, h1]
    cases inst i (instN s) <;> rfl
  | Assign => simp only [evaluate, word_exp_lfN]; split <;> rfl
  | Get v n =>
    simp only [evaluate, show get_store n (lfN s) = get_store n s from rfl]; split <;> rfl
  | Set =>
    simp only [evaluate, word_exp_lfN]
    split
    · rfl
    · split <;> rfl
  | Store e v =>
    simp only [evaluate, word_exp_lfN, get_var_lfN]
    split
    · rename_i a w _ _
      simp only [mem_store, show (lfN s).mdomain = s.mdomain from rfl]
      by_cases hd : s.mdomain a
      · simp only [if_pos hd]; rfl
      · simp only [if_neg hd]; rfl
    · rfl
  | Raise n =>
    simp only [evaluate, get_var_lfN]
    split
    · rfl
    · rw [jump_exc_form]; cases jump_exc (lfN s) <;> rfl
  | Return =>
    simp only [evaluate, get_var_lfN, get_vars_lfN, flush_false]
    split <;> rfl
  | OpCurrHeap => simp only [evaluate, word_exp_lfN]; split <;> rfl
  | DataBufferWrite =>
    simp only [evaluate, get_var_lfN, show (lfN s).data_buffer = s.data_buffer from rfl]
    split
    · split <;> rfl
    · rfl
  | FFI =>
    simp only [evaluate, get_var_lfN, flush_true, show (lfN s).locals = s.locals from rfl,
      show (lfN s).memory = s.memory from rfl, show (lfN s).mdomain = s.mdomain from rfl,
      show (lfN s).be = s.be from rfl, show (lfN s).ffi = s.ffi from rfl]
    split
    · split
      · rfl
      · split
        · split <;> rfl
        · rfl
    · rfl
  | ShareInst =>
    simp only [evaluate, word_exp_lfN]
    split
    · exact share_inst_form _ _ _ _
    · rfl

/-! ### Clock -/

theorem pop_env_clock {α C F : Type} {s t : state α C F} (h : pop_env s = some t) :
    t.clock = s.clock ∧ t.termdep = s.termdep := by
  unfold pop_env at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

theorem flush_clock {α C F : Type} (b : Prop) (s : state α C F) :
    (flush_state b s).clock = s.clock ∧ (flush_state b s).termdep = s.termdep := by
  unfold flush_state; split <;> exact ⟨rfl, rfl⟩

theorem install_clock {α C F : Type} (a b c d e : Nat) (n : cutsets) (s : state α C F) :
    (evaluate (.Install a b c d e n, s)).2.clock = s.clock ∧
    (evaluate (.Install a b c d e n, s)).2.termdep = s.termdep := by
  simp only [evaluate]
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem ptreq_clock {α C F : Type} (a b c : Nat) (d e : Int) (s : state α C F) :
    (evaluate (.PtrEq a b c d e, s)).2.clock = s.clock ∧
    (evaluate (.PtrEq a b c d e, s)).2.termdep = s.termdep := by
  simp only [evaluate]
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem fix_clock_id {α C F G : Type} (s : state α C F) (r : G × state α C F)
    (h : r.2.clock ≤ s.clock ∧ r.2.termdep = s.termdep) : fix_clock s r = r := by
  obtain ⟨a, t⟩ := r
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  simp only [fix_clock, Nat.min_eq_right h1, ← h2]

/-- "clock does not increase and `termdep` is preserved" -/
def ckOK {α C F : Type} (s : state α C F) (r : Option (result α) × state α C F) : Prop :=
  r.2.clock ≤ s.clock ∧ r.2.termdep = s.termdep

theorem ckOK_trans {α C F : Type} {s t : state α C F} {r : Option (result α) × state α C F}
    (h1 : t.clock ≤ s.clock ∧ t.termdep = s.termdep) (h2 : ckOK t r) : ckOK s r :=
  ⟨Nat.le_trans h2.1 h1.1, h2.2.trans h1.2⟩

/-- Induction principle following the recursion of `evaluate`. -/
theorem ev_ind {α C F : Type} {P : prog → state α C F → Prop}
    (leaf : ∀ p s, isLeaf p → P p s)
    (tick : ∀ s, P .Tick s)
    (locv : ∀ r l s, P (.LocValue r l) s)
    (install : ∀ a b c d e n s, P (.Install a b c d e n) s)
    (ptreq : ∀ a b c d e s, P (.PtrEq a b c d e) s)
    (mt : ∀ p s, (s.termdep ≠ 0 →
      P p {s with clock := MustTerminate_limit α, termdep := s.termdep - 1}) → P (.MustTerminate p) s)
    (seq : ∀ p q s, P p s → (∀ s1, s1.termdep = s.termdep → s1.clock ≤ s.clock → P q s1) →
      P (.Seq p q) s)
    (ite : ∀ c r ri p q s, P p s → P q s → P (.If c r ri p q) s)
    (loop : ∀ names body exits s, (∀ env, P body {s with locals := env}) →
      (∀ q t, t.termdep = s.termdep → t.clock < s.clock → P q t) → P (.Loop names body exits) s)
    (call : ∀ ret dest args h s,
      (∀ q t, t.termdep = s.termdep → t.clock < s.clock → P q t) → P (.Call ret dest args h) s) :
    ∀ p s, P p s := by
  suffices H : ∀ (n m k : Nat) (p : prog) (s : state α C F), s.termdep = n → s.clock = m →
      sizeOf p = k → P p s from fun p s => H _ _ _ p s rfl rfl rfl
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro m
  induction m using Nat.strongRecOn with
  | _ m ihm =>
  intro k
  induction k using Nat.strongRecOn with
  | _ k ihk =>
  intro p s h1 h2 h3
  have small : ∀ q t, t.termdep = s.termdep → t.clock < s.clock → P q t := fun q t e1 e2 =>
    ihm t.clock (by omega) _ q t (by omega) rfl rfl
  have same : ∀ q t, sizeOf q < sizeOf p → t.termdep = s.termdep → t.clock ≤ s.clock → P q t := by
    intro q t e0 e1 e2
    rcases Nat.lt_or_ge t.clock s.clock with h | h
    · exact small q t e1 h
    · exact ihk (sizeOf q) (by omega) q t (by omega) (by omega) rfl
  cases p with
  | MustTerminate p =>
    apply mt; intro h
    exact ihn (s.termdep - 1) (by omega) _ _ p _ rfl rfl rfl
  | Call => exact call _ _ _ _ _ small
  | Seq p q =>
    exact seq _ _ _ (same _ _ (by simp only [prog.Seq.sizeOf_spec]; omega) rfl (Nat.le_refl _))
      (fun s1 e1 e2 => same _ _ (by simp only [prog.Seq.sizeOf_spec]; omega) e1 e2)
  | If c r ri p q =>
    exact ite _ _ _ _ _ _ (same _ _ (by simp only [prog.If.sizeOf_spec]; omega) rfl (Nat.le_refl _))
      (same _ _ (by simp only [prog.If.sizeOf_spec]; omega) rfl (Nat.le_refl _))
  | Loop names body exits =>
    exact loop _ _ _ _ (fun env => same _ _ (by simp only [prog.Loop.sizeOf_spec]; omega) rfl
      (Nat.le_refl _)) small
  | Tick => exact tick _
  | LocValue => exact locv _ _ _
  | Install => exact install _ _ _ _ _ _ _
  | PtrEq => exact ptreq _ _ _ _ _ _
  | _ => exact leaf _ _ trivial

/-- The part of a returning call after the callee has been evaluated. -/
def callRet {α C F : Type} (ns : List Nat)
    (envs : HOL.num_map (word_loc α) × HOL.num_map (word_loc α)) (ret_handler : prog) (l1 l2 : Nat)
    (handler : Option (Nat × prog × Nat × Nat)) (r : Option (result α) × state α C F) :
    Option (result α) × state α C F :=
  match r with
  | (some (.Result v ys),s2) =>
      if v ≠ .Loc l1 l2 ∨ ys.length ≠ ns.length then (some .Error,s2) else
      match pop_env s2 with
      | none => (some .Error,s2)
      | some s1 =>
          if sptree.domain s1.locals = HOL.UNION (sptree.domain envs.1) (sptree.domain envs.2) then
            evaluate (ret_handler,set_vars ns ys s1)
          else (some .Error,s1)
  | (some (.Exception v w),s2) =>
      match handler with
      | none => (some (.Exception v w),s2)
      | some (n,h,l1,l2) =>
          if v ≠ .Loc l1 l2 then (some .Error,s2) else
          if sptree.domain s2.locals = HOL.UNION (sptree.domain envs.1) (sptree.domain envs.2) then
            evaluate (h,set_var n w s2)
          else (some .Error,s2)
  | (none,s1) => (some .Error,s1)
  | (some (.Break _),s1) => (some .Error,s1)
  | (some (.Continue _),s1) => (some .Error,s1)
  | (some .TimeOut,s1) => (some .TimeOut,s1)
  | (some .NotEnoughSpace,s1) => (some .NotEnoughSpace,s1)
  | (some (.FinalFFI o),s1) => (some (.FinalFFI o),s1)
  | (some .Error,s1) => (some .Error,s1)

/-- The state in which the body of a returning call is run. -/
def callSt {α C F : Type} (args1 : List (word_loc α)) (ss : Option Nat)
    (envs : HOL.num_map (word_loc α) × HOL.num_map (word_loc α))
    (handler : Option (Nat × prog × Nat × Nat)) (s : state α C F) : state α C F :=
  call_env args1 ss (push_env envs handler (dec_clock s))

theorem ev_Call_none {α C F : Type} (dest : Option Nat) (args : List Nat)
    (handler : Option (Nat × prog × Nat × Nat)) (s : state α C F) :
    evaluate (.Call none dest args handler, s) =
      match get_vars args s with
      | none => (some .Error,s)
      | some xs =>
          if bad_dest_args dest args then (some .Error,s) else
          match find_code dest xs s.code s.stack_size with
          | none => (some .Error,s)
          | some (args1,callee,ss) =>
              if handler = none then
                if s.clock = 0 then (some .TimeOut,flush_state True s) else
                if bad_fun_return (evaluate (callee,call_env args1 ss (dec_clock s))).1
                then (some .Error,(evaluate (callee,call_env args1 ss (dec_clock s))).2)
                else evaluate (callee,call_env args1 ss (dec_clock s))
              else (some .Error,s) := by
  rw [evaluate]
  rfl

theorem ev_Call_some_raw {α C F : Type} (ns : List Nat) (names : cutsets) (ret_handler : prog)
    (l1 l2 : Nat) (dest : Option Nat) (args : List Nat)
    (handler : Option (Nat × prog × Nat × Nat)) (s : state α C F) :
    evaluate (.Call (some (ns,names,ret_handler,l1,l2)) dest args handler, s) =
      match get_vars args s with
      | none => (some .Error,s)
      | some xs =>
          if bad_dest_args dest args then (some .Error,s) else
          match find_code dest (.Loc l1 l2 :: xs) s.code s.stack_size with
          | none => (some .Error,s)
          | some (args1,callee,ss) =>
              if sptree.domain names.1 = HOL.EMPTY ∨ ¬ HOL.ALL_DISTINCT ns then (some .Error,s) else
              match cut_envs names s.locals with
              | none => (some .Error,s)
              | some envs =>
                  if s.clock = 0 then
                    (some .TimeOut,flush_state True {s with stack := [], stack_max := (call_env args1 ss (push_env envs handler s)).stack_max})
                  else
                    callRet ns envs ret_handler l1 l2 handler
                      (fix_clock (callSt args1 ss envs handler s)
                        (evaluate (callee,callSt args1 ss envs handler s))) := by
  rw [evaluate]
  simp only [add_ret_loc]
  cases get_vars args s with
  | none => rfl
  | some xs =>
  dsimp only
  split
  · rfl
  · cases find_code dest (.Loc l1 l2 :: xs) s.code s.stack_size with
    | none => rfl
    | some q =>
    obtain ⟨args1, callee, ss⟩ := q
    dsimp only
    split
    · rfl
    · cases cut_envs names s.locals with
      | none => rfl
      | some envs =>
      dsimp only
      split
      · rfl
      · show _ = callRet ns envs ret_handler l1 l2 handler
            (fix_clock (call_env args1 ss (push_env envs handler (dec_clock s)))
              (evaluate (callee,(call_env args1 ss (push_env envs handler (dec_clock s))))))
        generalize fix_clock (call_env args1 ss (push_env envs handler (dec_clock s)))
              (evaluate (callee,(call_env args1 ss (push_env envs handler (dec_clock s))))) = r
        obtain ⟨r, t⟩ := r
        rcases r with _ | r
        · rfl
        · cases r with
          | Result v ys =>
            simp only [callRet]
            split
            · rfl
            · split <;> rename_i h <;> simp only [h]
          | _ => rfl

theorem callSt_ck {α C F : Type} (args1 : List (word_loc α)) (ss : Option Nat)
    (envs : HOL.num_map (word_loc α) × HOL.num_map (word_loc α))
    (handler : Option (Nat × prog × Nat × Nat)) (s : state α C F) :
    (callSt args1 ss envs handler s).clock = s.clock - 1 ∧
    (callSt args1 ss envs handler s).termdep = s.termdep := ⟨rfl, rfl⟩

theorem callRet_ck {α C F : Type} (ns : List Nat)
    (envs : HOL.num_map (word_loc α) × HOL.num_map (word_loc α)) (ret_handler : prog) (l1 l2 : Nat)
    (handler : Option (Nat × prog × Nat × Nat)) (r : Option (result α) × state α C F)
    (h : ∀ q (t : state α C F), t.termdep = r.2.termdep → t.clock ≤ r.2.clock → ckOK t (evaluate (q,t))) :
    ckOK r.2 (callRet ns envs ret_handler l1 l2 handler r) := by
  obtain ⟨r, t⟩ := r
  have triv : ∀ x : Option (result α), ckOK t (x, t) := fun x => ⟨Nat.le_refl _, rfl⟩
  rcases r with _ | r
  · exact triv _
  · cases r with
    | Result v ys =>
      simp only [callRet]
      split
      · exact triv _
      · split
        · exact triv _
        · rename_i s1 h1
          obtain ⟨c1, c2⟩ := pop_env_clock h1
          split
          · exact ckOK_trans (t := set_vars ns ys s1) ⟨Nat.le_of_eq c1, c2⟩ (h _ _ c2 (Nat.le_of_eq c1))
          · exact ⟨Nat.le_of_eq c1, c2⟩
    | Exception v w =>
      simp only [callRet]
      split
      · exact triv _
      · split
        · exact triv _
        · split
          · exact ckOK_trans (t := set_var _ _ t) ⟨Nat.le_refl _, rfl⟩ (h _ _ rfl (Nat.le_refl _))
          · exact triv _
    | _ => exact triv _

theorem evaluate_ck {α C F : Type} (p : prog) (s : state α C F) : ckOK s (evaluate (p,s)) := by
  have triv : ∀ (s : state α C F) (x : Option (result α)), ckOK s (x, s) :=
    fun s x => ⟨Nat.le_refl _, rfl⟩
  induction p, s using ev_ind with
  | leaf p s h => rw [leaf_form p s h]; exact ⟨Nat.le_refl _, rfl⟩
  | tick s =>
    simp only [evaluate]; split
    · obtain ⟨h1, h2⟩ := flush_clock True s
      exact ⟨Nat.le_of_eq h1, h2⟩
    · exact ⟨Nat.sub_le _ _, rfl⟩
  | locv r l s => simp only [evaluate]; split <;> exact ⟨Nat.le_refl _, rfl⟩
  | install a b c d e n s =>
    obtain ⟨h1, h2⟩ := install_clock a b c d e n s
    exact ⟨Nat.le_of_eq h1, h2⟩
  | ptreq a b c d e s =>
    obtain ⟨h1, h2⟩ := ptreq_clock a b c d e s
    exact ⟨Nat.le_of_eq h1, h2⟩
  | mt p s ih =>
    simp only [evaluate]; split
    · exact triv _ _
    · split
      · exact triv _ _
      · exact ⟨Nat.le_refl _, rfl⟩
  | seq p q s ih1 ih2 =>
    rw [evaluate]
    simp only [fix_clock_id s _ ih1]
    split
    · exact ckOK_trans ih1 (ih2 _ ih1.2 ih1.1)
    · exact ih1
  | ite c r ri p q s ih1 ih2 =>
    simp only [evaluate]
    split
    · split
      · split
        · exact ih1
        · exact ih2
      · exact triv _ _
    · exact triv _ _
  | loop names body exits s ih1 ih2 =>
    rw [evaluate]
    split
    · exact triv _ _
    · rename_i env _
      have h := ih1 env
      simp only [fix_clock_id _ _ h]
      split
      · split
        · obtain ⟨h1, h2⟩ := flush_clock True (evaluate (body, {s with locals := env})).2
          exact ⟨Nat.le_trans (Nat.le_of_eq h1) h.1, h2.trans h.2⟩
        · rename_i hc
          have hlt : (dec_clock (evaluate (body, {s with locals := env})).2).clock < s.clock := by
            have := h.1
            show (evaluate (body, {s with locals := env})).2.clock - 1 < s.clock
            have h' : (evaluate (body, {s with locals := env})).2.clock ≤ s.clock := this
            omega
          exact ckOK_trans ⟨Nat.le_of_lt hlt, h.2⟩ (ih2 _ _ h.2 hlt)
      · split
        · split
          · exact h
          · rename_i s2 hs2
            unfold cut_state at hs2
            cases hc : cut_env (exits, HOL.LN) (evaluate (body, {s with locals := env})).2.locals with
            | none => rw [hc] at hs2; cases hs2
            | some e => rw [hc] at hs2; cases hs2; exact h
        · exact h
  | call ret dest args handler s ih =>
    rcases ret with _ | ⟨ns, names, rh, l1, l2⟩
    · rw [ev_Call_none]
      split
      · exact triv _ _
      · split
        · exact triv _ _
        · split
          · exact triv _ _
          · split
            · split
              · obtain ⟨h1, h2⟩ := flush_clock True s
                exact ⟨Nat.le_of_eq h1, h2⟩
              · rename_i args1 callee ss _ _ hc
                have hb := ih callee (call_env args1 ss (dec_clock s)) rfl
                  (by show s.clock - 1 < s.clock; omega)
                have hb' : ckOK s (evaluate (callee, call_env args1 ss (dec_clock s))) :=
                  ckOK_trans (t := call_env args1 ss (dec_clock s)) ⟨Nat.sub_le _ _, rfl⟩ hb
                split
                · exact hb'
                · exact hb'
            · exact triv _ _
    · rw [ev_Call_some_raw]
      split
      · exact triv _ _
      · split
        · exact triv _ _
        · split
          · exact triv _ _
          · split
            · exact triv _ _
            · split
              · exact triv _ _
              · split
                · obtain ⟨h1, h2⟩ := flush_clock True {s with stack := [], stack_max := _}
                  exact ⟨Nat.le_of_eq h1, h2⟩
                · rename_i args1 callee ss _ _ _ envs _ hc
                  have hb := ih callee (callSt args1 ss envs handler s) rfl
                    (by show s.clock - 1 < s.clock; omega)
                  rw [fix_clock_id _ _ hb]
                  have h1 : (evaluate (callee, callSt args1 ss envs handler s)).2.clock ≤ s.clock - 1 := hb.1
                  have h2 : (evaluate (callee, callSt args1 ss envs handler s)).2.termdep = s.termdep := hb.2
                  refine ckOK_trans ⟨by omega, h2⟩ (callRet_ck ns envs rh l1 l2 handler _ ?_)
                  intro q t e1 e2
                  exact ih q t (by omega) (by omega)

/-! ### Unfolding equations without `fix_clock` -/

theorem ev_Seq {α C F : Type} (p q : prog) (s : state α C F) :
    evaluate (.Seq p q, s) =
      if (evaluate (p,s)).1 = none then evaluate (q,(evaluate (p,s)).2) else evaluate (p,s) := by
  rw [evaluate]
  simp only [fix_clock_id s _ (evaluate_ck p s)]

theorem ev_Loop {α C F : Type} (names exits : HOL.num_set) (body : prog) (s : state α C F) :
    evaluate (.Loop names body exits, s) =
      match cut_env (names,HOL.LN) s.locals with
      | none => (some .Error,s)
      | some env =>
          if cont_loop (evaluate (body,{s with locals := env})).1 then
            if (evaluate (body,{s with locals := env})).2.clock = 0 then
              (some .TimeOut,flush_state True (evaluate (body,{s with locals := env})).2)
            else evaluate (.Loop names body exits,dec_clock (evaluate (body,{s with locals := env})).2)
          else if (evaluate (body,{s with locals := env})).1 = some (.Break 0) then
            match cut_state (exits,HOL.LN) (evaluate (body,{s with locals := env})).2 with
            | none => (some .Error,(evaluate (body,{s with locals := env})).2)
            | some s2 => (none,s2)
          else (exit_loop (evaluate (body,{s with locals := env})).1,(evaluate (body,{s with locals := env})).2) := by
  rw [evaluate]
  cases cut_env (names,HOL.LN) s.locals with
  | none => rfl
  | some env =>
    simp only [fix_clock_id _ _ (evaluate_ck body {s with locals := env})]
    rfl

theorem ev_Call_some {α C F : Type} (ns : List Nat) (names : cutsets) (ret_handler : prog)
    (l1 l2 : Nat) (dest : Option Nat) (args : List Nat)
    (handler : Option (Nat × prog × Nat × Nat)) (s : state α C F) :
    evaluate (.Call (some (ns,names,ret_handler,l1,l2)) dest args handler, s) =
      match get_vars args s with
      | none => (some .Error,s)
      | some xs =>
          if bad_dest_args dest args then (some .Error,s) else
          match find_code dest (.Loc l1 l2 :: xs) s.code s.stack_size with
          | none => (some .Error,s)
          | some (args1,callee,ss) =>
              if sptree.domain names.1 = HOL.EMPTY ∨ ¬ HOL.ALL_DISTINCT ns then (some .Error,s) else
              match cut_envs names s.locals with
              | none => (some .Error,s)
              | some envs =>
                  if s.clock = 0 then
                    (some .TimeOut,flush_state True {s with stack := [], stack_max := (call_env args1 ss (push_env envs handler s)).stack_max})
                  else
                    callRet ns envs ret_handler l1 l2 handler
                        (evaluate (callee,callSt args1 ss envs handler s)) := by
  rw [ev_Call_some_raw]
  simp only [fix_clock_id _ _ (evaluate_ck _ _)]

theorem ev_MT {α C F : Type} (p : prog) (s : state α C F) :
    evaluate (.MustTerminate p, s) =
      if s.termdep = 0 then (some .Error,s) else
      if (evaluate (p,{s with clock := MustTerminate_limit α, termdep := s.termdep - 1})).1 = some .TimeOut
      then (some .Error,s)
      else ((evaluate (p,{s with clock := MustTerminate_limit α, termdep := s.termdep - 1})).1,
        {(evaluate (p,{s with clock := MustTerminate_limit α, termdep := s.termdep - 1})).2 with
          clock := s.clock, termdep := s.termdep}) := by
  rw [evaluate]

theorem ev_If {α C F : Type} (c : asm.cmp) (r : Nat) (ri : asm.reg_imm) (p q : prog) (s : state α C F) :
    evaluate (.If c r ri p q, s) =
      match get_var r s, get_var_imm ri s with
      | some a, some b =>
          match word_cmp c a b with
          | some h => if h then evaluate (p,s) else evaluate (q,s)
          | none => (some .Error,s)
      | _, _ => (some .Error,s) := by
  rw [evaluate]
  rfl

end Aux.M12PartC
