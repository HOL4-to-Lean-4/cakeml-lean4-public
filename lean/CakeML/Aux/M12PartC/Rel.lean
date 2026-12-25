import CakeML.Aux.M12PartC.Eval

/-! Quiet programs, and a relational induction principle for `evaluate`. -/

open Classical
noncomputable section
namespace Aux.M12PartC
open wordSem wordLang

/-- Leaf programs that only touch locals, fp_regs, store, memory and data_buffer. -/
def isQuiet : prog → Prop
  | .Skip | .StoreConsts .. | .Move .. | .Inst .. | .Assign .. | .Get .. | .Set ..
  | .OpCurrHeap .. | .Store .. | .Break .. | .Continue .. | .DataBufferWrite .. => True
  | _ => False

/-- The normalised state for quiet programs. -/
def qN {α C F : Type} (s : state α C F) : state α Unit Unit :=
  { locals := s.locals, locals_size := none, fp_regs := s.fp_regs, store := s.store,
    stack := [], stack_limit := 0, stack_max := none, stack_size := HOL.LN,
    memory := s.memory, mdomain := s.mdomain, sh_mdomain := HOL.EMPTY, permute := fun _ n => n,
    compile := fun _ _ => none, compile_oracle := fun _ => ((), []), code_buffer := default,
    data_buffer := s.data_buffer, gc_fun := fun _ => none, handler := 0, clock := 0,
    termdep := 0, code := HOL.LN, be := s.be, ptr_eq_oracle := none,
    ptr_eq_rel := fun _ _ _ _ _ => False,
    ffi := ⟨fun _ _ _ _ => .Oracle_final .FFI_failed, (), []⟩ }

def qB {α C F C' F' : Type} (s : state α C F) (t : state α C' F') : state α C F :=
  { s with locals := t.locals, fp_regs := t.fp_regs, store := t.store, memory := t.memory,
           data_buffer := t.data_buffer }

theorem word_exp_qN {α C F : Type} (s : state α C F) (e : wordLang.exp) :
    word_exp (qN s) e = word_exp s e := word_exp_congr (qN s) s rfl rfl rfl rfl e

theorem get_vars_qN {α C F : Type} (s : state α C F) (xs : List Nat) :
    get_vars xs (qN s) = get_vars xs s := get_vars_congr2 _ _ _ rfl

theorem get_var_qN {α C F : Type} (s : state α C F) (x : Nat) :
    get_var x (qN s) = get_var x s := rfl

theorem quiet_form {α C F : Type} (p : prog) (s : state α C F) (h : isQuiet p) :
    evaluate (p,s) = ((evaluate (p,qN s)).1, qB s (evaluate (p,qN s)).2) := by
  cases p with
  | MustTerminate | Call | Seq | If | Loop | Tick | LocValue | Install | PtrEq | Alloc | Raise
  | Return | FFI | ShareInst => exact h.elim
  | Skip => simp only [evaluate]; rfl
  | Break => simp only [evaluate]; rfl
  | Continue => simp only [evaluate]; rfl
  | StoreConsts t1 t2 a o ws =>
    simp only [evaluate, get_var_qN, show (qN s).mdomain = s.mdomain from rfl]
    split
    · split <;> rfl
    · rfl
  | Move n ms =>
    simp only [evaluate, get_vars_qN]
    split
    · split <;> rfl
    · rfl
  | Inst i =>
    simp only [evaluate]
    have h1 : inst i (qN s) = (inst i (instN s)).map (instB (qN s)) := inst_form i (qN s)
    rw [inst_form i s, h1]
    cases inst i (instN s) <;> rfl
  | Assign => simp only [evaluate, word_exp_qN]; split <;> rfl
  | Get v n =>
    simp only [evaluate, show get_store n (qN s) = get_store n s from rfl]; split <;> rfl
  | Set =>
    simp only [evaluate, word_exp_qN]
    split
    · rfl
    · split <;> rfl
  | Store e v =>
    simp only [evaluate, word_exp_qN, get_var_qN]
    split
    · rename_i a w _ _
      simp only [mem_store, show (qN s).mdomain = s.mdomain from rfl]
      by_cases hd : s.mdomain a
      · simp only [if_pos hd]; rfl
      · simp only [if_neg hd]; rfl
    · rfl
  | OpCurrHeap => simp only [evaluate, word_exp_qN]; split <;> rfl
  | DataBufferWrite =>
    simp only [evaluate, get_var_qN, show (qN s).data_buffer = s.data_buffer from rfl]
    split
    · split <;> rfl
    · rfl

/-- The normalised state for `Install`. -/
def iN {α C F : Type} (s : state α C F) : state α C Unit :=
  { s with
    locals_size := none, store := HOL.FEMPTY, stack := [], stack_limit := 0,
    sh_mdomain := HOL.EMPTY, permute := fun _ n => n, gc_fun := fun _ => none, handler := 0,
    clock := 0, termdep := 0, ptr_eq_rel := fun _ _ _ _ _ => False,
    ffi := ⟨fun _ _ _ _ => .Oracle_final .FFI_failed, (), []⟩ }

def iB {α C F F' : Type} (s : state α C F) (t : state α C F') : state α C F :=
  { s with locals := t.locals, fp_regs := t.fp_regs, code_buffer := t.code_buffer,
           data_buffer := t.data_buffer, code := t.code, compile_oracle := t.compile_oracle,
           ptr_eq_oracle := t.ptr_eq_oracle, stack_max := t.stack_max, stack_size := t.stack_size }

theorem install_form {α C F : Type} (a b c d e : Nat) (n : cutsets) (s : state α C F) :
    evaluate (.Install a b c d e n, s) =
      ((evaluate (.Install a b c d e n, iN s)).1, iB s (evaluate (.Install a b c d e n, iN s)).2) := by
  simp only [evaluate, show ∀ x, get_var x (iN s) = get_var x s from fun _ => rfl,
    show (iN s).locals = s.locals from rfl, show (iN s).memory = s.memory from rfl,
    show (iN s).mdomain = s.mdomain from rfl, show (iN s).be = s.be from rfl,
    show (iN s).code_buffer = s.code_buffer from rfl,
    show (iN s).data_buffer = s.data_buffer from rfl,
    show (iN s).compile_oracle = s.compile_oracle from rfl,
    show (iN s).compile = s.compile from rfl]
  cases cut_env n s.locals with
  | none => rfl
  | some env =>
  dsimp only
  generalize (code_buffer_install (get_var a s) (get_var b s) (get_var c s)
    (mem_load_byte_aux s.memory s.mdomain s.be) s.code_buffer : Option (_ × buffer α (Fin 8))) = cbi
  rcases cbi with _ | ⟨bytes, cb⟩
  · rfl
  dsimp only
  rcases get_var d s with _ | (x | x)
  · rfl
  · rcases get_var e s with _ | (y | y)
    · rfl
    · dsimp only
      generalize (buffer_flush s.data_buffer x y : Option (_ × buffer α α)) = bf
      rcases bf with _ | ⟨data, db⟩
      · rfl
      dsimp only
      rcases s.compile (s.compile_oracle 0).1 (s.compile_oracle 0).2 with _ | ⟨b', d', c'⟩
      · rfl
      · rcases h : (s.compile_oracle 0).2 with _ | ⟨⟨k, k'⟩, ps⟩
        · rfl
        · dsimp only
          split <;> rfl
    · rfl
  · rfl

theorem isQuiet_leaf {p : prog} (h : isQuiet p) : isLeaf p := by
  cases p <;> first | trivial | exact h.elim

/-- Case split on leaf programs. -/
theorem leaf_cases {Q : prog → Prop} (quiet : ∀ p, isQuiet p → Q p)
    (alloc : ∀ n names, Q (.Alloc n names)) (raise : ∀ n, Q (.Raise n))
    (ret : ∀ n ms, Q (.Return n ms)) (ffi : ∀ a b c d e n, Q (.FFI a b c d e n))
    (share : ∀ op v e, Q (.ShareInst op v e)) : ∀ p, isLeaf p → Q p := by
  intro p h
  cases p with
  | Alloc => exact alloc _ _
  | Raise => exact raise _
  | Return => exact ret _ _
  | FFI => exact ffi _ _ _ _ _ _
  | ShareInst => exact share _ _ _
  | MustTerminate | Call | Seq | If | Loop | Tick | LocValue | Install | PtrEq => exact h.elim
  | _ => exact quiet _ trivial

/-- Relational induction principle. `Q` is a property of programs that is inherited by the
programs run from it, `I` an invariant of states. -/
theorem ev_rel {α C F : Type} {R : state α C F → state α C F → Prop}
    {Q : prog → Prop} {I : state α C F → Prop}
    (refl : ∀ s, R s s) (trans : ∀ s t u, R s t → R t u → R s u)
    (inv : ∀ s t, R s t → I s → I t)
    (Qmt : ∀ p, Q (.MustTerminate p) → Q p)
    (Qseq : ∀ p q, Q (.Seq p q) → Q p ∧ Q q)
    (Qif : ∀ c r ri p q, Q (.If c r ri p q) → Q p ∧ Q q)
    (Qloop : ∀ n p e, Q (.Loop n p e) → Q p)
    (Qret : ∀ ns names rh l1 l2 dest args h, Q (.Call (some (ns,names,rh,l1,l2)) dest args h) → Q rh)
    (Qhan : ∀ ret dest args n h l1 l2, Q (.Call (some ret) dest args (some (n,h,l1,l2))) → Q h)
    (Qcode : ∀ ret dest args h (s : state α C F) xs args1 callee ss,
      Q (.Call ret dest args h) → I s →
      bad_dest_args dest args = False → get_vars args s = some xs →
      find_code dest (add_ret_loc ret xs) s.code s.stack_size = some (args1,callee,ss) → Q callee)
    (leaf : ∀ p s, isLeaf p → Q p → I s → R s (evaluate (p,s)).2)
    (install : ∀ a b c d e n s, Q (.Install a b c d e n) → I s → R s (evaluate (.Install a b c d e n,s)).2)
    (ptreq : ∀ a b c d e s, Q (.PtrEq a b c d e) → I s → R s (evaluate (.PtrEq a b c d e,s)).2)
    (flush : ∀ s, R s (flush_state True s))
    (loc : ∀ s l, R s {s with locals := l})
    (clk : ∀ s c d, R s {s with clock := c, termdep := d})
    (tail : ∀ s args ss, R s (call_env args ss (dec_clock s)))
    (push : ∀ args ss envs h s, R s (callSt args ss envs h s))
    (pop : ∀ s t, pop_env s = some t → R s t)
    (tout : ∀ (s : state α C F) args ss envs h, R s (flush_state True
      {s with stack := [], stack_max := (call_env args ss (push_env envs h s)).stack_max})) :
    ∀ p s, Q p → I s → R s (evaluate (p,s)).2 := by
  intro p s
  induction p, s using ev_ind with
  | leaf p s h => exact leaf p s h
  | tick s =>
    intro _ _; simp only [evaluate]; split
    · exact flush s
    · exact clk s _ _
  | locv r l s =>
    intro _ _; simp only [evaluate]; split
    · exact loc s _
    · exact refl s
  | install => exact install _ _ _ _ _ _ _
  | ptreq => exact ptreq _ _ _ _ _ _
  | mt p s ih =>
    intro hq hi
    rw [ev_MT]
    split
    · exact refl s
    · rename_i h0
      split
      · exact refl s
      · exact trans _ _ _ (trans _ _ _ (clk s _ _) (ih h0 (Qmt _ hq) (inv _ _ (clk s _ _) hi)))
          (clk _ _ _)
  | seq p q s ih1 ih2 =>
    intro hq hi
    obtain ⟨h1, h2⟩ := Qseq _ _ hq
    have ck := evaluate_ck p s
    have a := ih1 h1 hi
    rw [ev_Seq]
    split
    · exact trans _ _ _ a (ih2 _ ck.2 ck.1 h2 (inv _ _ a hi))
    · exact a
  | ite c r ri p q s ih1 ih2 =>
    intro hq hi
    obtain ⟨h1, h2⟩ := Qif _ _ _ _ _ hq
    rw [ev_If]
    split
    · split
      · split
        · exact ih1 h1 hi
        · exact ih2 h2 hi
      · exact refl s
    · exact refl s
  | loop names body exits s ih1 ih2 =>
    intro hq hi
    rw [ev_Loop]
    split
    · exact refl s
    · rename_i env _
      have ck := evaluate_ck body {s with locals := env}
      have a := trans _ _ _ (loc s env) (ih1 env (Qloop _ _ _ hq) (inv _ _ (loc s env) hi))
      split
      · split
        · exact trans _ _ _ a (flush _)
        · rename_i hc
          have hlt : (dec_clock (evaluate (body, {s with locals := env})).2).clock < s.clock := by
            have := ck.1
            show (evaluate (body, {s with locals := env})).2.clock - 1 < s.clock
            have h' : (evaluate (body, {s with locals := env})).2.clock ≤ s.clock := this
            omega
          have b : R s (dec_clock (evaluate (body, {s with locals := env})).2) :=
            trans _ _ _ a (clk _ _ _)
          exact trans _ _ _ b (ih2 _ _ ck.2 hlt hq (inv _ _ b hi))
      · split
        · split
          · exact a
          · rename_i s2 hs2
            unfold cut_state at hs2
            rw [Option.map_eq_some_iff] at hs2
            obtain ⟨e, _, rfl⟩ := hs2
            exact trans _ _ _ a (loc _ _)
        · exact a
  | call ret dest args handler s ih =>
    intro hq hi
    rcases ret with _ | ⟨ns, names, rh, l1, l2⟩
    · rw [ev_Call_none]
      split
      · exact refl s
      · rename_i xs hxs
        split
        · exact refl s
        · rename_i hbad
          split
          · exact refl s
          · rename_i args1 callee ss hfind
            split
            · split
              · exact flush s
              · rename_i hc
                have b := tail s args1 ss
                have a : R s (evaluate (callee, call_env args1 ss (dec_clock s))).2 :=
                  trans _ _ _ b (ih callee (call_env args1 ss (dec_clock s)) rfl
                    (by show s.clock - 1 < s.clock; omega)
                    (Qcode _ _ _ _ s xs args1 callee ss hq hi (eq_false hbad) hxs hfind) (inv _ _ b hi))
                split
                · exact a
                · exact a
            · exact refl s
    · rw [ev_Call_some]
      split
      · exact refl s
      · rename_i xs hxs
        split
        · exact refl s
        · rename_i hbad
          split
          · exact refl s
          · rename_i args1 callee ss hfind
            split
            · exact refl s
            · split
              · exact refl s
              · rename_i envs _
                split
                · exact tout s _ _ _ _
                · rename_i hc
                  have b := push args1 ss envs handler s
                  have a : R s (evaluate (callee, callSt args1 ss envs handler s)).2 :=
                    trans _ _ _ b (ih callee (callSt args1 ss envs handler s) rfl
                      (by show s.clock - 1 < s.clock; omega)
                      (Qcode _ _ _ _ s xs args1 callee ss hq hi (eq_false hbad) hxs hfind) (inv _ _ b hi))
                  have ck := evaluate_ck callee (callSt args1 ss envs handler s)
                  have ck1 : (evaluate (callee, callSt args1 ss envs handler s)).2.clock ≤ s.clock - 1 := ck.1
                  have ck2 : (evaluate (callee, callSt args1 ss envs handler s)).2.termdep = s.termdep := ck.2
                  generalize evaluate (callee, callSt args1 ss envs handler s) = r at a ck1 ck2
                  obtain ⟨r, t⟩ := r
                  simp only at a ck1 ck2
                  rcases r with _ | r
                  · exact a
                  · cases r with
                    | Result v ys =>
                      simp only [callRet]
                      split
                      · exact a
                      · split
                        · exact a
                        · rename_i s1 h1
                          obtain ⟨c1, c2⟩ := pop_env_clock h1
                          have a' := trans _ _ _ a (pop _ _ h1)
                          split
                          · have a'' := trans _ _ _ a' (loc s1 (sptree.alist_insert ns ys s1.locals))
                            exact trans _ _ _ a'' (ih _ _ (c2.trans ck2)
                              (by show s1.clock < s.clock; omega) (Qret _ _ _ _ _ _ _ _ hq) (inv _ _ a'' hi))
                          · exact a'
                    | Exception v w =>
                      simp only [callRet]
                      split
                      · exact a
                      · rename_i n h l1' l2'
                        split
                        · exact a
                        · split
                          · have a'' := trans _ _ _ a (loc t (sptree.insert n w t.locals))
                            exact trans _ _ _ a'' (ih _ _ ck2
                              (by show t.clock < s.clock; omega) (Qhan _ _ _ _ _ _ _ hq) (inv _ _ a'' hi))
                          · exact a
                    | _ => exact a

/-- The unconditional form of `ev_rel`. -/
theorem ev_rel' {α C F : Type} {R : state α C F → state α C F → Prop}
    (refl : ∀ s, R s s) (trans : ∀ s t u, R s t → R t u → R s u)
    (leaf : ∀ p s, isLeaf p → R s (evaluate (p,s)).2)
    (install : ∀ a b c d e n s, R s (evaluate (.Install a b c d e n,s)).2)
    (ptreq : ∀ a b c d e s, R s (evaluate (.PtrEq a b c d e,s)).2)
    (flush : ∀ s, R s (flush_state True s))
    (loc : ∀ s l, R s {s with locals := l})
    (clk : ∀ s c d, R s {s with clock := c, termdep := d})
    (tail : ∀ s args ss, R s (call_env args ss (dec_clock s)))
    (push : ∀ args ss envs h s, R s (callSt args ss envs h s))
    (pop : ∀ s t, pop_env s = some t → R s t)
    (tout : ∀ (s : state α C F) args ss envs h, R s (flush_state True
      {s with stack := [], stack_max := (call_env args ss (push_env envs h s)).stack_max}))
    (p : prog) (s : state α C F) : R s (evaluate (p,s)).2 :=
  ev_rel (Q := fun _ => True) (I := fun _ => True) refl trans (fun _ _ _ _ => trivial)
    (fun _ _ => trivial) (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial) (fun p s h _ _ => leaf p s h)
    (fun _ _ _ _ _ _ _ _ _ => install _ _ _ _ _ _ _) (fun _ _ _ _ _ _ _ _ => ptreq _ _ _ _ _ _)
    flush loc clk tail push pop tout p s trivial trivial

end Aux.M12PartC
