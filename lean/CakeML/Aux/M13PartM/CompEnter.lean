/-
  Entering a function, and the tail call, for `comp_correct`.
-/
import CakeML.Aux.M13PartM.CompAlloc

open HOL wordLang word_to_stack stackLang stackSem wordSem asm backend_common
open Classical
noncomputable section
namespace Aux.M13PartM

theorem wf_fromList2 {β : Type} (l : List β) : sptree.wf (misc.fromList2 l) := by
  have key : ∀ (l : List β) (i : Nat) (t : HOL.spt β), sptree.wf t →
      sptree.wf (HOL.FOLDL (fun (p : Nat × HOL.spt β) a => (p.1+2,sptree.insert p.1 a p.2)) (i,t) l).2 := by
    intro l
    induction l with
    | nil => intro i t h; exact h
    | cons a l ih => intro i t h; exact ih _ _ (M3PartA.wf_insert _ _ _ h)
  exact key l 0 LN trivial

section
variable {α C F : Type}
variable {ac : asm_config} {k f f' extra : Nat} {lens : List Nat}
variable {s s1 s2 : wordSem.state α (Nat × C) F} {t t' t1 : stackSem.state α C F}

/-- The arguments of a function at its entry: first registers, then stack slots. -/
def ArgsAt (k : Nat) (args : List (word_loc α)) (t : stackSem.state α C F) : Prop :=
  ∀ i v, args[i]? = some v → if i < k then stackSem.get_var i t = some v
    else t.stack[t.stack_space + (args.length-k-1-(i-k))]? = some v

/-- With `f = 0` the slots above `extra` are not empty. -/
theorem SRel.room (h : SRel ac k 0 0 s t lens extra) : t.stack_space + extra < t.stack.length := by
  obtain ⟨_, st, h1, _⟩ := h.stack
  have e := (abs_lens _ _ _ _ _ h1).2.2
  have p := hv_pos st
  simp only [List.length_drop] at e
  omega

/-- `stack_max` and the stack size when both are known. -/
theorem call_env_max {args : List (word_loc α)} {ss : Option Nat} {m : Nat}
    (h : (wordSem.call_env args ss s).stack_max = some m) :
    ∃ m0 a b, s.stack_max = some m0 ∧ wordSem.stack_size s.stack = some a ∧ ss = some b ∧ m = max m0 (a+b) := by
  have h : HOL.OPTION_MAP2 max s.stack_max (HOL.OPTION_MAP2 (· + ·) (stack_size s.stack) ss) = some m := h
  rcases h1 : s.stack_max with _ | m0 <;> rcases h2 : stack_size s.stack with _ | a <;> rcases ss with _ | b <;>
    rw [h1, h2] at h <;> cases h
  exact ⟨m0, a, b, rfl, rfl, rfl, rfl⟩

theorem enter {n : Nat} {args : List (word_loc α)} {callee md ss} {res}
    (h : SRel ac k 0 0 s t lens (args.length-k))
    (hcode : sptree.lookup n s.code = some (args.length,callee,md)) (hss : ss = sptree.lookup n s.stack_size)
    (ha : ArgsAt k args t)
    (he : wordSem.evaluate (callee,wordSem.call_env args ss s) = (res,s1)) (hr : res ≠ some .Error)
    (ih : CC ac callee (wordSem.call_env args ss s)) :
    ∃ q md', sptree.lookup n t.code = some (q,md') ∧ ∃ fs svc, Runs ac k fs svc lens s.handler res s1 q t := by
  obtain ⟨c1, c2, bs, i, bs2, i2, f0, q, c3, c4, c5, c6, ⟨md', c7⟩, c8⟩ := h.code _ _ _ _ hcode
  refine ⟨q, md', c7, ?_⟩
  have hroom := h.room
  let sac := args.length - k
  let svc := max ((wordLang.max_var (asm.isa_bits ac) callee / 2 + 1) - k) sac
  let fs := if svc = 0 then 0 else svc + 1
  have hfs : fs = if svc = 0 then 0 else svc + 1 := rfl
  have hsv : max ((wordLang.max_var (asm.isa_bits ac) callee / 2 + 1) - k) sac = svc := rfl
  have hsac : sac = args.length - k := rfl
  have d3 : ((.Seq (.StackAlloc (fs-sac)) (comp ac false callee (bs,i) (k,fs,svc)).1, fs,
      (comp ac false callee (bs,i) (k,fs,svc)).2) : stackLang.prog × Nat × (misc.app_list Nat × Nat)) = (q,f0,(bs2,i2)) := c3
  clear c3
  clear_value fs svc
  obtain ⟨d1, d4⟩ := Prod.mk.inj d3
  obtain ⟨d2, c3⟩ := Prod.mk.inj d4
  clear d3 d4
  subst d1 d2
  have hf1 : sac ≤ fs := by rw [hfs]; split <;> omega
  refine ⟨fs, svc, ?_⟩
  rcases Nat.lt_or_ge t.stack_space (fs - sac) with hlt | hge
  · -- no room
    refine ⟨0, _, _, ev_Seq_some (ev_StackAlloc_fail (s := t) h.use_stack hlt) _, .inl (Bad.later ?_ he)⟩
    refine ⟨rfl, ?_, ?_⟩
    · show isPREFIX t.ffi.io_events s.ffi.io_events
      rw [h.ffi, Aux.isPREFIX_iff]; exact List.prefix_rfl
    · show (wordSem.call_env args ss s).stack_max.getD (s.stack_limit+1) > s.stack_limit
      rcases hm : (wordSem.call_env args ss s).stack_max with _ | m
      · exact Nat.lt_succ_self _
      · obtain ⟨m0, a, b, m1, m2, m3, m4⟩ := call_env_max hm
        obtain ⟨_, g2, g3⟩ := h.size
        obtain ⟨g4, _, x, g5, g6⟩ := g3 _ m1
        rw [m2] at g5; cases g5
        rw [← hss, m3] at c8
        have c8 : b = fs := c8
        show m > s.stack_limit
        omega
  · let t2 : stackSem.state α C F := {t with stack_space := t.stack_space - (fs-sac)}
    have r2 : SRel ac k fs svc (wordSem.call_env args ss s) t2 lens 0 := by
      refine { h with sp := ?_, ff := ?_, wf := wf_fromList2 _, size := ?_, stack := ?_, locals := ?_ }
      · show t.stack_space - (fs-sac) + fs ≤ t.stack.length; omega
      · by_cases h0 : svc = 0
        · rw [if_pos h0]; rw [if_pos h0] at hfs; exact hfs
        · rw [if_neg h0]; rw [if_neg h0] at hfs; exact hfs
      · refine ⟨fun _ => by rw [← hss] at c8; exact c8, h.size.2.1, ?_⟩
        intro m hm
        obtain ⟨m0, a, b, m1, m2, m3, m4⟩ := call_env_max hm
        obtain ⟨_, g2, g3⟩ := h.size
        obtain ⟨g4, _, x, g5, g6⟩ := g3 _ m1
        rw [m2] at g5; cases g5
        rw [← hss, m3] at c8
        have c8 : b = fs := c8
        refine ⟨?_, ?_, a, m2, ?_⟩
        · show t.stack.length - (t.stack_space - (fs-sac)) - fs - 0 ≤ m; omega
        · show ss.isSome = true; rw [m3]; rfl
        · show a = t.stack.length - (t.stack_space - (fs-sac)) - fs - 0; omega
      · have := h.stack
        rw [List.drop_zero] at this
        show stack_rel k s.handler s.stack _ ((t.stack.drop (t.stack_space - (fs-sac) + 0)).drop fs) _ _ _
        rw [List.drop_drop, show t.stack_space - (fs-sac) + 0 + fs = t.stack_space + (args.length-k) by omega]
        exact this
      · intro x v hv
        have hv : sptree.lookup x (misc.fromList2 args) = some v := hv
        rw [lookup_fromList2_eq] at hv
        split at hv
        · rename_i hx
          refine ⟨even_mod.2 hx, ?_⟩
          have h1 := ha _ _ hv
          have h2 := (List.getElem?_eq_some_iff.1 hv).1
          split
          · rename_i h3; rw [if_pos h3] at h1; exact h1
          · rename_i h3; rw [if_neg h3] at h1
            have h4 : svc ≠ 0 := by omega
            rw [if_neg h4] at hfs
            refine ⟨?_, by omega⟩
            show misc.LLOOKUP ((t.stack.drop (t.stack_space - (fs-sac) + 0)).take fs) _ = _
            unfold misc.LLOOKUP
            rw [Aux.oEL_eq, List.getElem?_take, if_pos (by omega), List.getElem?_drop, ← h1]
            congr 1; omega
        · cases hv
    refine Runs.seq_pre (t' := t2) (ev_StackAlloc (s := t) h.use_stack hge) ?_
    refine ih k fs svc res s1 t2 (bs,i) (bs2,i2) _ lens he hr r2 c1 c2 (Prod.ext rfl c3) ⟨c4, c5, c6⟩ ?_ ?_
    · intro x hx
      have hq : (sptree.lookup n t.code).map Prod.fst =
        some (.Seq (.StackAlloc (fs-sac)) (comp ac false callee (bs,i) (k,fs,svc)).1) := by rw [c7]; rfl
      exact .inr ⟨n, _, hq, Or.inr hx⟩
    · rw [← h.isa]; omega

/-- Evaluating where the function to be called is. -/
theorem dest_run (h : SRel ac k f f' s t lens 0) {dest : Option Nat} {args xs}
    (hv : wordSem.get_vars args s = some xs) (hbad : ¬ wordSem.bad_dest_args dest args) {pre : List (word_loc α)}
    {args1 : List (word_loc α)} {callee ss} (hfc : wordSem.find_code dest (pre ++ xs) s.code s.stack_size = some (args1,callee,ss)) :
    ∃ (t' : stackSem.state α C F) (n : Nat) (md : metadata), stackSem.evaluate ((call_dest dest args (k,f,f')).1,t) = (none,t') ∧ SRel ac k f f' s t' lens 0 ∧ Fr t t' ∧
      (∀ r, r ≠ k+1 → stackSem.get_var r t' = stackSem.get_var r t) ∧
      sptree.lookup n s.code = some (args1.length,callee,md) ∧ ss = sptree.lookup n s.stack_size ∧
      (∀ (i : Nat) v, args1[i]? = some v → (pre++xs)[i]? = some v) ∧
      stack_arg_count (call_dest dest args (k,f,f')).2 (pre.length+args.length) k = args1.length - k ∧
      ((call_dest dest args (k,f,f')).2 = .inl n ∨ ∃ r x, (call_dest dest args (k,f,f')).2 = .inr r ∧ x ∈ args ∧
        ((x/2 < k ∧ r = x/2) ∨ r = k+1) ∧ stackSem.get_var r t' = some (.Loc n 0)) := by
  obtain ⟨hlen, hget⟩ := get_vars_get hv
  cases dest with
  | some p =>
    simp only [wordSem.find_code] at hfc
    split at hfc
    · rename_i ar ex md hl
      split at hfc
      · rename_i hl2
        cases hfc
        refine ⟨t, p, md, ev_Skip t, h, .refl _, fun _ _ => rfl, by rw [hl, hl2], rfl, fun _ _ h => h, ?_, .inl rfl⟩
        show pre.length + args.length - k = _
        rw [List.length_append, hlen]
      · cases hfc
    · cases hfc
  | none =>
    have hne : args ≠ [] := fun e => hbad ⟨rfl, e⟩
    have hpos : 0 < args.length := List.length_pos_iff.2 hne
    have hlast : args.getLast? = some (args.getLast hne) := List.getLast?_eq_some_getLast hne
    have hxl : (pre ++ xs).getLast? = xs[args.length-1]? := by
      rw [List.getLast?_eq_getElem?, List.length_append, List.getElem?_append_right (by omega)]
      congr 1; omega
    have hx : sptree.lookup (args.getLast hne) s.locals = xs[args.length-1]? :=
      hget _ _ (by rw [← List.getLast?_eq_getElem?]; exact hlast)
    simp only [wordSem.find_code] at hfc
    split at hfc
    · cases hfc
    split at hfc
    · rename_i loc hl1
      split at hfc
      · rename_i ar ex md hl
        split at hfc
        · rename_i hl2
          cases hfc
          rw [hxl, ← hx] at hl1
          obtain ⟨t', e1, r1, fr, o1, g1⟩ := load2 h hl1
          have ecd : call_dest none args (k,f,f') =
              (wStackLoad (wReg2 (args.getLast hne) (k,f,f')).1 .Skip,.inr (wReg2 (args.getLast hne) (k,f,f')).2) := by
            unfold call_dest; simp only [hlast]
          rw [ecd]
          rw [Aux.FRONT_eq]
          rw [List.length_append, hlen] at hl2
          refine ⟨t', loc, md, by rw [e1, ev_Skip], r1, fr, o1, ?_, rfl, ?_, ?_, .inr ⟨_, _, rfl, List.getLast_mem hne, ?_, g1⟩⟩
          · rw [hl, List.length_dropLast, List.length_append, hlen, hl2]; rfl
          · intro i v hi
            rw [List.getElem?_dropLast] at hi
            split at hi
            · exact hi
            · cases hi
          · show pre.length + args.length - 1 - k = _
            rw [List.length_dropLast, List.length_append, hlen]
          · unfold wReg2; dsimp only
            split
            · rename_i h1; exact .inl ⟨h1, rfl⟩
            · exact .inr rfl
        · cases hfc
      · cases hfc
    · cases hfc

theorem Good.any {g g' h : Nat} {res} (hg : Good ac k f f' lens h res s1 t1) (hb : ¬ wordSem.bad_fun_return res) :
    Good ac k g g' lens h res s1 t1 := by
  rcases res with _ | r
  · exact absurd trivial hb
  · cases r <;> first | exact absurd trivial hb | exact hg

theorem bad_ret_map (r : Option (wordSem.result α)) :
    stackSem.bad_fun_return (r.map compile_result) ↔ wordSem.bad_fun_return r := by
  rcases r with _ | r
  · exact Iff.rfl
  · cases r <;> exact Iff.rfl

theorem comp_Call_tail (ac : asm_config) (dest args h bs) (kf : Nat × Nat × Nat) :
    comp ac false (.Call none dest args h) bs kf =
      (.Seq (call_dest dest args kf).1 (SeqStackFree (stack_free (call_dest dest args kf).2 args.length kf)
        (.Call none (call_dest dest args kf).2 none)),bs) := by
  rw [comp.eq_def]

theorem CC_Call_tail (dest : Option Nat) (args : List Nat) (hh)
    (ih : ∀ q (t : wordSem.state α (Nat × C) F), t.termdep = s.termdep → t.clock < s.clock → CC ac q t) :
    CC ac (.Call none dest args hh) s := by
  intro k f f' res s1 t bs bs' sprog lens he hr h hp hf hc hb hl hm
  have hk := h.k4
  have hargs : args = GENLIST (fun x => 2*x) args.length := hp.2.2
  rw [comp_Call_tail] at hc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
  rw [Aux.M12PartC.ev_Call_none] at he
  rcases h1 : wordSem.get_vars args s with _ | xs <;> simp only [h1] at he
  · cases he; exact absurd rfl hr
  split at he
  · cases he; exact absurd rfl hr
  rename_i hbad
  rcases h2 : wordSem.find_code dest xs s.code s.stack_size with _ | ⟨args1, callee, ss⟩ <;> simp only [h2] at he
  · cases he; exact absurd rfl hr
  split at he
  rotate_left
  · cases he; exact absurd rfl hr
  obtain ⟨hlen, hget⟩ := get_vars_get h1
  obtain ⟨t2, n, md, e2, r2, fr2, o2, l1, l2, l3, l4, l5⟩ := dest_run h h1 hbad (pre := []) h2
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at l3 l4
  -- the arguments
  have hloc : ∀ i v, args1[i]? = some v → wordSem.get_var (2*i) s = some v := by
    intro i v hi
    have h3 := l3 i v hi
    have h4 := (List.getElem?_eq_some_iff.1 h3).1
    have h5 : args[i]? = some (2*i) := by rw [hargs]; exact GENLIST_get _ _ _ (by omega)
    exact (hget _ _ h5).trans h3
  have hsac : args1.length - k ≤ f := by
    rcases Nat.eq_zero_or_pos (args1.length - k) with h0 | h0
    · omega
    · have h3 := (r2.locals _ _ (hloc (args1.length-1) _ (List.getElem?_eq_getElem (by omega)))).2
      rw [if_neg (by omega)] at h3
      have := r2.f_eq
      omega
  have hsp := r2.sp
  let t3 : stackSem.state α C F := {t2 with stack_space := t2.stack_space + (f - (args1.length-k))}
  have r3 := r2.leave hsac
  have ha3 : ArgsAt k args1 t3 := by
    intro i v hi
    have h3 := hloc i v hi
    have h4 := (List.getElem?_eq_some_iff.1 hi).1
    split
    · rename_i h5
      have := r2.getLo h3 (by omega)
      rwa [show 2*i/2 = i by omega] at this
    · rename_i h5
      have := (r2.getHi h3 (by omega)).2
      show t2.stack[t2.stack_space + (f - (args1.length-k)) + (args1.length-k-1-(i-k))]? = _
      rw [← this]; congr 1; omega
  refine Runs.seq_pre e2 ?_
  refine Runs.pre (q := .Call none (call_dest dest args (k,f,f')).2 none) (t' := t3) (fun c => ?_) ?_
  · have : stack_free (call_dest dest args (k,f,f')).2 args.length (k,f,f') = f - (args1.length-k) := by
      unfold stack_free; rw [l4]
    rw [this, ev_SeqStackFree (t := Aux.M13PartM.ack c t2) _ r2.use_stack
      (by show t2.stack_space + (f - (args1.length-k)) ≤ t2.stack.length; omega)]
    rfl
  have hfc : ∀ {q md'}, sptree.lookup n t3.code = some (q,md') →
      stackSem.find_code (call_dest dest args (k,f,f')).2 t3.regs t3.code = some q := by
    intro q md' hq
    rcases l5 with l5 | ⟨r, x, l5, _, _, g⟩
    · rw [l5]; show (sptree.lookup n t3.code).map Prod.fst = _; rw [hq]; rfl
    · rw [l5]
      have g : HOL.FLOOKUP t3.regs r = some (.Loc n 0) := g
      simp only [stackSem.find_code, g, hq]; rfl
  have hck : s.clock = t3.clock := r3.clock
  split at he
  · rename_i h0
    cases he
    obtain ⟨c1, c2, bb, i, bs2, i2, f0, q, c3, c4, c5, c6, ⟨md', c7⟩, c8⟩ := r3.code _ _ _ _ l1
    refine .of_eval (t1 := stackSem.empty_env t3) ?_ ⟨?_, ?_⟩
    · rw [ev_Call_tail, hfc c7]
      dsimp only
      rw [if_neg (by simp), if_pos (by omega)]; rfl
    · rw [flush_ffi]; exact r3.ffi.symm
    · rw [(Aux.M12PartC.flush_clock _ s).1]; exact hck
  · rename_i h0
    split at he
    · cases he; exact absurd rfl hr
    rename_i hbr
    rw [he] at hbr
    obtain ⟨q, md', hq, fs, svc, ck, t4, res1, e4, g4⟩ := enter (args := args1) (ss := ss) r3.decClock l1 l2
      (show ArgsAt k args1 (stackSem.dec_clock t3) from ha3) he hr (ih callee _ rfl (by
        show s.clock - 1 < s.clock; omega))
    have h03 : t3.clock ≠ 0 := by omega
    refine ⟨ck, t4, res1, ?_, ?_⟩
    · rw [ev_Call_tail]
      have : stackSem.find_code (call_dest dest args (k,f,f')).2 (Aux.M13PartM.ack ck t3).regs (Aux.M13PartM.ack ck t3).code
        = some q := hfc hq
      rw [this]
      dsimp only
      rw [if_neg (by simp), if_neg (show ¬ (Aux.M13PartM.ack ck t3).clock = 0 from fun e => h03 (Nat.eq_zero_of_add_eq_zero_right e)), dec_ack h03, e4, if_neg]
      rcases g4 with g4 | ⟨g4, _⟩
      · rw [g4.1]; exact id
      · rw [g4, bad_ret_map]; exact hbr
    · rcases g4 with g4 | ⟨g4, g5⟩
      · exact .inl g4
      · exact .inr ⟨g4, g5.any hbr⟩

end
end Aux.M13PartM
