/-
  The case of a returning call of `comp_correct`.
-/
import CakeML.Aux.M13PartM.CompCall

open HOL wordLang word_to_stack stackLang stackSem wordSem asm backend_common
open Classical
noncomputable section
namespace Aux.M13PartM

section
variable {α C F : Type}
variable {ac : asm_config} {k f f' extra : Nat} {lens : List Nat}
variable {s s1 s2 : wordSem.state α (Nat × C) F} {t t' t1 : stackSem.state α C F}

theorem comp_Call_none (ac : asm_config) (vs live rc l1 l2 dest args bs) (kf : Nat × Nat × Nat) :
    comp ac false (.Call (some (vs,live,rc,l1,l2)) dest args none) bs kf =
      (.Seq (call_dest dest args kf).1 (.Seq (wLive (asm.isa_bits ac) live bs kf).1
        (.Seq (StackArgs (call_dest dest args kf).2 (args.length+1) kf) (.Seq .Skip
          (.Call (some (.Seq .Skip (copy_ret false false kf vs (comp ac false rc (wLive (asm.isa_bits ac) live bs kf).2 kf).1),0,l1,l2))
            (call_dest dest args kf).2 none)))),
        (comp ac false rc (wLive (asm.isa_bits ac) live bs kf).2 kf).2) := by
  rw [comp.eq_def]; rfl

theorem comp_Call_some (ac : asm_config) (vs live rc l1 l2 dest args v hc h1 h2 bs) (kf : Nat × Nat × Nat) :
    comp ac false (.Call (some (vs,live,rc,l1,l2)) dest args (some (v,hc,h1,h2))) bs kf =
      (.Seq (call_dest dest args kf).1 (.Seq (wLive (asm.isa_bits ac) live bs kf).1
        (.Seq (PushHandler false h1 h2 kf) (.Seq (StackHandlerArgs false (call_dest dest args kf).2 (args.length+1) kf) (.Seq .Skip
          (.Call (some (.Seq .Skip (copy_ret false true kf vs (PopHandler false kf (comp ac false rc (wLive (asm.isa_bits ac) live bs kf).2 kf).1)),0,l1,l2))
            (call_dest dest args kf).2
            (some ((comp ac false hc (comp ac false rc (wLive (asm.isa_bits ac) live bs kf).2 kf).2 kf).1,h1,h2))))))),
        (comp ac false hc (comp ac false rc (wLive (asm.isa_bits ac) live bs kf).2 kf).2 kf).2) := by
  rw [comp.eq_def]; rfl

theorem lab_copy_ret {b kf vs kont} (h : Lab (copy_ret false b kf vs kont) t) : Lab kont t := by
  unfold copy_ret at h
  dsimp only at h
  split at h
  · exact h
  · have h := (lab_seq h).2
    unfold SeqStackFree at h
    split at h
    · exact h
    · exact (lab_seq h).2

/-- What the two kinds of returning call share before the callee runs. -/
theorem call_setup (hy : Hyps α C F) (h : SRel ac k f f' s t lens 0) {names envs} {dest : Option Nat} {args xs} {l1 l2 : Nat}
    (hargs : args = GENLIST (fun x => 2*(x+1)) args.length)
    (h1 : wordSem.get_vars args s = some xs) (hbad : ¬ wordSem.bad_dest_args dest args)
    {args1 : List (word_loc α)} {callee ss} (h2 : wordSem.find_code dest (.Loc l1 l2 :: xs) s.code s.stack_size = some (args1,callee,ss))
    (hc : wordSem.cut_envs names s.locals = some envs) (hn : wordLang.every_name (fun x => x ≥ 2*k) names) (hf : 1 ≤ f)
    {bs : misc.app_list Nat × Nat} (hb : BM bs (wLive (asm.isa_bits ac) names bs (k,f,f')).2 t) :
    ∃ (T : stackSem.state α C F) (n : Nat) (md : metadata), (∀ p, stackSem.evaluate (.Seq (call_dest dest args (k,f,f')).1 (.Seq (wLive (asm.isa_bits ac) names bs (k,f,f')).1 p),t) =
        stackSem.evaluate (p,T)) ∧
      (∀ p {res s1 L h}, Runs ac k f f' L h res s1 p T →
        Runs ac k f f' L h res s1 (.Seq (call_dest dest args (k,f,f')).1 (.Seq (wLive (asm.isa_bits ac) names bs (k,f,f')).1 p)) t) ∧
      Gr t T ∧
      SRel ac k 0 0 {wordSem.push_env envs none s with locals := HOL.LN, locals_size := some 0} T (f' :: lens) 0 ∧
      T.stack_space + f ≤ T.stack.length ∧ args1.length - k ≤ f ∧
      sptree.lookup n s.code = some (args1.length,callee,md) ∧ ss = sptree.lookup n s.stack_size ∧
      stack_arg_count (call_dest dest args (k,f,f')).2 (args.length+1) k = args1.length - k ∧
      DestOK k n (call_dest dest args (k,f,f')).2 T ∧
      (∀ v, args1[0]? = some v → v = .Loc l1 l2) ∧
      (∀ (i : Nat) v, args1[i]? = some v → 1 ≤ i → if i < k then stackSem.get_var i T = some v
        else T.stack[T.stack_space + (f-1-(i-k))]? = some v) := by
  have hk := h.k4
  obtain ⟨hlen, hget⟩ := get_vars_get h1
  obtain ⟨t2, n, md, e2, r2, fr2, o2, a1, a2, a3, a4, a5⟩ := dest_run h h1 hbad (pre := [.Loc l1 l2]) h2
  have a4 : stack_arg_count (call_dest dest args (k,f,f')).2 (1+args.length) k = args1.length - k := a4
  rw [Nat.add_comm 1] at a4
  have a3 : ∀ (i : Nat) v, args1[i]? = some v → (.Loc l1 l2 :: xs)[i]? = some v := a3
  have hBM := hb.gr fr2.gr
  obtain ⟨T, e3, r3, r4, b1, b2, b3⟩ := wLive_run hy r2 hc hn hf hBM
  have hloc : ∀ (i : Nat) v, args1[i]? = some v → 1 ≤ i → wordSem.get_var (2*i) s = some v := by
    intro i v hi hi1
    have h3 := a3 i v hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
    rw [List.getElem?_cons_succ] at h3
    have h4 := (List.getElem?_eq_some_iff.1 h3).1
    have h5 : args[j]? = some (2*(j+1)) := by rw [hargs]; exact GENLIST_get _ _ _ (by omega)
    exact (hget _ _ h5).trans h3
  have hsac : args1.length - k ≤ f := by
    rcases Nat.eq_zero_or_pos (args1.length - k) with h0 | h0
    · omega
    · have h3 := (r2.locals _ _ (hloc (args1.length-1) _ (List.getElem?_eq_getElem (by omega)) (by omega))).2
      rw [if_neg (by omega)] at h3
      have := r2.f_eq
      omega
  refine ⟨T, n, md, fun p => ?_, fun p res s1 L h' r => ?_, ?_, r3, r4.sp, hsac, a1, a2, a4, ?_, ?_, ?_⟩
  · rw [ev_Seq_none e2, ev_Seq_none e3]
  · exact Runs.seq_pre e2 (Runs.seq_pre e3 r)
  · have := ev_gr (wLive (asm.isa_bits ac) names bs (k,f,f')).1 t2
    rw [e3] at this
    exact fr2.gr.trans this
  · rcases a5 with a5 | ⟨r, x, a5, hx, c1, c2⟩
    · exact .inl a5
    · have hr0 : r ≠ 0 := by
        rcases c1 with ⟨_, c1⟩ | c1
        · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
          have h4 := (List.getElem?_eq_some_iff.1 hi).1
          have h5 : args[i]? = some (2*(i+1)) := by rw [hargs]; exact GENLIST_get _ _ _ (by omega)
          rw [hi] at h5
          have h5 : x = 2*(i+1) := Option.some.inj h5
          omega
        · omega
      have hrk : r ≠ k := by omega
      exact .inr ⟨r, a5, hr0, hrk, (b3 r hrk).trans c2⟩
  · intro v hv
    have := a3 0 v hv
    cases this; rfl
  · intro i v hi hi1
    have h3 := hloc i v hi hi1
    split
    · have := r4.getLo h3 (by omega)
      rwa [show 2*i/2 = i by omega] at this
    · have := (r4.getHi h3 (by omega)).2
      rwa [show 2*i/2 = i by omega] at this

/-- Move the arguments and call. -/
theorem args_call {n args1 callee md ss envs ns rh l1 l2 dest res} {hh : Option (Nat × wordLang.prog × Nat × Nat)}
    {L : List Nat} {rh' : stackLang.prog} {hh' : Option (stackLang.prog × Nat × Nat)} {g : Nat}
    (h : SRel ac k 0 0 {wordSem.push_env envs hh s with locals := LN, locals_size := some 0} t L 0)
    (hg : args1.length - k ≤ g) (hroom : t.stack_space + g ≤ t.stack.length)
    (hcode : sptree.lookup n s.code = some (args1.length,callee,md)) (hss : ss = sptree.lookup n s.stack_size)
    (ha0 : ∀ v, args1[0]? = some v → v = .Loc l1 l2)
    (ha : ∀ (i : Nat) v, args1[i]? = some v → 1 ≤ i → if i < k then stackSem.get_var i t = some v
        else t.stack[t.stack_space + (g-1-(i-k))]? = some v) (hd : DestOK k n dest t)
    (he : (if s.clock = 0 then
        (some .TimeOut,wordSem.flush_state True {s with stack := [], stack_max := (wordSem.call_env args1 ss (wordSem.push_env envs hh s)).stack_max})
      else Aux.M12PartC.callRet ns envs rh l1 l2 hh
        (wordSem.evaluate (callee,Aux.M12PartC.callSt args1 ss envs hh s))) = (res,s1)) (hr : res ≠ some .Error)
    (ih : s.clock ≠ 0 → CC ac callee (Aux.M12PartC.callSt args1 ss envs hh s))
    (kres : ∀ s2 v ys, s.clock ≠ 0 → wordSem.evaluate (callee,Aux.M12PartC.callSt args1 ss envs hh s) = (some (.Result v ys),s2) →
      Aux.M12PartC.callRet ns envs rh l1 l2 hh (some (.Result v ys),s2) = (res,s1) →
      ∀ t1 : stackSem.state α C F, Gr t t1 → SRel ac k 0 0 s2 t1 L (ys.length-(k-1)) → RetAt k ys t1 →
        Runs ac k f f' lens s.handler res s1 rh' t1)
    (kexc : ∀ s2 v w, s.clock ≠ 0 → wordSem.evaluate (callee,Aux.M12PartC.callSt args1 ss envs hh s) = (some (.Exception v w),s2) →
      Aux.M12PartC.callRet ns envs rh l1 l2 hh (some (.Exception v w),s2) = (res,s1) →
      ∀ t1 : stackSem.state α C F, Gr t t1 →
        Good ac k 0 0 L (wordSem.push_env envs hh s).handler (some (.Exception v w)) s2 t1 →
        (hh' = none ∧ res = some (.Exception v w) ∧ Good ac k f f' lens s.handler res s1 t1) ∨
        (∃ q h1 h2, hh' = some (q,h1,h2) ∧ v = .Loc h1 h2 ∧ Runs ac k f f' lens s.handler res s1 q t1)) :
    Runs ac k f f' lens s.handler res s1 (.Seq (stack_move (args1.length-k) 0 g k (.StackAlloc (args1.length-k)))
      (.Seq .Skip (.Call (some (rh',0,l1,l2)) dest hh'))) t := by
  have hk := h.k4
  rcases Nat.lt_or_ge t.stack_space (args1.length-k) with hlt | hge
  · exact ⟨0, _, _, ev_Seq_some (args_fail (t := t) h.use_stack hlt) _, .inl ((bad_args h hcode hss hlt).call he)⟩
  · obtain ⟨T, e1, r1, c1, c2, c3, c4⟩ := args_run h hg hroom hge
    refine Runs.seq_pre e1 (Runs.seq_pre (ev_Skip T) ?_)
    have g1 : Gr t T := .of_eq c2 c1
    refine call_end r1 hcode hss ?_ (hd.regs c3) he hr ih
      (fun s2 v ys a b c t1 g => kres s2 v ys a b c t1 (g1.trans g))
      (fun s2 v w a b c t1 g => kexc s2 v w a b c t1 (g1.trans g))
    intro i v hi
    have hi1 := (List.getElem?_eq_some_iff.1 hi).1
    rcases Nat.eq_zero_or_pos i with rfl | hp
    · rw [if_pos (by omega), ha0 v hi]; exact sget_set _ _ _
    · have h1 := ha i v hi hp
      split
      · rename_i h3; rw [if_pos h3] at h1
        rw [sget_set_ne _ _ (by omega), c3 i (by omega)]; exact h1
      · rename_i h3; rw [if_neg h3] at h1
        show T.stack[T.stack_space + (args1.length-k-1-(i-k))]? = _
        rw [c4 (i-k) (by omega)]; exact h1

theorem ns_le {vs : List Nat} (hv : vs = GENLIST (fun x => 2*(x+1)) vs.length) (hk : 4 < k)
    (hm : HOL.MAX_LIST vs < 2*f'+2*k) : vs.length + 1 - k ≤ f' := by
  rcases Nat.eq_zero_or_pos vs.length with h0 | h0
  · omega
  · have : vs[vs.length-1]? = some (2*(vs.length-1+1)) := by
      conv => lhs; rw [hv]
      rw [show (GENLIST (fun x => 2*(x+1)) vs.length).length = vs.length by rw [← hv]]
      exact GENLIST_get _ _ _ (by omega)
    have := mem_le_MAX (List.mem_of_getElem? this)
    omega

theorem CC_Call_none (hy : Hyps α C F) (vs : List Nat) (live : wordLang.cutsets) (rc : wordLang.prog) (l1 l2 : Nat)
    (dest : Option Nat) (args : List Nat)
    (ih : ∀ q (t : wordSem.state α (Nat × C) F), t.termdep = s.termdep → t.clock < s.clock → CC ac q t) :
    CC ac (.Call (some (vs,live,rc,l1,l2)) dest args none) s := by
  intro k f f' res s1 t bs bs' sprog lens he hr h hp hf hc hb hl hm
  have hk := h.k4
  obtain ⟨⟨_, _, _, p1, _⟩, ⟨p2, p3, _⟩, ⟨hargs, hvs, p4, _⟩⟩ := hp
  obtain ⟨m1, _, m2⟩ := lt_max3 (show misc.max3 _ _ _ < _ from hm)
  rw [comp_Call_none] at hc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
  rw [Aux.M12PartC.ev_Call_some] at he
  rcases h1 : wordSem.get_vars args s with _ | xs <;> simp only [h1] at he
  · cases he; exact absurd rfl hr
  split at he
  · cases he; exact absurd rfl hr
  rename_i hbad
  rcases h2 : wordSem.find_code dest (.Loc l1 l2 :: xs) s.code s.stack_size with _ | ⟨args1, callee, ss⟩ <;> simp only [h2] at he
  · cases he; exact absurd rfl hr
  split at he
  · cases he; exact absurd rfl hr
  rename_i hdom
  rcases hcut : wordSem.cut_envs live s.locals with _ | envs <;> simp only [hcut] at he
  · cases he; exact absurd rfl hr
  -- the frame is not empty
  have hf0 : 0 < f' := by
    obtain ⟨n1, _⟩ := h.names_hi hcut p2
    refine Classical.byContradiction fun h0 => hdom (.inl ?_)
    funext x; apply propext
    exact ⟨fun hx => by have := n1 x hx; omega, fun hx => hx.elim⟩
  have hf1 : f = f'+1 := by have := h.f_eq; omega
  subst hf1
  have hns := ns_le hvs hk m1
  have hB1 : BM bs (wLive (asm.isa_bits ac) live bs (k,f'+1,f')).2 t := hb.left (ext_comp ac false rc _ _)
  have hB2 := hb.right (ext_wLive (asm.isa_bits ac) live bs (k,f'+1,f'))
  obtain ⟨T, n, md, _, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ := call_setup hy h hargs h1 hbad h2 hcut p2 (by omega) hB1
  have hlab : Lab (comp ac false rc (wLive (asm.isa_bits ac) live bs (k,f'+1,f')).2 (k,f'+1,f')).1 t := by
    have := (lab_seq (lab_seq (lab_seq (lab_seq hl).2).2).2).2
    exact lab_copy_ret (lab_seq (t := t) (fun x hx => this x (.inl (.inr hx)))).2
  refine q1 _ ?_
  unfold StackArgs
  dsimp only
  rw [q8]
  refine args_call q3 q5 q4 q6 q7 q10 q11 q9 he hr
    (fun h0 => ih _ _ rfl (by show s.clock - 1 < s.clock; omega)) ?_ ?_
  · intro s2 v ys h0 e2 e3 t1 g1 r1 R1
    obtain ⟨w1, w2, w3, w4, m, e0, e, xs', w5, s3, w6, w7, w8⟩ := ret_word h0 e2 e3 hr
    have w5 : s2.stack = .StackFrame m e0 e none :: xs' := w5
    unfold wordSem.pop_env at w6
    rw [w5] at w6
    dsimp only at w6
    cases w6
    obtain ⟨t2, d1, d2, d3, d4⟩ := ret_none r1 R1 w5 hf0 (dom_even h hcut w7) hvs w1 hns
      (comp ac false rc (wLive (asm.isa_bits ac) live bs (k,f'+1,f')).2 (k,f'+1,f')).1
    have g2 : Gr t t2 := (q2.trans g1).trans (.of_eq d3 d2)
    refine Runs.seq_pre (ev_Skip t1) (Runs.pre d1 ?_)
    refine Runs.hd (ih rc _ ?_ ?_ k _ _ _ _ t2 _ _ _ _ w8 hr d4 ⟨p1, p3, p4⟩ hf.1 rfl (hB2.gr g2) (hlab.gr g2) m2) w4.symm
    · exact w3
    · exact w2
  · intro s2 v w h0 e2 e3 t1 g1 g2
    cases e3
    refine .inl ⟨rfl, rfl, ?_⟩
    obtain ⟨l0, l, d1, d2, d3⟩ := g2
    refine ⟨l0, l, ?_, d2, d3⟩
    have := exc_word_none e2
    rw [← state_rel_IMP_LENGTH (srel_iff.2 h)] at this
    rw [← LASTN_cons f' this]
    exact d1

theorem CC_Call_some (hy : Hyps α C F) (vs : List Nat) (live : wordLang.cutsets) (rc : wordLang.prog) (l1 l2 : Nat)
    (dest : Option Nat) (args : List Nat) (v0 : Nat) (hc0 : wordLang.prog) (h1 h2 : Nat)
    (ih : ∀ q (t : wordSem.state α (Nat × C) F), t.termdep = s.termdep → t.clock < s.clock → CC ac q t) :
    CC ac (.Call (some (vs,live,rc,l1,l2)) dest args (some (v0,hc0,h1,h2))) s := by
  intro k f f' res s1 t bs bs' sprog lens he hr h hp hf hc hb hl hm
  have hk := h.k4
  obtain ⟨⟨_, _, _, p1, _, p5⟩, ⟨p2, p3, p6⟩, ⟨hargs, hvs, p4, p7, p8⟩⟩ := hp
  subst p7
  obtain ⟨_, m0, m3⟩ := lt_max3 (show misc.max3 _ _ _ < _ from hm)
  obtain ⟨m1, _, m2⟩ := lt_max3 (show misc.max3 _ _ _ < _ from m0)
  rw [comp_Call_some] at hc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
  rw [Aux.M12PartC.ev_Call_some] at he
  rcases hv : wordSem.get_vars args s with _ | xs <;> simp only [hv] at he
  · cases he; exact absurd rfl hr
  split at he
  · cases he; exact absurd rfl hr
  rename_i hbad
  rcases hfc : wordSem.find_code dest (.Loc l1 l2 :: xs) s.code s.stack_size with _ | ⟨args1, callee, ss⟩ <;> simp only [hfc] at he
  · cases he; exact absurd rfl hr
  split at he
  · cases he; exact absurd rfl hr
  rename_i hdom
  rcases hcut : wordSem.cut_envs live s.locals with _ | envs <;> simp only [hcut] at he
  · cases he; exact absurd rfl hr
  have hf0 : 0 < f' := by
    obtain ⟨n1, _⟩ := h.names_hi hcut p2
    refine Classical.byContradiction fun h0 => hdom (.inl ?_)
    funext x; apply propext
    exact ⟨fun hx => by have := n1 x hx; omega, fun hx => hx.elim⟩
  have hf1 : f = f'+1 := by have := h.f_eq; omega
  subst hf1
  have hns := ns_le hvs hk m1
  have x1 := ext_wLive (asm.isa_bits ac) live bs (k,f'+1,f')
  have x2 := ext_comp ac false rc (wLive (asm.isa_bits ac) live bs (k,f'+1,f')).2 (k,f'+1,f')
  have x3 := ext_comp ac false hc0 (comp ac false rc (wLive (asm.isa_bits ac) live bs (k,f'+1,f')).2 (k,f'+1,f')).2 (k,f'+1,f')
  have hB1 := hb.left (x2.trans x3)
  have hB2 := (hb.right x1).left x3
  have hB3 := hb.right (x1.trans x2)
  obtain ⟨T, n, md, _, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ := call_setup hy h hargs hv hbad hfc hcut p2 (by omega) hB1
  have hlab := (lab_seq (lab_seq (lab_seq (lab_seq (lab_seq hl).2).2).2).2).2
  have hlab1 : Lab (comp ac false rc (wLive (asm.isa_bits ac) live bs (k,f'+1,f')).2 (k,f'+1,f')).1 t :=
    (lab_seq (lab_seq (lab_seq (lab_copy_ret (lab_seq (t := t) (fun x hx => hlab x (.inl (.inr hx)))).2)).2).2).2
  have hlab2 : Lab (comp ac false hc0 (comp ac false rc (wLive (asm.isa_bits ac) live bs (k,f'+1,f')).2 (k,f'+1,f')).2 (k,f'+1,f')).1 t :=
    fun x hx => hlab x (.inr (.inr hx))
  have hlab3 : stackSem.loc_check (α := metadata) t.code (h1,h2) := hlab _ (.inr (.inl rfl))
  refine q1 _ ?_
  unfold StackHandlerArgs StackArgs handler_slots
  dsimp only
  rw [q8]
  rcases Nat.lt_or_ge T.stack_space 3 with hlt | hge
  · refine ⟨0, _, _, ev_Seq_some (ev_Seq_some (ev_StackAlloc_fail (s := T) q3.use_stack hlt) _) _, .inl ((bad_push q3 hlt).call he)⟩
  obtain ⟨T2, u1, u2, ⟨x, y, z, u3⟩, u4, u5, u6, u7⟩ := PushHandler_sim (f := f'+1) (x''0 := 2) (x''1 := hc0) (x''2 := h1) (x''3 := h2)
    hge q3 (q2.loc hlab3)
  have g0 : Gr T T2 := by
    have := ev_gr (PushHandler false h1 h2 (k,f'+1,f')) T
    rw [u1] at this; exact this
  refine Runs.seq_pre u1 ?_
  refine args_call (g := f'+1+3) u7 (by omega) (by omega) q6 q7 q10 ?_ (q9.regs u4) he hr
    (fun h0 => ih _ _ rfl (by show s.clock - 1 < s.clock; omega)) ?_ ?_
  · intro i w hi hp
    have hi1 := (List.getElem?_eq_some_iff.1 hi).1
    have h3 := q11 i w hi hp
    split
    · rename_i h4; rw [if_pos h4] at h3; rw [u4 i (by omega)]; exact h3
    · rename_i h4; rw [if_neg h4] at h3
      have u3 : List.drop T2.stack_space T2.stack = x :: y :: z :: List.drop T.stack_space T.stack := u3
      rw [← List.getElem?_drop, u3, show f'+1+3-1-(i-k) = (f'+1-1-(i-k)) + 1 + 1 + 1 by omega,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_drop]
      exact h3
  · intro s2 v ys h0 e2 e3 t1 g1 r1 R1
    obtain ⟨w1, w2, w3, w4, m, e0, e, xs', w5, s3, w6, w7, w8⟩ := ret_word h0 e2 e3 hr
    have w5 : s2.stack = .StackFrame m e0 e (some (s.handler,h1,h2)) :: xs' := w5
    unfold wordSem.pop_env at w6
    rw [w5] at w6
    dsimp only at w6
    cases w6
    obtain ⟨t2, d1, d2, d3, d4⟩ := ret_some r1 R1 w5 hf0 (dom_even h hcut w7) hvs w1 hns
      (comp ac false rc (wLive (asm.isa_bits ac) live bs (k,f'+1,f')).2 (k,f'+1,f')).1
    have g2 : Gr t t2 := ((q2.trans g0).trans g1).trans (.of_eq d3 d2)
    refine Runs.seq_pre (ev_Skip t1) (Runs.pre d1 ?_)
    refine Runs.hd (ih rc _ ?_ ?_ k _ _ _ _ t2 _ _ _ _ w8 hr d4 ⟨p1, p3, p4⟩ hf.1 rfl (hB2.gr g2) (hlab1.gr g2) m2) rfl
    · exact w3
    · exact w2
  · intro s2 v w h0 e2 e3 t1 g1 g2
    simp only [Aux.M12PartC.callRet] at e3
    split at e3
    · cases e3; exact absurd rfl hr
    rename_i w1
    split at e3
    rotate_left
    · cases e3; exact absurd rfl hr
    rename_i w2
    refine .inr ⟨_, h1, h2, rfl, Classical.byContradiction w1, ?_⟩
    obtain ⟨l0, l, d1, d2, d3⟩ := g2
    have hL : LASTN (s.stack.length+1) (f'::lens) = f'::lens :=
      LASTN_all (by rw [List.length_cons, state_rel_IMP_LENGTH (srel_iff.2 h)]; omega)
    have d4 := exc_back d1 hL d2 d3 hf0 (dom_even h hcut w2)
    have g3 : Gr t t1 := (q2.trans g0).trans g1
    have c := Aux.M12PartC.evaluate_ck callee (Aux.M12PartC.callSt args1 ss envs (some (2,hc0,h1,h2)) s)
    rw [e2] at c
    obtain ⟨c1, c2⟩ := c
    have c1 : s2.clock ≤ s.clock - 1 := c1
    exact (ih hc0 (wordSem.set_var 2 w s2) c2 (by show s2.clock < s.clock; omega) k _ _ _ _ t1 _ _ _ _ e3 hr d4
      ⟨p5, p6, p8⟩ hf.2 rfl (hB3.gr g3) (hlab2.gr g3) m3).hd (exc_word_some e2).symm

end
end Aux.M13PartM
