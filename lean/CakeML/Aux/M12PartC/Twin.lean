import CakeML.Aux.M12PartC.TraceList

/-! Two runs of a program from states that differ in clock and oracles, with their traces. -/

open Classical
noncomputable section
namespace Aux.M12PartC
open wordSem wordLang

abbrev Tr := List (List Prop)
abbrev PO := Nat → Nat → Prop
abbrev CO (C : Type) := Nat → C × List (Nat × Nat × prog × backend_common.metadata)
abbrev RS (α C F : Type) := Option (result α) × state α C F
abbrev PR (α : Type) := (HOL.word α → word_loc α) → HOL.set (HOL.word α) →
  HOL.fmap stackLang.store_name (word_loc α) → HOL.word α → HOL.word α → Prop

variable {α C F : Type}

/-- The trace of the part of a returning call after the callee. -/
def trRet (T : prog → state α C F → Tr) (ns : List Nat)
    (envs : HOL.num_map (word_loc α) × HOL.num_map (word_loc α)) (rh : prog) (l1 l2 : Nat)
    (handler : Option (Nat × prog × Nat × Nat)) (r : RS α C F) (b1 : Tr) : Tr :=
  match r with
  | (some (.Result x ys),s2) =>
      if x ≠ .Loc l1 l2 ∨ ys.length ≠ ns.length then b1 else
      match pop_env s2 with
      | none => b1
      | some s1 =>
          if sptree.domain s1.locals = HOL.UNION (sptree.domain envs.1) (sptree.domain envs.2) then
            ea b1 (T rh (set_vars ns ys s1))
          else b1
  | (some (.Exception x y),s2) =>
      match handler with
      | none => b1
      | some (n',h,l1',l2') =>
          if x ≠ .Loc l1' l2' ∨ sptree.domain s2.locals ≠
              HOL.UNION (sptree.domain envs.1) (sptree.domain envs.2) then b1
          else ea b1 (T h (set_var n' y s2))
  | _ => b1

/-- The equations of `wordProps.ptr_eq_trace`. -/
structure TrOK (T : prog → state α C F → Tr) : Prop where
  leaf : ∀ p s, isLeaf p → T p s = [[]]
  tick : ∀ s, T .Tick s = [[]]
  locv : ∀ r l s, T (.LocValue r l) s = [[]]
  ptreq : ∀ a b c d e s, T (.PtrEq a b c d e) s =
    match get_var b s, get_var c s with
    | some (.Word w1), some (.Word w2) => [[w1 = w2]]
    | _, _ => [[]]
  install : ∀ a b c d e n s, T (.Install a b c d e n) s =
    if (evaluate (.Install a b c d e n,s)).1 = none then [[],[]] else [[]]
  mt : ∀ p s, T (.MustTerminate p) s = if s.termdep = 0 then [[]] else
    T p {s with clock := MustTerminate_limit α, termdep := s.termdep - 1}
  seq : ∀ p q s, T (.Seq p q) s = if (evaluate (p,s)).1 = none
    then ea (T p s) (T q (evaluate (p,s)).2) else T p s
  ite : ∀ c r ri p q s, T (.If c r ri p q) s =
    match get_var r s, get_var_imm ri s with
    | some x, some y =>
        match word_cmp c x y with
        | some b => if b then T p s else T q s
        | none => [[]]
    | _, _ => [[]]
  loop : ∀ names body exits s, T (.Loop names body exits) s =
    match cut_env (names,HOL.LN) s.locals with
    | none => [[]]
    | some env =>
        if cont_loop (evaluate (body,{s with locals := env})).1 ∧
            (evaluate (body,{s with locals := env})).2.clock ≠ 0 then
          ea (T body {s with locals := env})
            (T (.Loop names body exits) (dec_clock (evaluate (body,{s with locals := env})).2))
        else T body {s with locals := env}
  calln : ∀ dest args handler s, T (.Call none dest args handler) s =
    match get_vars args s with
    | none => [[]]
    | some xs =>
        if bad_dest_args dest args then [[]] else
        match find_code dest xs s.code s.stack_size with
        | none => [[]]
        | some (args1,callee,ss) =>
            if handler = none ∧ s.clock ≠ 0 then T callee (call_env args1 ss (dec_clock s)) else [[]]
  calls : ∀ ns names rh l1 l2 dest args handler s,
    T (.Call (some (ns,names,rh,l1,l2)) dest args handler) s =
    match get_vars args s with
    | none => [[]]
    | some xs =>
        if bad_dest_args dest args then [[]] else
        match find_code dest (.Loc l1 l2 :: xs) s.code s.stack_size with
        | none => [[]]
        | some (args1,callee,ss) =>
            if sptree.domain names.1 = HOL.EMPTY ∨ ¬ HOL.ALL_DISTINCT ns then [[]] else
            match cut_envs names s.locals with
            | none => [[]]
            | some envs =>
                if s.clock = 0 then [[]] else
                trRet T ns envs rh l1 l2 handler (evaluate (callee,callSt args1 ss envs handler s))
                  (T callee (callSt args1 ss envs handler s))

theorem trRet_ne (T : prog → state α C F → Tr) (ns : List Nat)
    (envs : HOL.num_map (word_loc α) × HOL.num_map (word_loc α)) (rh : prog) (l1 l2 : Nat)
    (handler : Option (Nat × prog × Nat × Nat)) (r : RS α C F) (b1 : Tr) (h : b1 ≠ []) :
    trRet T ns envs rh l1 l2 handler r b1 ≠ [] := by
  unfold trRet
  repeat' split
  all_goals first | exact h | exact ea_ne _ _

theorem T_ne {T : prog → state α C F → Tr} (hT : TrOK T) (p : prog) (s : state α C F) :
    T p s ≠ [] := by
  have one : ([[]] : Tr) ≠ [] := by simp
  induction p, s using ev_ind with
  | leaf p s h => rw [hT.leaf p s h]; exact one
  | tick s => rw [hT.tick]; exact one
  | locv r l s => rw [hT.locv]; exact one
  | install a b c d e n s => rw [hT.install]; split <;> simp
  | ptreq a b c d e s => rw [hT.ptreq]; split <;> simp
  | mt p s ih => rw [hT.mt]; split; exact one; exact ih ‹_›
  | seq p q s ih1 ih2 => rw [hT.seq]; split; exact ea_ne _ _; exact ih1
  | ite c r ri p q s ih1 ih2 =>
    rw [hT.ite]
    repeat' split
    all_goals first | exact one | exact ih1 | exact ih2
  | loop names body exits s ih1 ih2 =>
    rw [hT.loop]
    split
    · exact one
    · split
      · exact ea_ne _ _
      · exact ih1 _
  | call ret dest args handler s ih =>
    rcases ret with _ | ⟨ns, names, rh, l1, l2⟩
    · rw [hT.calln]
      split
      · exact one
      split
      · exact one
      split
      · exact one
      split
      · rename_i h
        exact ih _ _ rfl (by have := h.2; show s.clock - 1 < s.clock; omega)
      · exact one
    · rw [hT.calls]
      split
      · exact one
      split
      · exact one
      split
      · exact one
      split
      · exact one
      split
      · exact one
      split
      · exact one
      · exact trRet_ne _ _ _ _ _ _ _ _ _ (ih _ _ rfl (by show s.clock - 1 < s.clock; omega))

/-- The change of state between the two runs. -/
def ov (k : Nat) (o : Option PO → Option PO) (c : CO C → CO C) (s : state α C F) : state α C F :=
  { s with clock := s.clock + k, ptr_eq_oracle := o s.ptr_eq_oracle,
           compile_oracle := c s.compile_oracle }

/-- A two-run property: `J x B1 a1 B2 a2` relates results and traces of the two runs. -/
structure Twin (α C F : Type) where
  X : Type
  k : Nat
  o : X → Option PO → Option PO
  c : X → CO C → CO C
  S : X → CO C → Option PO → PR α → Prop
  K : X → Tr → X → Prop
  J : X → RS α C F → Tr → RS α C F → Tr → Prop

def Twin.f (W : Twin α C F) (x : W.X) (s : state α C F) : state α C F := ov W.k (W.o x) (W.c x) s
def Twin.side (W : Twin α C F) (x : W.X) (s : state α C F) : Prop :=
  W.S x s.compile_oracle s.ptr_eq_oracle s.ptr_eq_rel

/-- `O, o` is a continuation of the run `B, a`. -/
def ext (B : RS α C F) (a : Tr) (O : RS α C F) (o : Tr) : Prop :=
  (B.1 = some .Error ∨ B.1 = some .TimeOut → O = B ∧ o = a) ∧ (o = a ∨ ∃ c, c ≠ [] ∧ o = ea a c)

/-- the end of `MustTerminate` -/
def mtO (s : state α C F) (B : RS α C F) : RS α C F :=
  if B.1 = some .TimeOut then (some .Error,s)
  else (B.1, {B.2 with clock := s.clock, termdep := s.termdep})

structure TwinOK (W : Twin α C F) : Prop where
  unit : ∀ x, W.K x [[]] x
  ret : ∀ x a y r t, a ≠ [] → W.K x a y → W.side y t → W.J x (r,t) a (r, W.f y t) a
  tmo : ∀ x a y t O2 o2, a ≠ [] → W.K x a y → W.side y t →
    (O2 = (some .TimeOut, W.f y t) ∧ o2 = a ∨ W.k ≠ 0 ∧ tpf a o2) → W.J x (some .TimeOut, t) a O2 o2
  bind : ∀ x B1 a1 B2 a2 O1 o1 O2 o2, a1 ≠ [] → a2 ≠ [] → W.J x B1 a1 B2 a2 →
    ext B1 a1 O1 o1 → ext B2 a2 O2 o2 →
    (∀ y, W.K x a1 y → W.side y B1.2 → B2 = (B1.1, W.f y B1.2) → a2 = a1 → W.J x O1 o1 O2 o2) →
    W.J x O1 o1 O2 o2
  cons : ∀ x a y C1 c1 C2 c2, a ≠ [] → c1 ≠ [] → c2 ≠ [] → W.K x a y → W.J y C1 c1 C2 c2 →
    W.J x C1 (ea a c1) C2 (ea a c2)
  mt : (W.k = 0 ∧ ∀ x s B1 a1 B2 a2, W.side x s → W.J x B1 a1 B2 a2 →
      W.J x (mtO s B1) a1 (mtO (W.f x s) B2) a2) ∨
    ((∀ x s, W.f x s = sh W.k 0 s) ∧ (∀ x t, W.side x t) ∧ ∀ x a, W.K x a x)

theorem pop_side (W : Twin α C F) (y : W.X) {s t : state α C F} (h : pop_env s = some t)
    (hs : W.side y s) : W.side y t := by
  unfold pop_env at h
  split at h
  · cases h; exact hs
  · cases h; exact hs
  · cases h

theorem pop_f (W : Twin α C F) (y : W.X) (s : state α C F) :
    pop_env (W.f y s) = (pop_env s).map (W.f y) := by
  unfold pop_env
  simp only [show (W.f y s).stack = s.stack from rfl]
  split <;> rfl

theorem dec_f (W : Twin α C F) (y : W.X) (s : state α C F) (h : s.clock ≠ 0) :
    dec_clock (W.f y s) = W.f y (dec_clock s) := by
  have : s.clock + W.k - 1 = s.clock - 1 + W.k := by omega
  simp only [dec_clock, Twin.f, ov, this]

theorem callSt_f (W : Twin α C F) (y : W.X) (args : List (word_loc α)) (ss : Option Nat)
    (envs : HOL.num_map (word_loc α) × HOL.num_map (word_loc α))
    (h : Option (Nat × prog × Nat × Nat)) (s : state α C F) (h0 : s.clock ≠ 0) :
    callSt args ss envs h (W.f y s) = W.f y (callSt args ss envs h s) := by
  unfold callSt
  rw [dec_f W y s h0]
  rfl

/-! ### Continuations -/

theorem ext_same (B : RS α C F) (a : Tr) (φ : Option (result α) → Option (result α))
    (h1 : φ (some .Error) = some .Error) (h2 : φ (some .TimeOut) = some .TimeOut) :
    ext B a (φ B.1, B.2) a := by
  refine ⟨fun h => ⟨?_, rfl⟩, Or.inl rfl⟩
  obtain ⟨r, t⟩ := B
  rcases h with h | h <;> (dsimp only at h; subst h; dsimp only)
  · rw [h1]
  · rw [h2]

theorem ext_seq (B C1 : RS α C F) (a c : Tr) (hc : c ≠ []) :
    ext B a (if B.1 = none then C1 else B) (if B.1 = none then ea a c else a) := by
  by_cases h : B.1 = none
  · refine ⟨fun h' => ?_, Or.inr ⟨c, hc, if_pos h⟩⟩
    rw [h] at h'; rcases h' with h' | h' <;> cases h'
  · rw [if_neg h, if_neg h]; exact ⟨fun _ => ⟨rfl, rfl⟩, Or.inl rfl⟩

/-- the end of a loop round -/
def lpO (names exits : HOL.num_set) (body : prog) (B : RS α C F) : RS α C F :=
  if cont_loop B.1 then
    if B.2.clock = 0 then (some .TimeOut,flush_state True B.2)
    else evaluate (.Loop names body exits,dec_clock B.2)
  else if B.1 = some (.Break 0) then
    match cut_state (exits,HOL.LN) B.2 with
    | none => (some .Error,B.2)
    | some s2 => (none,s2)
  else (exit_loop B.1,B.2)

def lpT (T : prog → state α C F → Tr) (names exits : HOL.num_set) (body : prog) (B : RS α C F)
    (a : Tr) : Tr :=
  if cont_loop B.1 ∧ B.2.clock ≠ 0 then ea a (T (.Loop names body exits) (dec_clock B.2)) else a

theorem ext_lp {T : prog → state α C F → Tr} (hT : TrOK T) (names exits : HOL.num_set) (body : prog)
    (B : RS α C F) (a : Tr) : ext B a (lpO names exits body B) (lpT T names exits body B a) := by
  obtain ⟨r, t⟩ := B
  refine ⟨fun h => ?_, ?_⟩
  · rcases h with h | h <;> (dsimp only at h; subst h)
    · refine ⟨?_, if_neg (fun h => h.1)⟩
      have n1 : ¬ cont_loop (some .Error : Option (result α)) := fun h => h
      have n2 : (some .Error : Option (result α)) ≠ some (.Break 0) := fun h => by cases h
      exact (if_neg n1).trans (if_neg n2)
    · refine ⟨?_, if_neg (fun h => h.1)⟩
      have n1 : ¬ cont_loop (some .TimeOut : Option (result α)) := fun h => h
      have n2 : (some .TimeOut : Option (result α)) ≠ some (.Break 0) := fun h => by cases h
      exact (if_neg n1).trans (if_neg n2)
  · unfold lpT
    split
    · exact Or.inr ⟨_, T_ne hT _ _, rfl⟩
    · exact Or.inl rfl

theorem ext_ret {T : prog → state α C F → Tr} (hT : TrOK T) (ns : List Nat)
    (envs : HOL.num_map (word_loc α) × HOL.num_map (word_loc α)) (rh : prog) (l1 l2 : Nat)
    (handler : Option (Nat × prog × Nat × Nat)) (B : RS α C F) (a : Tr) :
    ext B a (callRet ns envs rh l1 l2 handler B) (trRet T ns envs rh l1 l2 handler B a) := by
  obtain ⟨r, t⟩ := B
  refine ⟨fun h => ?_, ?_⟩
  · rcases h with h | h <;> (dsimp only at h; subst h; exact ⟨rfl, rfl⟩)
  · unfold trRet
    repeat' split
    all_goals first | exact Or.inl rfl | exact Or.inr ⟨_, T_ne hT _ _, rfl⟩

/-- the result of a tail call -/
def bfr (r : Option (result α)) : Option (result α) := if bad_fun_return r then some .Error else r

theorem bfr_err : bfr (some .Error : Option (result α)) = some .Error := by unfold bfr; split <;> rfl

theorem bfr_tmo : bfr (some .TimeOut : Option (result α)) = some .TimeOut := if_neg (fun h => h)

/-! ### The induction -/

theorem twin {T : prog → state α C F → Tr} (hT : TrOK T) (W : Twin α C F) (hW : TwinOK W)
    (hinst : ∀ x a b c d e n s, W.side x s →
      W.J x (evaluate (.Install a b c d e n,s)) (T (.Install a b c d e n) s)
        (evaluate (.Install a b c d e n,W.f x s)) (T (.Install a b c d e n) (W.f x s)))
    (hptr : ∀ x a b c d e s, W.side x s →
      W.J x (evaluate (.PtrEq a b c d e,s)) (T (.PtrEq a b c d e) s)
        (evaluate (.PtrEq a b c d e,W.f x s)) (T (.PtrEq a b c d e) (W.f x s)))
    (p : prog) (s : state α C F) : ∀ x, W.side x s →
      W.J x (evaluate (p,s)) (T p s) (evaluate (p,W.f x s)) (T p (W.f x s)) := by
  have one : ([[]] : Tr) ≠ [] := by simp
  have triv : ∀ x r (t : state α C F), W.side x t → W.J x (r,t) [[]] (r,W.f x t) [[]] :=
    fun x r t h => hW.ret x _ x r t one (hW.unit x) h
  have tmo0 : ∀ x (t : state α C F) O2 o2, W.side x t →
      (O2 = (some .TimeOut, W.f x t) ∧ o2 = [[]] ∨ W.k ≠ 0 ∧ o2 ≠ []) →
      W.J x (some .TimeOut, t) [[]] O2 o2 := by
    intro x t O2 o2 h h'
    refine hW.tmo x _ x t O2 o2 one (hW.unit x) h ?_
    rcases h' with h' | ⟨h1, h2⟩
    · exact Or.inl h'
    · refine Or.inr ⟨h1, ?_⟩
      obtain ⟨c, ys, rfl⟩ := ne_cons h2
      exact (tpf_iff _ _).2 (Or.inr ⟨[], [], c, ys, rfl, rfl, List.nil_prefix⟩)
  induction p, s using ev_ind with
  | leaf p s h =>
    intro x hx
    rw [hT.leaf _ _ h, hT.leaf _ _ h, leaf_form p s h, leaf_form p (W.f x s) h]
    exact triv x _ (lfB s (evaluate (p,lfN s)).2) hx
  | tick s =>
    intro x hx
    by_cases h0 : s.clock = 0
    · rw [show evaluate (.Tick,s) = (some .TimeOut,flush_state True s) from by
        simp only [evaluate, if_pos h0], hT.tick, hT.tick]
      refine tmo0 x _ _ _ (by rw [flush_true]; exact hx) ?_
      by_cases hk : W.k = 0
      · left
        have : (W.f x s).clock = 0 := by show s.clock + W.k = 0; omega
        simp only [evaluate, if_pos this, flush_true]
        exact ⟨rfl, trivial⟩
      · exact Or.inr ⟨hk, one⟩
    · have : (W.f x s).clock ≠ 0 := by show s.clock + W.k ≠ 0; omega
      simp only [evaluate, if_neg h0, if_neg this, hT.tick, dec_f W x s h0]
      exact triv x _ (dec_clock s) hx
  | locv r l s =>
    intro x hx
    simp only [evaluate, hT.locv, show (W.f x s).code = s.code from rfl]
    split
    · exact triv x _ (set_var r (.Loc l 0) s) hx
    · exact triv x _ s hx
  | install a b c d e n s => intro x hx; exact hinst x a b c d e n s hx
  | ptreq a b c d e s => intro x hx; exact hptr x a b c d e s hx
  | mt p s ih =>
    intro x hx
    rw [ev_MT, ev_MT p (W.f x s), hT.mt, hT.mt, show (W.f x s).termdep = s.termdep from rfl]
    by_cases h0 : s.termdep = 0
    · simp only [if_pos h0]; exact triv x _ s hx
    simp only [if_neg h0]
    rcases hW.mt with ⟨hk, h⟩ | ⟨h1, h2, h3⟩
    · have e : ({W.f x s with clock := MustTerminate_limit α, termdep := s.termdep - 1} : state α C F) =
          W.f x {s with clock := MustTerminate_limit α, termdep := s.termdep - 1} := by
        simp only [Twin.f, ov, hk, Nat.add_zero]
      rw [e]
      exact h x s _ _ _ _ hx (ih h0 x hx)
    · have e : ({W.f x s with clock := MustTerminate_limit α, termdep := s.termdep - 1} : state α C F) =
          {s with clock := MustTerminate_limit α, termdep := s.termdep - 1} := by rw [h1]; rfl
      rw [e]
      have hne := T_ne hT p {s with clock := MustTerminate_limit α, termdep := s.termdep - 1}
      revert hne
      generalize T p {s with clock := MustTerminate_limit α, termdep := s.termdep - 1} = a
      generalize evaluate (p,{s with clock := MustTerminate_limit α, termdep := s.termdep - 1}) = B
      intro hne
      by_cases hB : B.1 = some .TimeOut
      · simp only [if_pos hB]; exact hW.ret x a x _ s hne (h3 x a) (h2 _ _)
      · simp only [if_neg hB]
        have := hW.ret x a x B.1 {B.2 with clock := s.clock, termdep := s.termdep} hne (h3 x a) (h2 _ _)
        rw [h1] at this ⊢
        exact this
  | seq p q s ih1 ih2 =>
    intro x hx
    have ck := evaluate_ck p s
    rw [ev_Seq, ev_Seq p q (W.f x s), hT.seq, hT.seq]
    refine hW.bind x _ _ _ _ _ _ _ _ (T_ne hT _ _) (T_ne hT _ _) (ih1 x hx)
      (ext_seq _ _ _ _ (T_ne hT _ _)) (ext_seq _ _ _ _ (T_ne hT _ _)) ?_
    intro y hK hy e1 e2
    rw [e1, e2]
    by_cases h : (evaluate (p,s)).1 = none
    · simp only [if_pos h]
      exact hW.cons x _ y _ _ _ _ (T_ne hT _ _) (T_ne hT _ _) (T_ne hT _ _) hK (ih2 _ ck.2 ck.1 y hy)
    · simp only [if_neg h]
      exact hW.ret x _ y _ _ (T_ne hT _ _) hK hy
  | ite c r ri p q s ih1 ih2 =>
    intro x hx
    rw [ev_If, ev_If c r ri p q (W.f x s), hT.ite, hT.ite]
    have e1 : get_var r (W.f x s) = get_var r s := rfl
    have e2 : get_var_imm ri (W.f x s) = get_var_imm ri s := by cases ri <;> rfl
    rw [e1, e2]
    cases get_var r s with
    | none => exact triv x _ s hx
    | some u =>
    cases get_var_imm ri s with
    | none => exact triv x _ s hx
    | some v =>
    dsimp only
    cases word_cmp c u v with
    | none => exact triv x _ s hx
    | some h =>
    dsimp only
    by_cases h : h
    · simp only [if_pos h]; exact ih1 x hx
    · simp only [if_neg h]; exact ih2 x hx
  | loop names body exits s ih1 ih2 =>
    intro x hx
    rw [ev_Loop, ev_Loop _ _ _ (W.f x s), hT.loop, hT.loop, show (W.f x s).locals = s.locals from rfl]
    cases cut_env (names,HOL.LN) s.locals with
    | none => exact triv x _ s hx
    | some env =>
    have ih := ih1 env x hx
    have ck := evaluate_ck body {s with locals := env}
    have n1 := T_ne hT body {s with locals := env}
    have n2 := T_ne hT body (W.f x {s with locals := env})
    show W.J x (lpO names exits body (evaluate (body,{s with locals := env})))
      (lpT T names exits body (evaluate (body,{s with locals := env})) (T body {s with locals := env}))
      (lpO names exits body (evaluate (body,W.f x {s with locals := env})))
      (lpT T names exits body (evaluate (body,W.f x {s with locals := env})) (T body (W.f x {s with locals := env})))
    refine hW.bind x _ _ _ _ _ _ _ _ n1 n2 ih (ext_lp hT _ _ _ _ _) (ext_lp hT _ _ _ _ _) ?_
    intro y hK hy e1 e2
    rw [e1, e2]
    have ck1 : (evaluate (body,{s with locals := env})).2.clock ≤ s.clock := ck.1
    have ck2 : (evaluate (body,{s with locals := env})).2.termdep = s.termdep := ck.2
    clear ih e1 e2 n2 ck
    revert hK n1
    generalize T body {s with locals := env} = a
    generalize evaluate (body,{s with locals := env}) = B at hy ck1 ck2
    obtain ⟨r, t⟩ := B
    intro n1 hK
    dsimp only at hy ck1 ck2 ⊢
    unfold lpO lpT
    dsimp only
    by_cases hc : cont_loop r
    · by_cases h0 : t.clock = 0
      · rw [if_pos hc, if_pos h0, if_neg (fun h => h.2 h0)]
        refine hW.tmo x a y _ _ _ n1 hK (by rw [flush_true]; exact hy) ?_
        by_cases hk : W.k = 0
        · have h0' : (W.f y t).clock = 0 := by show t.clock + W.k = 0; omega
          rw [if_pos hc, if_pos h0', if_neg (fun h => h.2 h0'), flush_true, flush_true]
          exact Or.inl ⟨rfl, rfl⟩
        · refine Or.inr ⟨hk, ?_⟩
          split
          · exact tpf_ea n1 (T_ne hT _ _)
          · exact tpf_refl _
      · have h0' : (W.f y t).clock ≠ 0 := by show t.clock + W.k ≠ 0; omega
        rw [if_pos hc, if_neg h0, if_pos ⟨hc, h0⟩, if_pos hc, if_neg h0', if_pos ⟨hc, h0'⟩, dec_f W y t h0]
        exact hW.cons x a y _ _ _ _ n1 (T_ne hT _ _) (T_ne hT _ _) hK
          (ih2 _ (dec_clock t) ck2 (by show t.clock - 1 < s.clock; omega) y hy)
    · have hcn : ∀ q : Prop, ¬ (cont_loop r ∧ q) := fun _ h => hc h.1
      rw [if_neg hc, if_neg (hcn _), if_neg hc, if_neg (hcn _)]
      by_cases hb : r = some (.Break 0)
      · rw [if_pos hb, if_pos hb]
        unfold cut_state
        rw [show (W.f y t).locals = t.locals from rfl]
        cases cut_env (exits,HOL.LN) t.locals with
        | none => exact hW.ret x a y _ t n1 hK hy
        | some e => exact hW.ret x a y none {t with locals := e} n1 hK hy
      · rw [if_neg hb, if_neg hb]
        exact hW.ret x a y _ t n1 hK hy
  | call ret dest args handler s ih =>
    intro x hx
    have hg : get_vars args (W.f x s) = get_vars args s := get_vars_congr2 _ _ _ rfl
    rcases ret with _ | ⟨ns, names, rh, l1, l2⟩
    · rw [ev_Call_none, ev_Call_none _ _ _ (W.f x s), hT.calln, hT.calln, hg,
        show (W.f x s).code = s.code from rfl, show (W.f x s).stack_size = s.stack_size from rfl]
      cases get_vars args s with
      | none => exact triv x _ s hx
      | some ws =>
      dsimp only
      by_cases hb : bad_dest_args dest args
      · simp only [if_pos hb]; exact triv x _ s hx
      simp only [if_neg hb]
      cases find_code dest ws s.code s.stack_size with
      | none => exact triv x _ s hx
      | some fc =>
      obtain ⟨args1, callee, ss⟩ := fc
      dsimp only
      by_cases hh : handler = none
      · by_cases h0 : s.clock = 0
        · rw [if_pos hh, if_pos h0, if_neg (fun h => h.2 h0)]
          refine tmo0 x _ _ _ (by rw [flush_true]; exact hx) ?_
          by_cases hk : W.k = 0
          · left
            have : (W.f x s).clock = 0 := by show s.clock + W.k = 0; omega
            rw [if_pos hh, if_pos this, if_neg (fun h => h.2 this), flush_true, flush_true]
            exact ⟨rfl, rfl⟩
          · refine Or.inr ⟨hk, ?_⟩
            split
            · exact T_ne hT _ _
            · exact one
        · have h0' : (W.f x s).clock ≠ 0 := by show s.clock + W.k ≠ 0; omega
          have c1 : handler = none ∧ s.clock ≠ 0 := ⟨hh, h0⟩
          have c2 : handler = none ∧ (W.f x s).clock ≠ 0 := ⟨hh, h0'⟩
          rw [if_pos hh, if_neg h0, if_pos c1, if_pos hh, if_neg h0', if_pos c2,
            dec_f W x s h0]
          have IH := ih callee (call_env args1 ss (dec_clock s)) rfl
            (by show s.clock - 1 < s.clock; omega) x hx
          have key : ∀ B : RS α C F, (if bad_fun_return B.1 then (some .Error, B.2) else B) =
              (bfr B.1, B.2) := by
            intro B; unfold bfr; split <;> rfl
          rw [key (evaluate (callee,call_env args1 ss (dec_clock s))),
            key (evaluate (callee,call_env args1 ss (W.f x (dec_clock s))))]
          have n1 := T_ne hT callee (call_env args1 ss (dec_clock s))
          refine hW.bind x _ _ _ _ _ _ _ _ n1 (T_ne hT _ _) IH
            (ext_same _ _ bfr bfr_err bfr_tmo) (ext_same _ _ bfr bfr_err bfr_tmo) ?_
          intro y hK hy e1 e2
          show W.J x _ _ (bfr (evaluate (callee,W.f x (call_env args1 ss (dec_clock s)))).1,
            (evaluate (callee,W.f x (call_env args1 ss (dec_clock s)))).2)
            (T callee (W.f x (call_env args1 ss (dec_clock s))))
          rw [e1, e2]
          exact hW.ret x _ y (bfr (evaluate (callee,call_env args1 ss (dec_clock s))).1) _ n1 hK hy
      · rw [if_neg hh, if_neg (fun h => hh h.1), if_neg hh, if_neg (fun h => hh h.1)]
        exact triv x _ s hx
    · rw [ev_Call_some, ev_Call_some _ _ _ _ _ _ _ _ (W.f x s), hT.calls, hT.calls, hg,
        show (W.f x s).code = s.code from rfl, show (W.f x s).stack_size = s.stack_size from rfl,
        show (W.f x s).locals = s.locals from rfl]
      cases get_vars args s with
      | none => exact triv x _ s hx
      | some ws =>
      dsimp only
      by_cases hb : bad_dest_args dest args
      · simp only [if_pos hb]; exact triv x _ s hx
      simp only [if_neg hb]
      cases find_code dest (.Loc l1 l2 :: ws) s.code s.stack_size with
      | none => exact triv x _ s hx
      | some fc =>
      obtain ⟨args1, callee, ss⟩ := fc
      dsimp only
      by_cases hd : sptree.domain names.1 = HOL.EMPTY ∨ ¬ HOL.ALL_DISTINCT ns
      · simp only [if_pos hd]; exact triv x _ s hx
      simp only [if_neg hd]
      cases cut_envs names s.locals with
      | none => exact triv x _ s hx
      | some envs =>
      dsimp only
      by_cases h0 : s.clock = 0
      · rw [if_pos h0, if_pos h0]
        refine tmo0 x _ _ _ (by rw [flush_true]; exact hx) ?_
        by_cases hk : W.k = 0
        · left
          have : (W.f x s).clock = 0 := by show s.clock + W.k = 0; omega
          rw [if_pos this, if_pos this, flush_true, flush_true]
          exact ⟨rfl, rfl⟩
        · refine Or.inr ⟨hk, ?_⟩
          split
          · exact one
          · exact trRet_ne _ _ _ _ _ _ _ _ _ (T_ne hT _ _)
      · have h0' : (W.f x s).clock ≠ 0 := by show s.clock + W.k ≠ 0; omega
        rw [if_neg h0, if_neg h0, if_neg h0', if_neg h0', callSt_f W x _ _ _ _ _ h0]
        have IH := ih callee (callSt args1 ss envs handler s) rfl
          (by show s.clock - 1 < s.clock; omega) x hx
        have ck := evaluate_ck callee (callSt args1 ss envs handler s)
        have ck1 : (evaluate (callee,callSt args1 ss envs handler s)).2.clock ≤ s.clock - 1 := ck.1
        have ck2 : (evaluate (callee,callSt args1 ss envs handler s)).2.termdep = s.termdep := ck.2
        have n1 := T_ne hT callee (callSt args1 ss envs handler s)
        refine hW.bind x _ _ _ _ _ _ _ _ n1 (T_ne hT _ _) IH
          (ext_ret hT _ _ _ _ _ _ _ _) (ext_ret hT _ _ _ _ _ _ _ _) ?_
        intro y hK hy e1 e2
        rw [e1, e2]
        clear IH e1 e2 ck
        revert hK n1
        generalize T callee (callSt args1 ss envs handler s) = a
        generalize evaluate (callee,callSt args1 ss envs handler s) = B at hy ck1 ck2
        obtain ⟨r, t⟩ := B
        intro n1 hK
        dsimp only at hy ck1 ck2 ⊢
        rcases r with _ | r
        · exact hW.ret x a y _ t n1 hK hy
        cases r with
        | Result v ys =>
          simp only [callRet, trRet, pop_f]
          by_cases hv : v ≠ .Loc l1 l2 ∨ ys.length ≠ ns.length
          · simp only [if_pos hv]; exact hW.ret x a y _ t n1 hK hy
          simp only [if_neg hv]
          cases hp : pop_env t with
          | none => exact hW.ret x a y _ t n1 hK hy
          | some s1 =>
          have hs1 := pop_side W y hp hy
          obtain ⟨c1, c2⟩ := pop_env_clock hp
          dsimp only [Option.map_some]
          rw [show (W.f y s1).locals = s1.locals from rfl]
          by_cases hD : sptree.domain s1.locals = HOL.UNION (sptree.domain envs.1) (sptree.domain envs.2)
          · simp only [if_pos hD]
            exact hW.cons x a y _ _ _ _ n1 (T_ne hT _ _) (T_ne hT _ _) hK
              (ih rh (set_vars ns ys s1) (c2.trans ck2) (by show s1.clock < s.clock; omega) y hs1)
          · simp only [if_neg hD]; exact hW.ret x a y _ s1 n1 hK hs1
        | Exception v w =>
          rcases handler with _ | ⟨n', q, l1', l2'⟩
          · exact hW.ret x a y _ t n1 hK hy
          simp only [callRet, trRet, show (W.f y t).locals = t.locals from rfl]
          by_cases hv : v ≠ .Loc l1' l2'
          · rw [if_pos hv, if_pos (Or.inl hv), if_pos hv, if_pos (Or.inl hv)]
            exact hW.ret x a y _ t n1 hK hy
          by_cases hD : sptree.domain t.locals = HOL.UNION (sptree.domain envs.1) (sptree.domain envs.2)
          · have hn : ¬ (v ≠ .Loc l1' l2' ∨ sptree.domain t.locals ≠
                HOL.UNION (sptree.domain envs.1) (sptree.domain envs.2)) :=
              fun h => h.elim hv (fun h => h hD)
            rw [if_neg hv, if_neg hn, if_neg hv, if_neg hn, if_pos hD, if_pos hD]
            exact hW.cons x a y _ _ _ _ n1 (T_ne hT _ _) (T_ne hT _ _) hK
              (ih q (set_var n' w t) ck2 (by show t.clock < s.clock; omega) y hy)
          · rw [if_neg hv, if_pos (Or.inr hD), if_neg hv, if_pos (Or.inr hD), if_neg hD, if_neg hD]
            exact hW.ret x a y _ t n1 hK hy
        | _ => exact hW.ret x a y _ t n1 hK hy

end Aux.M12PartC
