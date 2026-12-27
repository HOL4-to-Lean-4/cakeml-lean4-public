import CakeML.Compiler.Backend.DataLive
import CakeML.Compiler.Backend.Semantics.DataProps
import CakeML.Aux.M17PartX.Simulation
import CakeML.Aux.M17PartU.App

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace data_liveProof
open HOL
open asm (arch_width)
open backend_common (metadata)
open bvlSem (ref)
open dataLang (prog)
open dataSem (limits stack state v)
open ffi (ffi_state)
open mlstring (mlstring)
open sptree (domain lookup)

/- HOL4: ∀s1 t1 live.
    state_rel s1 t1 live ⇔
    s1.code = t1.code ∧ s1.clock = t1.clock ∧ s1.space = t1.space ∧ s1.arch_width = t1.arch_width ∧ s1.ffi = t1.ffi ∧
    s1.refs = t1.refs ∧ s1.global = t1.global ∧ s1.handler = t1.handler ∧ LENGTH s1.stack = LENGTH t1.stack ∧
    s1.compile = t1.compile ∧ s1.compile_oracle = t1.compile_oracle ∧ s1.tstamps = t1.tstamps ∧ s1.limits = t1.limits ∧
    s1.stack_frame_sizes = t1.stack_frame_sizes ∧ s1.ptr_eq_oracle = t1.ptr_eq_oracle ∧
    ∀x. x ∈ domain live ⇒ lookup x s1.locals = lookup x t1.locals -/
def state_rel {α ffi : Type} (s1 : state α ffi) (t1 : state α ffi) (live : spt Unit) : Prop :=
  state.code s1 = state.code t1 ∧
    state.clock s1 = state.clock t1 ∧
      state.space s1 = state.space t1 ∧
        state.arch_width s1 = state.arch_width t1 ∧
          state.ffi s1 = state.ffi t1 ∧
            state.refs s1 = state.refs t1 ∧
              state.global s1 = state.global t1 ∧
                state.handler s1 = state.handler t1 ∧
                  LENGTH (state.stack s1) = LENGTH (state.stack t1) ∧
                    state.compile s1 = state.compile t1 ∧
                      state.compile_oracle s1 = state.compile_oracle t1 ∧
                        state.tstamps s1 = state.tstamps t1 ∧
                          state.limits s1 = state.limits t1 ∧
                            state.stack_frame_sizes s1 = state.stack_frame_sizes t1 ∧
                              state.ptr_eq_oracle s1 = state.ptr_eq_oracle t1 ∧
                                ∀ (x : Nat),
                                  IN x (domain live) → lookup x (state.locals s1) = lookup x (state.locals t1)

end data_liveProof

namespace data_liveProof
open HOL
open asm (arch_width)
open backend_common (list_delete)
open closLang (op)
open dataLang (prog)
open dataProps (get_code_labels)
open dataSem (do_app do_app_aux do_stack evaluate get_vars jump_exc stack state v)
open data_live (compile is_pure)
open semanticPrimitives (Rabort Rerr Rtype_error Rval abort error_result result)
open sptree (domain list_insert)

/- HOL4: ∀x y z. x = (y,z) ⇔ y = FST x ∧ z = SND x -/
theorem SPLIT_PAIR {β α : Type} (x : α × β) (y : α) (z : β) :
    (x = (y, z)) = (y = Prod.fst x ∧ z = Prod.snd x) := by
  cases x
  simp [eq_comm]

/- HOL4: (do_stack op args s).arch_width = s.arch_width -/
theorem do_stack_arch_width {β α : Type} (op : closLang.op) (args : List v) (s : state α β) :
    state.arch_width (do_stack op args s) = state.arch_width s := by
  rfl

/- HOL4: ∀s live. state_rel s s live -/
theorem state_rel_ID {β α : Type} (s : state α β) (live : spt Unit) : state_rel s s live := by
  simp [state_rel]

/- HOL4: ∀s1 t1 s2 t2.
    jump_exc s1 = SOME s2 ∧ jump_exc t1 = SOME t2 ∧ state_rel s1 t1 LN ∧ LENGTH s2.stack = LENGTH t2.stack ⇒
    state_rel (s2 with handler := s1.handler) (t2 with handler := t1.handler) LN -/
theorem jump_exc_IMP_state_rel {β α : Type} (s1 : state α β) (t1 : state α β) (s2 : state α β) (t2 : state α β) :
    jump_exc s1 = some s2 ∧
        jump_exc t1 = some t2 ∧ state_rel s1 t1 LN ∧ LENGTH (state.stack s2) = LENGTH (state.stack t2) →
      state_rel { s2 with handler := state.handler s1 } { t2 with handler := state.handler t1 } LN := by
  rintro ⟨hs, ht, h, hl⟩
  unfold jump_exc at hs ht
  repeat' first | split at hs | split at ht | contradiction
  all_goals
    cases hs
    cases ht
    obtain ⟨a, b, c, d, e, f, g, i, _, j, k, l, m, n, p, _⟩ := h
    exact ⟨a, b, c, d, e, f, g, i, hl, j, k, l, m, n, p, fun _ h => False.elim h⟩

/- HOL4: do_app_aux op args s1 = Rval (v,s2) ∧ state_rel s1 t1 anything ⇒
  s1.handler = s2.handler ∧ s1.stack = s2.stack ∧
  ∃safe peak smx lss.
    do_app_aux op args t1 =
    Rval
      (v,
       s2 with
       <|locals := t1.locals; locals_size := lss; stack := t1.stack; stack_max := smx; handler := t1.handler; safe_for_space := safe; peak_heap_length := peak|>) -/
theorem state_rel_IMP_do_app_aux {β α : Type} (op : closLang.op) (args : List v) (s1 : state α β) (v : dataSem.v) (s2 : state α β) (t1 : state α β) (anything : spt Unit) :
    do_app_aux op args s1 = Rval (v, s2) ∧ state_rel s1 t1 anything →
      state.handler s1 = state.handler s2 ∧
        state.stack s1 = state.stack s2 ∧
          ∃ safe peak smx lss,
            do_app_aux op args t1 =
              Rval
                (v,
                  { s2 with
                    locals := state.locals t1, locals_size := lss, stack := state.stack t1, stack_max := smx,
                    handler := state.handler t1, safe_for_space := safe, peak_heap_length := peak }) := by
  rintro ⟨h, a, b, c, d, f, g, i, j, _, k, l, m, p, q, r, _⟩
  have eq : Aux.M17PartU.copyLocal s1 t1 = t1 := by
    unfold Aux.M17PartU.copyLocal
    rw [a, b, c, d, f, g, i, j, k, l, m, p, q, r]
  have hm := Aux.M17PartU.matchAux op args s1 t1
  rw [eq, h] at hm
  exact hm

/- HOL4: do_app op args s1 = Rval (v,s2) ∧ state_rel s1 t1 anything ⇒
  s1.handler = s2.handler ∧ s1.stack = s2.stack ∧
  ∃safe peak smx lss.
    do_app op args t1 =
    Rval
      (v,
       s2 with
       <|locals := t1.locals; locals_size := lss; stack := t1.stack; stack_max := smx; handler := t1.handler; safe_for_space := safe; peak_heap_length := peak|>) -/
theorem state_rel_IMP_do_app {β α : Type} (op : closLang.op) (args : List v) (s1 : state α β) (v : dataSem.v) (s2 : state α β) (t1 : state α β) (anything : spt Unit) :
    do_app op args s1 = Rval (v, s2) ∧ state_rel s1 t1 anything →
      state.handler s1 = state.handler s2 ∧
        state.stack s1 = state.stack s2 ∧
          ∃ safe peak smx lss,
            do_app op args t1 =
              Rval
                (v,
                  { s2 with
                    locals := state.locals t1, locals_size := lss, stack := state.stack t1, stack_max := smx,
                    handler := state.handler t1, safe_for_space := safe, peak_heap_length := peak }) := by
  rintro ⟨h, a, b, c, d, f, g, i, j, _, k, l, m, p, q, r, _⟩
  have eq : Aux.M17PartU.copyLocal s1 t1 = t1 := by
    unfold Aux.M17PartU.copyLocal
    rw [a, b, c, d, f, g, i, j, k, l, m, p, q, r]
  have hm := Aux.M17PartU.matchFull op args s1 t1
  rw [eq, h] at hm
  exact hm

/- HOL4: do_app_aux op args s1 = Rerr e ∧ state_rel s1 t1 anything ⇒ do_app_aux op args t1 = Rerr e -/
theorem state_rel_IMP_do_app_aux_err {β α : Type} (op : closLang.op) (args : List v) (s1 : state α β) (e : error_result v) (t1 : state α β) (anything : spt Unit) :
    do_app_aux op args s1 = Rerr e ∧ state_rel s1 t1 anything → do_app_aux op args t1 = Rerr e := by
  rintro ⟨h, a, b, c, d, f, g, i, j, _, k, l, m, p, q, r, _⟩
  have eq : Aux.M17PartU.copyLocal s1 t1 = t1 := by
    unfold Aux.M17PartU.copyLocal
    rw [a, b, c, d, f, g, i, j, k, l, m, p, q, r]
  have hm := Aux.M17PartU.matchAux op args s1 t1
  rw [eq, h] at hm
  exact hm

/- HOL4: do_app op args s1 = Rerr e ∧ state_rel s1 t1 anything ⇒ do_app op args t1 = Rerr e -/
theorem state_rel_IMP_do_app_err {β α : Type} (op : closLang.op) (args : List v) (s1 : state α β) (e : error_result v) (t1 : state α β) (anything : spt Unit) :
    do_app op args s1 = Rerr e ∧ state_rel s1 t1 anything → do_app op args t1 = Rerr e := by
  rintro ⟨h, a, b, c, d, f, g, i, j, _, k, l, m, p, q, r, _⟩
  have eq : Aux.M17PartU.copyLocal s1 t1 = t1 := by
    unfold Aux.M17PartU.copyLocal
    rw [a, b, c, d, f, g, i, j, k, l, m, p, q, r]
  have hm := Aux.M17PartU.matchFull op args s1 t1
  rw [eq, h] at hm
  exact hm

/- HOL4: ∀args s1 t1 t xs. state_rel s1 t1 (list_insert args t) ∧ get_vars args s1.locals = SOME xs ⇒ get_vars args t1.locals = SOME xs -/
theorem state_rel_IMP_get_vars {β α : Type} (args : List Nat) (s1 : state α β) (t1 : state α β) (t : spt Unit) (xs : List v) :
    state_rel s1 t1 (list_insert args t) ∧ get_vars args (state.locals s1) = some xs →
      get_vars args (state.locals t1) = some xs := by
  rintro ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩, he⟩
  have inside : ∀ (ys : List Nat) (u : spt Unit) (k : Nat),
      k ∈ ys ∨ domain u k → domain (list_insert ys u) k := by
    intro ys
    induction ys with
    | nil => simp [list_insert]
    | cons a ys ih =>
      intro u k hk
      rw [list_insert]
      apply ih
      by_cases eq : k = a
      · subst k
        exact Or.inr ((Aux.domain_iff _ _).mpr ⟨(), Aux.lookup_insert_same _ _ _⟩)
      · simp only [List.mem_cons, eq, false_or] at hk
        refine hk.imp_right (fun hm => ?_)
        rw [Aux.domain_iff, Aux.lookup_insert_ne _ _ _ _ eq]
        exact (Aux.domain_iff _ _).mp hm
  have same : ∀ k ∈ args, sptree.lookup k s1.locals = sptree.lookup k t1.locals :=
    fun k hk => h k (inside args t k (.inl hk))
  suffices get_vars args s1.locals = get_vars args t1.locals from this.symm.trans he
  clear h he
  induction args with
  | nil => rfl
  | cons a ys ih =>
    simp only [get_vars, dataSem.get_var, same a (by simp), ih (fun k hk => same k (by simp [hk]))]

/- HOL4: is_pure op ∧ do_app op xs s = Rerr e ⇒ Rabort Rtype_error = e -/
theorem is_pure_do_app_Rerr_IMP {β α : Type} (op : closLang.op) (xs : List v) (s : state α β) (e : error_result v) :
    is_pure op ∧ do_app op xs s = Rerr e → Rabort Rtype_error = e := by
  rintro ⟨hp, h⟩
  have ha := Aux.M17PartU.pureFull op xs s hp
  rw [h] at ha
  exact ha

/- HOL4: is_pure op ∧ do_app op x s = Rval (q,r) ⇒ ∃safe smax. r = s with <|safe_for_space := safe; stack_max := smax|> -/
theorem is_pure_do_app_Rval_IMP {β α : Type} (op : closLang.op) (x : List v) (s : state α β) (q : v) (r : state α β) :
    is_pure op ∧ do_app op x s = Rval (q, r) → ∃ safe smax, r = { s with stack_max := smax, safe_for_space := safe } := by
  rintro ⟨hp, h⟩
  have ha := Aux.M17PartU.pureFull op x s hp
  rw [h] at ha
  exact ha

/- HOL4: domain (list_delete xs l) = domain l DIFF set xs -/
theorem domain_list_delete {α : Type} (xs : List Nat) (l : spt α) :
    domain (list_delete xs l) = DIFF (domain l) (LIST_TO_SET xs) := by
  funext k
  simp only [DIFF, LIST_TO_SET, Aux.domain_iff, backend_common.lookup_list_delete, MEM]
  by_cases h : k ∈ xs <;> simp [h]

/- HOL4: ∀c s1 res s2 l2 t1 l1 d.
    evaluate (c,s1) = (res,s2) ∧ state_rel s1 t1 l1 ∧ compile c l2 = (d,l1) ∧ res ≠ SOME (Rerr (Rabort Rtype_error)) ∧
    (∀s3. jump_exc s1 = SOME s3 ⇒ ∃t3. jump_exc t1 = SOME t3 ∧ state_rel s3 t3 LN ∧ t3.handler = s3.handler ∧ LENGTH t3.stack = LENGTH s3.stack) ⇒
    ∃t2. evaluate (d,t1) = (res,t2) ∧ state_rel s2 t2 (case res of NONE => l2 | SOME v1 => LN) -/
theorem evaluate_compile {β α : Type} (c : prog) (s1 : state α β) (res : Option (result (List v) v)) (s2 : state α β) (l2 : spt Unit) (t1 : state α β) (l1 : spt Unit) (d : prog) :
    (evaluate (c, s1) = (res, s2) ∧
        state_rel s1 t1 l1 ∧
          compile c l2 = (d, l1) ∧
            ¬res = some (Rerr (Rabort Rtype_error)) ∧
              ∀ (s3 : state α β),
                jump_exc s1 = some s3 →
                  ∃ t3,
                    jump_exc t1 = some t3 ∧
                      state_rel s3 t3 LN ∧
                        state.handler t3 = state.handler s3 ∧ LENGTH (state.stack t3) = LENGTH (state.stack s3)) →
      ∃ t2,
        evaluate (d, t1) = (res, t2) ∧
          state_rel s2 t2
            (match res with
            | none => l2
            | some _ => LN) := by
  intro h
  have sim := Aux.M17PartX.finish
    ⟨state_rel_IMP_do_app, state_rel_IMP_do_app_err,
      is_pure_do_app_Rerr_IMP, is_pure_do_app_Rval_IMP⟩ c s1 res s2 l2 t1 l1 d h
  cases res <;> exact sim

/- HOL4: ∀c s.
    FST (evaluate (c,s)) ≠ SOME (Rerr (Rabort Rtype_error)) ∧ FST (evaluate (c,s)) ≠ NONE ⇒
    ∃ls sm safe peak.
      evaluate (FST (compile c LN),s) =
      (I ## (λs. s with <|locals_size := ls; stack_max := sm; safe_for_space := safe; peak_heap_length := peak|>))
        (evaluate (c,s)) -/
theorem compile_correct {α β : Type} (c : prog) (s : state α β) :
    ¬Prod.fst (evaluate (c, s)) = some (Rerr (Rabort Rtype_error)) ∧ ¬Prod.fst (evaluate (c, s)) = none →
      ∃ ls sm safe peak,
        evaluate (Prod.fst (compile c LN), s) =
          PAIR_MAP I
            (fun s => { s with locals_size := ls, stack_max := sm, safe_for_space := safe, peak_heap_length := peak })
            (evaluate (c, s)) := by
  generalize he : evaluate (c, s) = out
  obtain ⟨res, u⟩ := out
  change ¬res = some (Rerr (Rabort Rtype_error)) ∧ ¬res = none → _
  rintro ⟨ht, hn⟩
  generalize hc : compile c LN = cs
  obtain ⟨d, live⟩ := cs
  obtain ⟨w, hw, hr⟩ := evaluate_compile c s res u LN s live d
    ⟨he, state_rel_ID s live, hc, ht, fun z hz => ⟨z, hz, state_rel_ID z LN, rfl, rfl⟩⟩
  have hu := dataProps.evaluate_stack c s
  have hv := dataProps.evaluate_stack d s
  rw [he] at hu
  rw [hw] at hv
  have lu := dataProps.evaluate_locals_LN c s res u ⟨he, hn, ht⟩
  have lw := dataProps.evaluate_locals_LN d s res w ⟨hw, hn, ht⟩
  have eq : u.locals = w.locals ∧ u.stack = w.stack := by
    cases res with
    | none => contradiction
    | some res =>
      cases res with
      | Rval =>
        simp only [Option.some.injEq, reduceCtorEq, exists_false, or_false] at lu lw
        exact ⟨lu.trans lw.symm, hu.1.trans hv.1.symm⟩
      | Rerr err =>
        cases err with
        | Rraise =>
          obtain ⟨a, ha, la, sa, _⟩ := hu
          obtain ⟨b, hb, lb, sb, _⟩ := hv
          rw [ha] at hb
          cases hb
          exact ⟨la.symm.trans lb, sa.symm.trans sb⟩
        | Rabort err =>
          simp only [Option.some.injEq, semanticPrimitives.result.Rerr.injEq, reduceCtorEq,
            exists_false, or_false] at lu lw
          cases err <;> first | contradiction | exact ⟨lu.trans lw.symm, Eq.trans hu (Eq.symm hv)⟩
  obtain ⟨a, b, c', d', f, g, i, j, _, k, l, m, p, q, r, _⟩ := hr
  refine ⟨w.locals_size, w.stack_max, w.safe_for_space, w.peak_heap_length, ?_⟩
  simp only [hw, PAIR_MAP, I]
  rw [eq.1, eq.2, a, b, c', d', f, g, i, j, k, l, m, p, q, r]

/- HOL4: ∀x y. get_code_labels (FST (compile x y)) ⊆ get_code_labels x -/
theorem get_code_labels_compile (x : prog) (y : spt Unit) :
    SUBSET (get_code_labels (Prod.fst (compile x y))) (get_code_labels x) := by
  induction x, y using data_live.compile.induct <;>
    simp only [compile, get_code_labels, SUBSET, UNION, EMPTY] at *
  all_goals
    try split <;> simp only [get_code_labels, EMPTY]
    all_goals grind

end data_liveProof
