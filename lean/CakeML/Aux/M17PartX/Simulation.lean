import CakeML.Aux.M17PartX.Calls
noncomputable section
open Classical
namespace Aux.M17PartX
open HOL sptree dataLang data_live
open dataSem (v state evaluate get_var get_vars set_var set_vars jump_exc cut_env
  call_env push_env pop_env dec_clock find_code flush_state evaluateAux_fix_clock)
open semanticPrimitives (result Rval Rerr Rabort Rraise Rtype_error Rtimeout_error)
open backend_common (list_delete)
set_option linter.unusedVariables false
set_option maxHeartbeats 1500000
variable {α β : Type} {s t u w : state α β} {l m : num_set} {x : Nat}
open dataSem (do_app install_sfs cut_state_opt cut_state)
open semanticPrimitives (error_result)

-- Conjunction form for interfacing with the translated relation.
def Related (s t : state α β) (l : num_set) : Prop :=
  s.code = t.code ∧ s.clock = t.clock ∧ s.space = t.space ∧
  s.arch_width = t.arch_width ∧ s.ffi = t.ffi ∧ s.refs = t.refs ∧ s.global = t.global ∧
  s.handler = t.handler ∧ s.stack.length = t.stack.length ∧ s.compile = t.compile ∧
  s.compile_oracle = t.compile_oracle ∧ s.tstamps = t.tstamps ∧ s.limits = t.limits ∧
  s.stack_frame_sizes = t.stack_frame_sizes ∧ s.ptr_eq_oracle = t.ptr_eq_oracle ∧
  Agree s.locals t.locals l

theorem pack (r : Related s t l) : Rel s t l := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,m,n,o,p,q⟩ := r
  exact ⟨a,b,c,d,e,f,g,h,i,j,k,m,n,o,p,q⟩

theorem unpack (r : Rel s t l) : Related s t l :=
  ⟨r.code,r.clock,r.space,r.arch,r.ffi,r.refs,r.glob,r.handler,r.len,r.comp,r.oracle,
    r.stamps,r.limits,r.sizes,r.ptr,r.env⟩

structure Laws (α β : Type) : Prop where
  success : ∀ (op : closLang.op) (vs : List v) (s : state α β) (a : v) (u t : state α β) (l : num_set),
    do_app op vs s = Rval (a,u) ∧ Related s t l →
    s.handler = u.handler ∧ s.stack = u.stack ∧
      ∃ safe peak smx sz, do_app op vs t = Rval (a, {u with
        locals := t.locals, locals_size := sz, stack := t.stack, stack_max := smx,
        handler := t.handler, safe_for_space := safe, peak_heap_length := peak})
  failure : ∀ (op : closLang.op) (vs : List v) (s : state α β) (e : error_result v)
    (t : state α β) (l : num_set), do_app op vs s = Rerr e ∧ Related s t l → do_app op vs t = Rerr e
  pureError : ∀ (op : closLang.op) (vs : List v) (s : state α β) (e : error_result v),
    is_pure op ∧ do_app op vs s = Rerr e → Rabort Rtype_error = e
  pureValue : ∀ (op : closLang.op) (vs : List v) (s : state α β) (a : v) (u : state α β),
    is_pure op ∧ do_app op vs s = Rval (a,u) →
      ∃ safe smx, u = {s with stack_max := smx, safe_for_space := safe}

theorem install (op : closLang.op) (r : Rel s t l) :
    Rel (install_sfs op s) (install_sfs op t) l :=
  ⟨r.code,r.clock,r.space,r.arch,r.ffi,r.refs,r.glob,r.handler,r.len,r.comp,r.oracle,
    r.stamps,r.limits,r.sizes,r.ptr,r.env⟩

theorem appSuccess (laws : Laws α β) (r : Rel s t l) {op : closLang.op} {vs : List v} {a : v}
    (e : do_app op vs s = Rval (a,u)) :
    ∃ w, do_app op vs t = Rval (a,w) ∧ Rel u w l := by
  obtain ⟨hh,hs,safe,peak,smx,sz,h⟩ := laws.success _ _ _ _ _ _ _ ⟨e,unpack r⟩
  have he := (dataProps.do_app_const _ _ _ _ _ e).2.2.1
  refine ⟨_,h,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hh.symm.trans r.handler,
    (congrArg List.length hs.symm).trans r.len,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  rw [he]
  exact r.env

theorem dead (laws : Laws α β) (op : closLang.op) (vs : List Nat)
    (unused : IS_NONE (lookup x l) ∧ is_pure op) (r : Rel s t l) :
    Sim l (evaluate (.Assign x op vs none,s)) (evaluate (.Skip,t)) := by
  rw [evaluate, evaluate]
  split
  · exact bad _
  cases get_vars vs s.locals with
  | none => exact bad _
  | some xs =>
    simp only [cut_state_opt]
    cases h : do_app op xs s with
    | Rerr e =>
      rw [← laws.pureError _ _ _ _ ⟨unused.2,h⟩]
      exact bad _
    | Rval p =>
      rcases p with ⟨a,u⟩
      obtain ⟨safe,smx,rfl⟩ := laws.pureValue _ _ _ _ _ ⟨unused.2,h⟩
      apply done
      refine ⟨r.code,r.clock,r.space,r.arch,r.ffi,r.refs,r.glob,r.handler,r.len,r.comp,r.oracle,
        r.stamps,r.limits,r.sizes,r.ptr,?_⟩
      change Agree (sptree.insert x a s.locals) t.locals l
      intro k hk
      have ne : k ≠ x := by
        intro eq
        subst k
        obtain ⟨z,hz⟩ := (domain_iff _ _).mp hk
        have hn := unused.1
        rw [hz] at hn
        exact hn
      rw [lookup_insert_ne _ _ _ _ ne, r.env k hk]

theorem keep (laws : Laws α β) (op : closLang.op) (vs : List Nat)
    (names names' : Option num_set) (r : Rel s t (list_insert vs m))
    (hn : IS_NONE names = IS_NONE names')
    (cut : ∀ u, cut_state_opt names s = some u →
      ∃ w, cut_state_opt names' t = some w ∧ Rel u w (sptree.delete x l)) :
    Sim l (evaluate (.Assign x op vs names,s)) (evaluate (.Assign x op vs names',t)) := by
  rw [evaluate, evaluate, (readVars vs r).1]
  simp only [hn]
  split
  · exact bad _
  cases get_vars vs t.locals with
  | none => exact bad _
  | some xs =>
    cases hc : cut_state_opt names s with
    | none => exact bad _
    | some u =>
      obtain ⟨w,hw,hr⟩ := cut _ hc
      simp only [hw]
      cases ha : do_app op xs u with
      | Rerr e =>
        rw [laws.failure _ _ _ _ _ _ ⟨ha,unpack hr⟩]
        exact done (flush (install op hr) True)
      | Rval p =>
        rcases p with ⟨a,u'⟩
        obtain ⟨w',h',hr'⟩ := appSuccess laws hr ha
        rw [h']
        exact done (writeVar (install op hr') a)

theorem named (laws : Laws α β) (op : closLang.op) (vs : List Nat) (names : num_set) :
    Correct α β (.Assign x op vs (some names)) l := by
  intro s t r _
  simp only [data_live.compile] at r ⊢
  refine keep laws op vs _ _ r ?_ ?_
  · rfl
  intro u h
  simp only [cut_state_opt, cut_state] at h ⊢
  cases hc : cut_env names s.locals with
  | none => simp [hc] at h
  | some a =>
    obtain ⟨b,hb,he⟩ := trim (readVars vs r).2 hc
    simp only [hc, Option.some.injEq] at h
    subst u
    rw [hb]
    exact ⟨_,rfl,r.localChange a b he⟩

theorem simulation (laws : Laws α β) (c : prog) (l : num_set) : Correct α β c l := by
  induction c, l using data_live.compile.induct with
  | case1 l =>
    intro s t r _
    simp only [data_live.compile] at r ⊢
    rw [evaluate,evaluate]
    exact done r
  | case2 ns _ => exact returnSim ns
  | case3 n _ => exact raiseSim n
  | case4 n k _ => exact moveSim n k
  | case5 c e out f m he d k hc ih2 ih1 =>
    unfold Correct at *
    simp only [data_live.compile,he,hc] at ih1 ih2 ⊢
    intro s t r j
    exact seqSim (ih1 s t r j) j ih2
  | case6 => exact tickSim
  | case7 k names _ => exact spaceSim k names
  | case8 x op vs l h =>
    intro s t r _
    simp only [data_live.compile,if_pos h] at r ⊢
    exact dead laws op vs h r
  | case9 x op vs l h =>
    intro s t r _
    simp only [data_live.compile,if_neg h] at r ⊢
    refine keep laws op vs none none r rfl ?_
    intro u hu
    simp only [cut_state_opt,Option.some.injEq] at hu
    subst u
    exact ⟨t,rfl,(readVars vs r).2⟩
  | case10 x op vs names _ => exact named laws op vs names
  | case11 n c e out f m he d k hc ih2 ih1 =>
    unfold Correct at *
    simp only [data_live.compile,he,hc] at ih1 ih2 ⊢
    intro s t r j
    exact ifSim r (fun h => ih1 s t h j) (fun h => ih2 s t h j)
  | case12 loc src _ => exact forceTail loc src
  | case13 n names loc src _ => exact forceSome loc src n names
  | case14 dest vs h _ => exact callTail dest vs h
  | case15 ns names dest vs _ =>
    intro s t r j
    simp only [data_live.compile] at r ⊢
    exact callSome names dest vs .plain r j
  | case16 ns names dest vs n c l d live eq ih =>
    intro s t r j
    simp only [data_live.compile, eq] at r ⊢
    exact callSome names dest vs (.caught n c d live ih eq) r j

theorem finish (laws : Laws α β) (c : prog) (s : state α β) (res : Res) (u : state α β)
    (l : num_set) (t : state α β) (m : num_set) (d : prog)
    (hyp : evaluate (c,s) = (res,u) ∧ Related s t m ∧ data_live.compile c l = (d,m) ∧
      res ≠ some (Rerr (Rabort Rtype_error)) ∧
      ∀ a, jump_exc s = some a → ∃ b, jump_exc t = some b ∧ Related a b LN ∧
        b.handler = a.handler ∧ LENGTH b.stack = LENGTH a.stack) :
    ∃ w, evaluate (d,t) = (res,w) ∧ Related u w
      (match res with | none => l | some _ => LN) := by
  obtain ⟨ev,r,eq,good,hj⟩ := hyp
  have j : J s t LN := by
    intro a ha
    obtain ⟨b,hb,h,hh,hl⟩ := hj a ha
    exact ⟨b,hb,hh.symm,hl.symm,(pack h).env⟩
  have sim := simulation laws c l s t
  rw [eq, ev] at sim
  obtain ⟨e,hr⟩ := sim (pack r) j good
  refine ⟨(evaluate (d,t)).2, ?_, ?_⟩
  · change (evaluate (d,t)).1 = res at e
    rw [← e]
  · cases res <;> exact unpack hr

end Aux.M17PartX

