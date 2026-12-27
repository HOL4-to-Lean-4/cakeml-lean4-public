import CakeML.Compiler.Backend.DataLive
import CakeML.Compiler.Backend.Semantics.DataProps
import CakeML.Aux.PartA.Spt

noncomputable section
open Classical
namespace Aux.M17PartX
open HOL sptree dataLang data_live
open dataSem (v state evaluate get_var get_vars set_var set_vars jump_exc cut_env)
open semanticPrimitives (result Rval Rerr Rabort Rraise Rtype_error Rtimeout_error)
open backend_common (list_delete)
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

variable {α β : Type} {s t u w : state α β} {l m : num_set} {x : Nat}

def Agree (a b : spt v) (l : num_set) : Prop :=
  ∀ k, domain l k → lookup k a = lookup k b

structure Rel (s t : state α β) (l : num_set) : Prop where
  code : s.code = t.code
  clock : s.clock = t.clock
  space : s.space = t.space
  arch : s.arch_width = t.arch_width
  ffi : s.ffi = t.ffi
  refs : s.refs = t.refs
  glob : s.global = t.global
  handler : s.handler = t.handler
  len : s.stack.length = t.stack.length
  comp : s.compile = t.compile
  oracle : s.compile_oracle = t.compile_oracle
  stamps : s.tstamps = t.tstamps
  limits : s.limits = t.limits
  sizes : s.stack_frame_sizes = t.stack_frame_sizes
  ptr : s.ptr_eq_oracle = t.ptr_eq_oracle
  env : Agree s.locals t.locals l

theorem absent (k : Nat) : ¬ domain (LN : num_set) k := by
  simp [domain_iff, lookup_LN]

theorem ins (n k : Nat) : domain (sptree.insert n () l) k ↔ k = n ∨ domain l k := by
  simp only [domain_iff, lookup_insert]
  by_cases h : k = n <;> simp [h]

theorem both (k : Nat) : domain (sptree.inter l m) k ↔ domain l k ∧ domain m k := by
  simp only [domain_iff, lookup_inter]
  cases lookup k m <;> simp

theorem either (k : Nat) : domain (sptree.union l m) k ↔ domain l k ∨ domain m k := by
  simp only [domain_iff, lookup_union]
  cases lookup k l <;> simp

theorem clean (a : spt v) (k : Nat) : lookup k (mk_wf a) = lookup k a := by
  induction a generalizing k with
  | LN | LS => rfl
  | BN a b ia ib | BS a _ b ia ib =>
    rcases key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      simp only [mk_wf, lookup_mk_BN, lookup_mk_BS, lookup_BN_zero, lookup_BS_zero,
        lookup_BN_odd, lookup_BS_odd, lookup_BN_even, lookup_BS_even, ia, ib]

theorem Rel.localChange (r : Rel s t l) (a b : spt v) (h : Agree a b m) :
    Rel {s with locals := a} {t with locals := b} m :=
  ⟨r.code, r.clock, r.space, r.arch, r.ffi, r.refs, r.glob, r.handler, r.len, r.comp,
    r.oracle, r.stamps, r.limits, r.sizes, r.ptr, h⟩

theorem Rel.weaken (r : Rel s t l) (h : ∀ k, domain m k → domain l k) : Rel s t m :=
  r.localChange _ _ (fun k hk => r.env k (h k hk))

theorem Rel.drop (r : Rel s t l) : Rel s t LN :=
  r.weaken fun k h => (absent k h).elim

theorem readVar (r : Rel s t (sptree.insert x () l)) :
    get_var x s.locals = get_var x t.locals :=
  r.env x ((ins x x).mpr (.inl rfl))

theorem readVars (ns : List Nat) (r : Rel s t (list_insert ns l)) :
    get_vars ns s.locals = get_vars ns t.locals ∧ Rel s t l := by
  induction ns generalizing l with
  | nil => exact ⟨rfl, r⟩
  | cons n ns ih =>
    obtain ⟨e, r'⟩ := ih (l := sptree.insert n () l) r
    exact ⟨by rw [get_vars, get_vars, readVar r', e],
      r'.weaken (fun k h => (ins n k).mpr (.inr h))⟩

theorem tailVars (ns : List Nat) (r : Rel s t (list_to_num_set ns)) :
    get_vars ns s.locals = get_vars ns t.locals := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [list_to_num_set] at r
    rw [get_vars, get_vars, readVar r, ih (r.weaken fun k h => (ins n k).mpr (.inr h))]

theorem writeVar (r : Rel s t (sptree.delete x l)) (a : v) :
    Rel (set_var x a s) (set_var x a t) l := by
  apply r.localChange
  intro k hk
  rw [lookup_insert, lookup_insert]
  split
  · rfl
  · rename_i ne
    apply r.env
    simpa [domain_iff, lookup_delete, ne] using hk

theorem delList (ns : List Nat) (k : Nat) (h : domain l k) (hn : k ∉ ns) :
    domain (list_delete ns l) k := by
  induction ns generalizing l with
  | nil => exact h
  | cons n ns ih =>
    simp only [List.mem_cons, not_or] at hn
    apply ih _ hn.2
    simpa [domain_iff, lookup_delete, hn.1] using h

theorem zipHit (ns : List Nat) (vs : List v) (k : Nat) (e : vs.length = ns.length)
    (h : k ∈ ns) : ∃ a, ALOOKUP (ZIP (ns, vs)) k = some a := by
  induction ns generalizing vs with
  | nil => simp at h
  | cons n ns ih =>
    cases vs with
    | nil => simp at e
    | cons a vs =>
      simp only [ZIP, ALOOKUP]
      split
      · exact ⟨_, rfl⟩
      · rename_i hn
        exact ih _ (by simpa using e) ((List.mem_cons.mp h).resolve_left (Ne.symm hn))

theorem writeVars (ns : List Nat) (vs : List v) (r : Rel s t (list_delete ns l))
    (e : LENGTH vs = LENGTH ns) : Rel (set_vars ns vs s) (set_vars ns vs t) l := by
  apply r.localChange
  intro k hk
  rw [lookup_union, lookup_union, lookup_fromAList]
  by_cases h : k ∈ ns
  · obtain ⟨a, ha⟩ := zipHit ns vs k e h
    rw [ha]
  · rw [r.env k (delList ns k hk h)]

theorem trim {names : num_set} {a : spt v} (r : Rel s t (sptree.inter names l))
    (e : cut_env names s.locals = some a) :
    ∃ b, cut_env (sptree.inter names l) t.locals = some b ∧ Agree a b l := by
  unfold cut_env at *
  split at e
  · rename_i sub
    cases e
    have sub' : SUBSET (domain (sptree.inter names l)) (domain t.locals) := by
      intro k hk
      rw [domain_iff, ← r.env k hk, ← domain_iff]
      exact sub k ((both k).mp hk).1
    rw [if_pos sub']
    refine ⟨_, rfl, ?_⟩
    intro k hk
    rw [clean, clean, lookup_inter, lookup_inter, lookup_inter]
    obtain ⟨z, hz⟩ := (domain_iff l k).mp hk
    rw [hz]
    cases hn : lookup k names with
    | none => rfl
    | some a => exact r.env k ((both k).mpr ⟨(domain_iff _ _).mpr ⟨_, hn⟩, hk⟩)
  · contradiction

-- Only the information restored from a handler frame needs to survive a jump.
def J (s t : state α β) (l : num_set) : Prop :=
  ∀ a, jump_exc s = some a → ∃ b, jump_exc t = some b ∧
    a.handler = b.handler ∧ a.stack.length = b.stack.length ∧ Agree a.locals b.locals l

def restore (s a : state α β) : state α β :=
  {s with locals := a.locals, locals_size := a.locals_size, stack := a.stack, handler := a.handler}

theorem jumpCopy {a : state α β} (h : jump_exc s = some a)
    (hs : u.stack = s.stack) (hh : u.handler = s.handler) :
    jump_exc u = some (restore u a) := by
  unfold jump_exc at *
  rw [hs, hh]
  split at h
  · rename_i lt
    rw [if_pos lt]
    split at h <;> try contradiction
    next f fs hf =>
      cases f <;> simp only at h
      · contradiction
      · cases h
        rfl
  · contradiction

theorem J.copy (j : J s t l) (hs : u.stack = s.stack) (hh : u.handler = s.handler)
    (ht : w.stack = t.stack) (hw : w.handler = t.handler) : J u w l := by
  intro a ha
  obtain ⟨b, hb, h, len, env⟩ := j _ (jumpCopy ha hs.symm hh.symm)
  exact ⟨_, jumpCopy hb ht hw, h, len, env⟩

theorem restored (r : Rel s t l) (hs : u.handler = w.handler)
    (hl : u.stack.length = w.stack.length) (he : Agree u.locals w.locals m) :
    Rel (restore s u) (restore t w) m :=
  ⟨r.code, r.clock, r.space, r.arch, r.ffi, r.refs, r.glob, hs, hl, r.comp,
    r.oracle, r.stamps, r.limits, r.sizes, r.ptr, he⟩

theorem jumpRel (r : Rel s t l) (j : J s t m) (h : jump_exc s = some u) :
    ∃ w, jump_exc t = some w ∧ Rel u w m := by
  obtain ⟨b, hb, hh, hl, he⟩ := j u h
  refine ⟨b, hb, ?_⟩
  have hs := Option.some.inj (h.symm.trans (jumpCopy (u := s) h rfl rfl))
  have ht := Option.some.inj (hb.symm.trans (jumpCopy (u := t) hb rfl rfl))
  exact hs.symm ▸ ht.symm ▸ restored r hh hl he

theorem flush (r : Rel s t l) (b : Prop) :
    Rel (dataSem.flush_state b s) (dataSem.flush_state b t) LN := by
  unfold dataSem.flush_state
  split
  · exact ⟨r.code, r.clock, r.space, r.arch, r.ffi, r.refs, r.glob, r.handler, rfl,
      r.comp, r.oracle, r.stamps, r.limits, r.sizes, r.ptr, fun _ _ => rfl⟩
  · exact ⟨r.code, r.clock, r.space, r.arch, r.ffi, r.refs, r.glob, r.handler, r.len,
      r.comp, r.oracle, r.stamps, r.limits, r.sizes, r.ptr, fun _ _ => rfl⟩

theorem dec (r : Rel s t l) : Rel (dataSem.dec_clock s) (dataSem.dec_clock t) l :=
  ⟨r.code, congrArg (· - 1) r.clock, r.space, r.arch, r.ffi, r.refs, r.glob,
   r.handler, r.len, r.comp, r.oracle, r.stamps, r.limits, r.sizes, r.ptr, r.env⟩

theorem space (r : Rel s t l) (k : Nat) : Rel (dataSem.add_space s k) (dataSem.add_space t k) l :=
  ⟨r.code, r.clock, rfl, r.arch, r.ffi, r.refs, r.glob, r.handler, r.len, r.comp,
    r.oracle, r.stamps, r.limits, r.sizes, r.ptr, r.env⟩

abbrev Res := Option (result (List v) v)
abbrev Out (α β : Type) := Res × state α β
def post (l : num_set) : Res → num_set
  | none => l
  | some _ => LN

def Sim (l : num_set) (p q : Out α β) : Prop :=
  p.1 ≠ some (Rerr (Rabort Rtype_error)) → q.1 = p.1 ∧ Rel p.2 q.2 (post l p.1)

theorem bad (q : Out α β) : Sim l (some (Rerr (Rabort Rtype_error)), s) q :=
  fun h => (h rfl).elim

theorem done {r : Res} (h : Rel s t (post l r)) : Sim l (r, s) (r, t) :=
  fun _ => ⟨rfl, h⟩

def Correct (α β : Type) (c : prog) (l : num_set) : Prop :=
  ∀ (s t : state α β), Rel s t (data_live.compile c l).2 → J s t LN →
    Sim l (evaluate (c, s)) (evaluate ((data_live.compile c l).1, t))

theorem seqSim {c d e f : prog} (r : Sim m (evaluate (c,s)) (evaluate (d,t)))
    (j : J s t LN)
    (ih : ∀ a b : state α β, Rel a b m → J a b LN → Sim l (evaluate (e,a)) (evaluate (f,b))) :
    Sim l (evaluate (.Seq c e,s)) (evaluate (.Seq d f,t)) := by
  rw [evaluate, evaluate, dataSem.evaluateAux_fix_clock, dataSem.evaluateAux_fix_clock]
  have sc := dataProps.evaluate_stack c s
  have st := dataProps.evaluate_stack d t
  generalize evaluate (c,s) = pa at sc r ⊢
  generalize evaluate (d,t) = qb at st r ⊢
  rcases pa with ⟨p,a⟩
  rcases qb with ⟨q,b⟩
  cases p with
  | none =>
    obtain ⟨hq, hr⟩ := r (by simp)
    change q = none at hq
    subst q
    simp only [if_true] at *
    exact ih a b hr (j.copy sc.1 sc.2 st.1 st.2)
  | some p =>
    simp only [reduceCtorEq, if_false]
    intro good
    obtain ⟨hq, hr⟩ := r good
    change q = some p at hq
    subst q
    exact ⟨rfl, hr⟩

theorem ifSim {n : Nat} {c d e f : prog} (r : Rel s t (sptree.insert n () (sptree.union l m)))
    {out : num_set}
    (i : Rel s t l → Sim out (evaluate (c,s)) (evaluate (d,t)))
    (k : Rel s t m → Sim out (evaluate (e,s)) (evaluate (f,t))) :
    Sim out (evaluate (.If n c e,s)) (evaluate (.If n d f,t)) := by
  rw [evaluate, evaluate, readVar r]
  cases get_var n t.locals with
  | none => exact bad _
  | some x =>
    simp only
    split
    · exact i (r.weaken fun a h => (ins n a).mpr (.inr ((either a).mpr (.inl h))))
    · split
      · exact k (r.weaken fun a h => (ins n a).mpr (.inr ((either a).mpr (.inr h))))
      · exact bad _

theorem moveSim (n k : Nat) : Correct α β (.Move n k) l := by
  intro s t r _
  simp only [data_live.compile] at r ⊢
  rw [evaluate, evaluate, readVar r]
  cases get_var k t.locals with
  | none => exact bad _
  | some a => exact done (writeVar (r.weaken fun x h => (ins k x).mpr (.inr h)) a)

theorem returnSim (ns : List Nat) : Correct α β (.Return ns) l := by
  intro s t r _
  simp only [data_live.compile] at r ⊢
  rw [evaluate, evaluate, (readVars ns r).1]
  cases get_vars ns t.locals with
  | none => exact bad _
  | some xs => exact done (flush r False)

theorem raiseSim (n : Nat) : Correct α β (.Raise n) l := by
  intro s t r j
  simp only [data_live.compile] at r ⊢
  rw [evaluate, evaluate, readVar r]
  cases get_var n t.locals with
  | none => exact bad _
  | some x =>
    cases h : jump_exc s with
    | none => exact bad _
    | some a =>
      obtain ⟨b, hb, hr⟩ := jumpRel r j h
      rw [hb]
      exact done hr

theorem tickSim : Correct α β .Tick l := by
  intro s t r _
  simp only [data_live.compile] at r ⊢
  rw [evaluate, evaluate, r.clock]
  split
  · exact done (flush r True)
  · exact done (dec r)

theorem spaceSim (k : Nat) (names : num_set) : Correct α β (.MakeSpace k names) l := by
  intro s t r _
  simp only [data_live.compile] at r ⊢
  rw [evaluate, evaluate]
  cases h : cut_env names s.locals with
  | none => exact bad _
  | some a =>
    obtain ⟨b, hb, he⟩ := trim r h
    rw [hb]
    exact done (space (r.localChange a b he) k)

end Aux.M17PartX

