import CakeML.Aux.M11PartF.Sim

/-! The induction behind `compile_exps_correct`, given the simulation of the primitive operations. -/
open Classical
noncomputable section
namespace Aux.M11PartF
open HOL bvl_to_bvi backend_common
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error Rffi_error)
set_option maxRecDepth 4096
section
variable {κ φ : Type}

theorem ev_if (x1 x2 x3 : bvi.exp) (s : bviSem.state κ φ) (env : List V) :
    bviSem.evaluate ([.If x1 x2 x3],env,s) =
      match bviSem.evaluate ([x1],env,s) with
      | (.Rval vs,s1) =>
        if bvlSem.Boolv True = HD vs then bviSem.evaluate ([x2],env,s1)
        else if bvlSem.Boolv False = HD vs then bviSem.evaluate ([x3],env,s1)
        else (Rerr (Rabort Rtype_error),s1)
      | res => res := by
  rw [bviSem.evaluate]
  split <;> rename_i he <;> rw [fix_eval] at he <;>
    first | rw [he] | (split <;> simp_all)
  all_goals apply fix_eval

theorem ev_raise (x : bvi.exp) (s : bviSem.state κ φ) (env : List V) :
    bviSem.evaluate ([.Raise x],env,s) =
      match bviSem.evaluate ([x],env,s) with
      | (.Rval vs,s') => (Rerr (Rraise (.Exn (HD vs))),s')
      | res => res := by
  rw [bviSem.evaluate]
  rcases bviSem.evaluate ([x],env,s) with ⟨_ | _,_⟩ <;> rfl

theorem ev_tick (x : bvi.exp) (s : bviSem.state κ φ) (env : List V) :
    bviSem.evaluate ([.Tick x],env,s) =
      if s.clock = 0 then (Rerr (Rabort Rtimeout_error),s)
      else bviSem.evaluate ([x],env,bviSem.dec_clock 1 s) := by
  rw [bviSem.evaluate]; simp only [dite_eq_ite]

theorem ev_force (loc n : Nat) (s : bviSem.state κ φ) (env : List V) :
    bviSem.evaluate ([.Force loc n],env,s) =
      if ¬n < env.length then (Rerr (Rabort Rtype_error),s) else
      match bviSem.dest_thunk (EL n env) s.refs with
      | .BadRef | .NotThunk => (Rerr (Rabort Rtype_error),s)
      | .IsThunk .Evaluated v => (Rval [v],s)
      | .IsThunk .NotEvaluated f =>
        match bvlSem.find_code (some loc) [EL n env,f] s.code with
        | none => (Rerr (Rabort Rtype_error),s)
        | some (args,x) =>
          if s.clock = 0 then (Rerr (Rabort Rtimeout_error),{s with clock := 0}) else
          match bviSem.evaluate ([x],args,bviSem.dec_clock 1 s) with
          | (.Rerr (.Rraise (.Ret _)),s1) => (Rerr (Rabort Rtype_error),s1)
          | res => res := by
  rw [bviSem.evaluate]; simp only [dite_eq_ite]
  split
  · rfl
  · rcases bviSem.dest_thunk (EL n env) s.refs with _ | _ | ⟨_ | _,f⟩
    · rfl
    · rfl
    · rfl
    · dsimp only
      rcases bvlSem.find_code (some loc) [EL n env,f] s.code with _ | ⟨args,x⟩
      · rfl
      · dsimp only
        split
        · rfl
        · rcases bviSem.evaluate ([x],args,bviSem.dec_clock 1 s) with ⟨_ | ((_ | _) | _),_⟩ <;> rfl

variable {adj : Adj} {ok : OK}

theorem mres_time {b : Nat → Nat} {r : BVLres} (h : r ≠ Rerr (Rabort Rtimeout_error)) :
    mres adj b r ≠ Rerr (Rabort Rtimeout_error) := by
  rcases r with v | (e | a)
  · intro h; cases h
  · intro h; cases h
  · intro h'; cases h'; exact h rfl

theorem ev_comp {c : bvi.exp} {E : List V} {t t' : bviSem.state κ φ} {b : Nat → Nat} {r : BVLres}
    (h : bviSem.evaluate ([c],E,t) = (mres adj b r,t')) (hr : r ≠ Rerr (Rabort Rtype_error)) :
    bviSem.evaluate ([bvi_let.compile_exp c],E,t) = (mres adj b r,t') := by
  refine bvi_letProof.evaluate_compile_exp ⟨h,?_⟩
  rcases r with v | (e | a)
  · intro h; cases h
  · intro h; cases h
  · intro h'; cases h'; exact hr rfl

/-- a call of compiled code whose body is simulated -/
theorem call_out {ticks : Nat} {dest : Option Nat} {c1 : List bvi.exp} {x : bvi.exp} {E : List V}
    {t1 t2 t3 : bviSem.state κ φ} {us args : List V} {c c' : Nat} {b : Nat → Nat} {r : BVLres}
    (h1 : bviSem.evaluate (c1,E,bviProps.inc_clock c t1) = (Rval us,t2))
    (hf : bvlSem.find_code dest us t2.code = some (args,x))
    (hc : ticks + 1 ≤ t2.clock)
    (h2 : bviSem.evaluate ([x],args,bviProps.inc_clock c' (bviSem.dec_clock (ticks+1) t2)) =
      (mres adj b r,t3)) :
    bviSem.evaluate ([.Call ticks dest c1 none],E,bviProps.inc_clock (c+c') t1) = (mres adj b r,t3) := by
  rw [ev_call,← inc_inc,ev_add h1 (by intro h; cases h)]
  rw [if_neg (by intro h; simp at h)]
  dsimp only
  rw [show (bviProps.inc_clock c' t2).code = t2.code from rfl,hf]
  dsimp only
  have hck : ¬ (bviProps.inc_clock c' t2).clock < ticks + 1 := by
    show ¬ t2.clock + c' < ticks + 1
    omega
  have hd : bviSem.dec_clock (ticks+1) (bviProps.inc_clock c' t2) =
      bviProps.inc_clock c' (bviSem.dec_clock (ticks+1) t2) := by
    simp only [bviSem.dec_clock,bviProps.inc_clock]
    congr 1
    omega
  rw [if_neg hck,hd,h2]
  rcases r with v | (e | a) <;> rfl

theorem SR.dec {b} {s : bvlSem.state (Nat × κ) φ} {t : bviSem.state κ φ} (h : SR adj b s t) (n : Nat) :
    SR adj b (bvlSem.dec_clock n s) (bviSem.dec_clock n t) where
  inj := h.inj
  refs := h.refs
  ffi := h.ffi
  global := h.global
  clock := by
    show s.clock - n = t.clock - n
    rw [h.clock]
  oracle := h.oracle
  compile := h.compile
  allocGlobal := h.allocGlobal
  listLength := h.listLength
  fromListByte := h.fromListByte
  toListByte := h.toListByte
  sumListLength := h.sumListLength
  concatByte := h.concatByte
  names := h.names
  ptr := h.ptr
  code := h.code

theorem SR.zero {b} {s : bvlSem.state (Nat × κ) φ} {t : bviSem.state κ φ} (h : SR adj b s t) :
    SR adj b {s with clock := 0} {t with clock := 0} where
  inj := h.inj
  refs := h.refs
  ffi := h.ffi
  global := h.global
  clock := rfl
  oracle := h.oracle
  compile := h.compile
  allocGlobal := h.allocGlobal
  listLength := h.listLength
  fromListByte := h.fromListByte
  toListByte := h.toListByte
  sumListLength := h.sumListLength
  concatByte := h.concatByte
  names := h.names
  ptr := h.ptr
  code := h.code

theorem LAST_map (f : V → V) : ∀ {l : List V}, l ≠ [] → LAST (l.map f) = f (LAST l)
  | [], h => absurd rfl h
  | [_], _ => rfl
  | _ :: y :: l, _ => by
    show LAST ((y :: l).map f) = f (LAST (y :: l))
    exact LAST_map f (by simp)

theorem FRONT_map (f : V → V) : ∀ (l : List V), FRONT (l.map f) = (FRONT l).map f
  | [] => rfl
  | [_] => rfl
  | x :: y :: l => by
    show f x :: FRONT ((y :: l).map f) = f x :: (FRONT (y :: l)).map f
    rw [FRONT_map f (y :: l)]

theorem front_mem : ∀ (l : List V) v, v ∈ FRONT l → v ∈ l
  | [], _, h => h
  | [_], _, h => by simp [FRONT] at h
  | x :: y :: l, v, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · exact List.mem_cons_of_mem _ (front_mem _ _ h)

/-- looking up code in related states -/
theorem find_rel (F : Eqs adj ok) {b} {s : bvlSem.state (Nat × κ) φ} {t : bviSem.state κ φ}
    (hs : SR adj b s t) {dest vs args x} (h : bvlSem.find_code dest vs s.code = some (args,x)) :
    ∃ n c l n1, CE n x c l n1 ∧ Inst l t.code ∧ bvl_handleProof.handle_ok [x] ∧
      (∀ v ∈ args, v ∈ vs) ∧
      bvlSem.find_code (dest.map nm) (vs.map (adj b)) t.code =
        some (args.map (adj b),bvi_let.compile_exp c) := by
  have key : ∀ name arity md, sptree.lookup name s.code = some (arity,x,md) →
      ∃ n c l n1, CE n x c l n1 ∧ Inst l t.code ∧ bvl_handleProof.handle_ok [x] ∧
        sptree.lookup (nm name) t.code = some (arity,bvi_let.compile_exp c,md) := by
    intro name arity md hl
    obtain ⟨n,hn⟩ := hs.code name arity x md hl
    rcases hc : compile_exps n [x] with ⟨c1,aux,n1⟩
    rw [hc] at hn
    obtain ⟨h1,h2,h3⟩ := hn
    obtain ⟨y,rfl,hy⟩ := (compile_exps_rel hc).sing
    exact ⟨n,y,_,n1,hy,h2,h3,h1⟩
  cases dest with
  | some l =>
    simp only [bvlSem.find_code,Option.map] at h ⊢
    split at h
    · rename_i m x' md hl
      split at h
      · rename_i hlen
        cases h
        obtain ⟨n,c,l',n1,k1,k2,k3,k4⟩ := key _ _ _ hl
        refine ⟨n,c,l',n1,k1,k2,k3,fun _ h => h,?_⟩
        rw [k4]
        dsimp only
        rw [if_pos (by rw [List.length_map]; exact hlen)]
      · cases h
    · cases h
  | none =>
    simp only [bvlSem.find_code,Option.map] at h ⊢
    split at h
    · cases h
    · rename_i hne
      split at h
      · rename_i l hlast
        split at h
        · rename_i m x' md hl
          split at h
          · rename_i hlen
            cases h
            obtain ⟨n,c,l',n1,k1,k2,k3,k4⟩ := key _ _ _ hl
            refine ⟨n,c,l',n1,k1,k2,k3,front_mem _,?_⟩
            rw [if_neg (by simpa using hne),LAST_map _ hne,hlast,F.code]
            dsimp only
            rw [k4]
            dsimp only
            rw [if_pos (by rw [List.length_map]; exact hlen),FRONT_map]
          · cases h
        · cases h
      · cases h

theorem inc0 (t : bviSem.state κ φ) : bviProps.inc_clock 0 t = t := rfl

theorem dec_inc1 (t : bviSem.state κ φ) : bviSem.dec_clock (0+1) (bviProps.inc_clock 1 t) = t := by
  simp only [bviSem.dec_clock,bviProps.inc_clock]
  rw [show t.clock + 1 - (0+1) = t.clock by omega]

theorem ne_time_val {vs : List V} : (Rval vs : bviSem.bvi_result) ≠ Rerr (Rabort Rtimeout_error) := by
  intro h; cases h

/-- failing arguments make the compiled operation fail -/
theorem op_fail (op) {c : List bvi.exp} {E : List V} {t t' : bviSem.state κ φ} {e}
    (h : bviSem.evaluate (c,E,t) = (Rerr e,t')) :
    bviSem.evaluate ([compile_op op c],E,t) = (Rerr e,t') := by
  have hne : c ≠ [] := by rintro rfl; rw [ev_nil] at h; cases h
  have he : c.isEmpty = false := by simpa using hne
  have fo : ∀ op, bviSem.evaluate ([.Op op c],E,t) = (Rerr e,t') := by
    intro op; rw [ev_op,h]
  have fl : ∀ x, bviSem.evaluate ([.Let c x],E,t) = (Rerr e,t') := by
    intro x; rw [ev_let,h]
  have fl1 : ∀ x y, bviSem.evaluate ([x],E,t) = (Rerr e,t') →
      bviSem.evaluate ([.Let [x] y],E,t) = (Rerr e,t') := by
    intro x y h; rw [ev_let,h]
  have fl2 : ∀ x y z, bviSem.evaluate ([x],E,t) = (Rerr e,t') →
      bviSem.evaluate ([.Let [x,y] z],E,t) = (Rerr e,t') := by
    intro x y z h; rw [ev_let,ev_cons,h]
  have fc : ∀ l, bviSem.evaluate ([.Call 0 (some l) c none],E,t) = (Rerr e,t') := by
    intro l; rw [ev_call,if_neg (by intro h; simp at h),h]
  unfold compile_op
  split <;> try simp only [he,Bool.false_eq_true,if_false]
  all_goals first
    | exact fo _
    | exact fl _
    | exact fc _
    | exact fl1 _ _ (fo _)
    | (split
       · exact fl2 _ _ _ (fl _)
       · exact fl _)

variable (F : Eqs adj ok) (G : EvalOk (Nat × κ) φ ok)
include F

theorem sim_nil (env) (s : bvlSem.state (Nat × κ) φ) : Sim adj ok [] env s := by
  intro n ys l n2 res s2 t1 b1 he hr hc hs hk hv hi hh hg
  cases hc
  rw [bvlSem.evaluate_def.1] at he
  cases he
  exact ⟨t1,b1,0,ev_nil _ _,hs,fun _ _ => rfl⟩

theorem EL_map (b : Nat → Nat) (env : List V) (v : Nat) (h : v < env.length) :
    EL v (env.map (adj b)) = adj b (EL v env) := by
  have h' : v < (env.map (adj b)).length := by simpa using h
  rw [Aux.EL_eq _ _ h',Aux.EL_eq _ _ h]
  simp

theorem EL_mem (env : List V) (v : Nat) (h : v < env.length) : EL v env ∈ env := by
  rw [Aux.EL_eq _ _ h]; exact List.getElem_mem h

theorem sim_var (v : Nat) (env) (s : bvlSem.state (Nat × κ) φ) : Sim adj ok [.Var v] env s := by
  intro n ys l n2 res s2 t1 b1 he hr hc hs hk hv hi hh hg
  obtain ⟨y,rfl,hc'⟩ := hc.sing
  cases hc'
  rw [bvlSem.evaluate_def.2.2.1] at he
  split at he
  · rename_i hlt
    cases he
    refine ⟨t1,b1,0,?_,hs,fun _ _ => rfl⟩
    rw [ev_var,if_pos (by simpa using hlt),EL_map F _ _ _ hlt]
    rfl
  · cases he; exact absurd rfl hr

include G

theorem sim_cons (x y : bvl.exp) (xs) (env) (s : bvlSem.state (Nat × κ) φ)
    (h1 : Sim adj ok [x] env s) (h2 : ∀ s' : bvlSem.state (Nat × κ) φ, s'.clock ≤ s.clock → Sim adj ok (y::xs) env s') :
    Sim adj ok (x::y::xs) env s := by
  intro n ys l n2 res s2 t1 b1 he hr hc hs hk hv hi hh hg
  cases hc with
  | @cons _ _ _ c cs l1 l2 n1 _ hc1 hc2 =>
  rw [bvlSem.evaluate_def.2.1] at he
  rcases e1 : bvlSem.evaluate ([x],env,s) with ⟨r1,s1⟩
  rw [e1] at he
  have hh' := hh
  rw [bvl_handleProof.handle_ok] at hh'
  have hc1' : CL n [x] [c] l1 n1 := by simpa using CL.cons hc1 (.nil n1)
  have i1 : Inst l1 t1.code := fun p hp => hi p (List.mem_append_left _ hp)
  have i2 : Inst l2 t1.code := fun p hp => hi p (List.mem_append_right _ hp)
  have hcs : ∃ c' cs', cs = c' :: cs' := by cases hc2; exact ⟨_,_,rfl⟩
  obtain ⟨c',cs',rfl⟩ := hcs
  rcases r1 with v1 | e
  · obtain ⟨t2,b2,k,ev,A⟩ := h1.use F G e1 (by intro h; cases h) hc1' hs hk hv i1 hh'.1 hg
    rcases e2 : bvlSem.evaluate (y::xs,env,s1) with ⟨r2,s3⟩
    dsimp only at he
    rw [e2] at he
    have hr2 : r2 ≠ Rerr (Rabort Rtype_error) := by
      rintro rfl; cases he; exact hr rfl
    obtain ⟨t3,b3,k3,ev3,B⟩ := (h2 s1 (bvlSem.evaluate_clock _ _ _ _ _ e1)).use F G e2 hr2 hc2 A.rel A.sok
      A.eok (A.inst _ i2) hh'.2 A.glob
    have hne : v1 ≠ [] := by
      have := bvlProps.evaluate_IMP_LENGTH _ _ _ _ _ e1
      rintro rfl; simp at this
    refine ⟨t3,b3,k+k3,?_,?_,?_⟩
    · rw [ev_cons,← inc_inc,ev_add ev (by intro h; cases h)]
      dsimp only [mres,semanticPrimitivesProps.map_result]
      rw [A.envEq,ev3]
      rcases r2 with vs | e
      · cases he
        dsimp only [mres,semanticPrimitivesProps.map_result]
        have : HD v1 ∈ v1 := by
          cases v1 with
          | nil => exact absurd rfl hne
          | cons a l => exact List.mem_cons_self
        rw [HD_map hne,F.adj_eq B.agree (A.rok _ this)]
        rfl
      · cases he
        rcases e with v | a <;> rfl
    · rcases r2 with vs | e <;> cases he <;> exact B.rel
    · intro a ha
      rw [A.agree a ha,B.agree a (A.dom a ha)]
  · cases he
    obtain ⟨t2,b2,k,ev,A⟩ := h1.use F G e1 hr hc1' hs hk hv i1 hh'.1 hg
    refine ⟨t2,b2,k,?_,A.rel,A.agree⟩
    rw [ev_cons,ev]
    rcases e with v | a <;> rfl

theorem sim_let (xs) (e : bvl.exp) (env) (s : bvlSem.state (Nat × κ) φ) (hne : xs ≠ [])
    (h1 : Sim adj ok xs env s) (h2 : ∀ vs (s' : bvlSem.state (Nat × κ) φ), s'.clock ≤ s.clock → Sim adj ok [e] (vs ++ env) s') :
    Sim adj ok [.Let xs e] env s := by
  intro n ys l n2 res s2 t1 b1 he hr hc hs hk hv hi hh hg
  obtain ⟨y,rfl,hc'⟩ := hc.sing
  cases hc' with
  | let0 => exact absurd rfl hne
  | @let1 _ _ _ c1 c2 l1 l2 n1 _ _ hc1 hc2 =>
  rw [bvlSem.evaluate_def.2.2.2.2.1] at he
  rw [bvl_handleProof.handle_ok,if_neg (by simpa using hne)] at hh
  rcases e1 : bvlSem.evaluate (xs,env,s) with ⟨r1,s1⟩
  rw [e1] at he
  have i1 : Inst l1 t1.code := fun p hp => hi p (List.mem_append_left _ hp)
  have i2 : Inst l2 t1.code := fun p hp => hi p (List.mem_append_right _ hp)
  have hc2' : CL n1 [e] [c2] l2 n2 := by simpa using CL.cons hc2 (.nil n2)
  rcases r1 with v1 | e
  · dsimp only at he
    obtain ⟨t2,b2,k,ev,A⟩ := h1.use F G e1 (by intro h; cases h) hc1 hs hk hv i1 hh.1 hg
    obtain ⟨t3,b3,k3,ev3,B⟩ := (h2 v1 s1 (bvlSem.evaluate_clock _ _ _ _ _ e1)).use F G he hr hc2' A.rel A.sok
      (by
        intro v hm
        rcases List.mem_append.1 hm with hm | hm
        · exact A.rok v hm
        · exact A.eok v hm) (A.inst _ i2) hh.2 A.glob
    refine ⟨t3,b3,k+k3,?_,B.rel,?_⟩
    · rw [ev_let,← inc_inc,ev_add ev (by intro h; cases h)]
      dsimp only [mres,semanticPrimitivesProps.map_result]
      rw [A.envEq,← List.map_append,ev3]
      rfl
    · intro a ha
      rw [A.agree a ha,B.agree a (A.dom a ha)]
  · cases he
    obtain ⟨t2,b2,k,ev,A⟩ := h1.use F G e1 hr hc1 hs hk hv i1 hh.1 hg
    refine ⟨t2,b2,k,?_,A.rel,A.agree⟩
    rw [ev_let,ev]
    rcases e with v | a <;> rfl

theorem sim_if (x1 x2 x3 : bvl.exp) (env) (s : bvlSem.state (Nat × κ) φ)
    (h1 : Sim adj ok [x1] env s) (h2 : ∀ s' : bvlSem.state (Nat × κ) φ, s'.clock ≤ s.clock → Sim adj ok [x2] env s')
    (h3 : ∀ s' : bvlSem.state (Nat × κ) φ, s'.clock ≤ s.clock → Sim adj ok [x3] env s') :
    Sim adj ok [.If x1 x2 x3] env s := by
  intro n ys l n2 res s2 t1 b1 he hr hc hs hk hv hi hh hg
  obtain ⟨y,rfl,hc'⟩ := hc.sing
  cases hc' with
  | @if_ _ _ _ _ c1 c2 c3 l1 l2 l3 n1 n2 _ hc1 hc2 hc3 =>
  rw [bvlSem.evaluate_def.2.2.2.1] at he
  rw [bvl_handleProof.handle_ok] at hh
  rcases e1 : bvlSem.evaluate ([x1],env,s) with ⟨r1,s1⟩
  rw [e1] at he
  have i1 : Inst l1 t1.code := fun p hp => hi p (List.mem_append_left _ (List.mem_append_left _ hp))
  have i2 : Inst l2 t1.code := fun p hp => hi p (List.mem_append_left _ (List.mem_append_right _ hp))
  have i3 : Inst l3 t1.code := fun p hp => hi p (List.mem_append_right _ hp)
  have hc1' := CL.cons hc1 (.nil _)
  have hc2' := CL.cons hc2 (.nil _)
  have hc3' := CL.cons hc3 (.nil _)
  simp only [List.append_nil] at hc1' hc2' hc3'
  rcases r1 with v1 | e
  · dsimp only at he
    obtain ⟨t2,b2,k,ev,A⟩ := h1.use F G e1 (by intro h; cases h) hc1' hs hk hv i1 hh.1 hg
    have hne : v1 ≠ [] := by
      have := bvlProps.evaluate_IMP_LENGTH _ _ _ _ _ e1
      rintro rfl; simp at this
    have hck := bvlSem.evaluate_clock _ _ _ _ _ e1
    split at he
    · rename_i hT
      obtain ⟨t3,b3,k3,ev3,B⟩ := (h2 s1 hck).use F G he hr hc2' A.rel A.sok A.eok (A.inst _ i2) hh.2.1 A.glob
      refine ⟨t3,b3,k+k3,?_,B.rel,?_⟩
      · rw [ev_if,← inc_inc,ev_add ev (by intro h; cases h)]
        dsimp only [mres,semanticPrimitivesProps.map_result]
        rw [HD_map hne,if_pos (F.boolv_eq b2 _ _ hT),A.envEq,ev3]
        rfl
      · intro a ha
        rw [A.agree a ha,B.agree a (A.dom a ha)]
    · rename_i hT
      split at he
      · rename_i hF
        obtain ⟨t3,b3,k3,ev3,B⟩ := (h3 s1 hck).use F G he hr hc3' A.rel A.sok A.eok (A.inst _ i3) hh.2.2 A.glob
        refine ⟨t3,b3,k+k3,?_,B.rel,?_⟩
        · rw [ev_if,← inc_inc,ev_add ev (by intro h; cases h)]
          dsimp only [mres,semanticPrimitivesProps.map_result]
          have hb := F.boolv_eq b2 _ _ hF
          rw [HD_map hne,if_neg (by rw [← hb]; exact boolv_ne),if_pos hb,A.envEq,ev3]
          rfl
        · intro a ha
          rw [A.agree a ha,B.agree a (A.dom a ha)]
      · cases he; exact absurd rfl hr
  · cases he
    obtain ⟨t2,b2,k,ev,A⟩ := h1.use F G e1 hr hc1' hs hk hv i1 hh.1 hg
    refine ⟨t2,b2,k,?_,A.rel,A.agree⟩
    rw [ev_if,ev]
    rcases e with v | a <;> rfl

theorem sim_raise (x : bvl.exp) (env) (s : bvlSem.state (Nat × κ) φ)
    (h1 : Sim adj ok [x] env s) : Sim adj ok [.Raise x] env s := by
  intro n ys l n2 res s2 t1 b1 he hr hc hs hk hv hi hh hg
  obtain ⟨y,rfl,hc'⟩ := hc.sing
  cases hc' with
  | raise hc1 =>
  rw [bvlSem.evaluate_def.2.2.2.2.2.1] at he
  rw [bvl_handleProof.handle_ok] at hh
  have hc1' := CL.cons hc1 (.nil _)
  simp only [List.append_nil] at hc1'
  rcases e1 : bvlSem.evaluate ([x],env,s) with ⟨r1,s1⟩
  rw [e1] at he
  rcases r1 with v1 | e
  · cases he
    obtain ⟨t2,b2,k,ev,A⟩ := h1.use F G e1 (by intro h; cases h) hc1' hs hk hv hi hh hg
    have hne : v1 ≠ [] := by
      have := bvlProps.evaluate_IMP_LENGTH _ _ _ _ _ e1
      rintro rfl; simp at this
    refine ⟨t2,b2,k,?_,A.rel,A.agree⟩
    rw [ev_raise,ev]
    dsimp only [mres,semanticPrimitivesProps.map_result]
    rw [HD_map hne]
    rfl
  · cases he
    obtain ⟨t2,b2,k,ev,A⟩ := h1.use F G e1 hr hc1' hs hk hv hi hh hg
    refine ⟨t2,b2,k,?_,A.rel,A.agree⟩
    rw [ev_raise,ev]
    rcases e with v | a <;> rfl

theorem sim_op (O : OpSim κ φ adj ok) (op) (xs) (env) (s : bvlSem.state (Nat × κ) φ)
    (h1 : Sim adj ok xs env s) : Sim adj ok [.Op op xs] env s := by
  intro n ys l n2 res s2 t1 b1 he hr hc hs hk hv hi hh hg
  obtain ⟨y,rfl,hc'⟩ := hc.sing
  cases hc' with
  | @op _ _ _ c _ _ hc1 =>
  rw [bvlSem.evaluate_def.2.2.2.2.2.2.2.1] at he
  rw [bvl_handleProof.handle_ok] at hh
  rcases e1 : bvlSem.evaluate (xs,env,s) with ⟨r1,s1⟩
  rw [e1] at he
  rcases r1 with v1 | e
  · dsimp only at he
    obtain ⟨t2,b2,k,ev,A⟩ := h1.use F G e1 (by intro h; cases h) hc1 hs hk hv hi hh hg
    have hlen : c.length = v1.length := by
      rw [hc1.length]; exact (bvlProps.evaluate_IMP_LENGTH _ _ _ _ _ e1)
    obtain ⟨O1,O2⟩ := O op c v1 _ _ _ s1 b2 A.rel A.sok A.rok A.glob hlen ev
    have fin : ∀ res s2, Out adj s1.refs b2 [compile_op op c] (env.map (adj b1)) (bviProps.inc_clock k t1) res s2 →
        Out adj s.refs b1 [compile_op op c] (env.map (adj b1)) t1 res s2 := by
      rintro res s2 ⟨t3,b3,k3,ev3,R,ag⟩
      refine ⟨t3,b3,k+k3,by rw [← inc_inc]; exact ev3,R,?_⟩
      intro a ha
      rw [A.agree a ha,ag a (A.dom a ha)]
    have hrev : REVERSE v1 = v1.reverse := rfl
    rw [hrev] at he
    rcases hd : bvlSem.do_app op v1.reverse s1 with ⟨q,s3⟩ | e
    · rw [hd] at he; cases he
      exact fin _ _ (O1 _ _ hd)
    · rw [hd] at he; cases he
      rcases bvlProps.do_app_err _ _ _ _ hd with rfl | ⟨i,x,-,rfl⟩
      · exact absurd rfl hr
      · exact fin _ _ (O2 _ hd (by intro h; cases h))
  · cases he
    obtain ⟨t2,b2,k,ev,A⟩ := h1.use F G e1 hr hc1 hs hk hv hi hh hg
    refine ⟨t2,b2,k,?_,A.rel,A.agree⟩
    rcases e with v | a <;> exact op_fail op ev

omit F G in
theorem SOK.dec {s : bvlSem.state (Nat × κ) φ} (h : SOK ok s) (n : Nat) : SOK ok (bvlSem.dec_clock n s) := h

omit F G in
theorem mres_ne {b : Nat → Nat} {r : BVLres} (hr : r ≠ Rerr (Rabort Rtype_error)) :
    mres adj b r ≠ Rerr (Rabort Rtype_error) := by
  rcases r with v | (e | a)
  · intro h; cases h
  · intro h; cases h
  · intro h'; cases h'; exact hr rfl

theorem sim_tick (x : bvl.exp) (env) (s : bvlSem.state (Nat × κ) φ)
    (h1 : s.clock ≠ 0 → Sim adj ok [x] env (bvlSem.dec_clock 1 s)) : Sim adj ok [.Tick x] env s := by
  intro n ys l n2 res s2 t1 b1 he hr hc hs hk hv hi hh hg
  obtain ⟨y,rfl,hc'⟩ := hc.sing
  cases hc' with
  | tick hc1 =>
  rw [bvlSem.evaluate_def.2.2.2.2.2.2.2.2.1] at he
  rw [bvl_handleProof.handle_ok] at hh
  have hc1' := CL.cons hc1 (.nil _)
  simp only [List.append_nil] at hc1'
  split at he
  · rename_i hz
    cases he
    refine ⟨t1,b1,0,?_,hs,fun _ _ => rfl⟩
    rw [inc0,ev_tick,if_pos (by rw [← hs.clock]; exact hz)]
    rfl
  · rename_i hz
    obtain ⟨t2,b2,k,ev,A⟩ := (h1 hz).use F G he hr hc1' (hs.dec 1) (hk.dec 1) hv hi hh hg
    refine ⟨t2,b2,k,?_,A.rel,A.agree⟩
    have hz' : t1.clock ≠ 0 := by rw [← hs.clock]; exact hz
    rw [ev_tick,if_neg (by show ¬ t1.clock + k = 0; omega)]
    have : bviSem.dec_clock 1 (bviProps.inc_clock k t1) = bviProps.inc_clock k (bviSem.dec_clock 1 t1) := by
      simp only [bviSem.dec_clock,bviProps.inc_clock]
      rw [show t1.clock + k - 1 = t1.clock - 1 + k by omega]
    rw [this,ev]

theorem sim_call (ticks : Nat) (dest : Option Nat) (xs) (env) (s : bvlSem.state (Nat × κ) φ)
    (h1 : Sim adj ok xs env s)
    (h2 : ∀ x args (s' : bvlSem.state (Nat × κ) φ), s'.clock ≤ s.clock → ¬ s'.clock < ticks+1 →
      Sim adj ok [x] args (bvlSem.dec_clock (ticks+1) s')) :
    Sim adj ok [.Call ticks dest xs] env s := by
  intro n ys l n2 res s2 t1 b1 he hr hc hs hk hv hi hh hg
  obtain ⟨y,rfl,hc'⟩ := hc.sing
  cases hc' with
  | @call _ _ _ _ c _ _ hc1 =>
  rw [bvlSem.evaluate_def.2.2.2.2.2.2.2.2.2.2] at he
  rw [bvl_handleProof.handle_ok] at hh
  rcases e1 : bvlSem.evaluate (xs,env,s) with ⟨r1,s1⟩
  rw [e1] at he
  rcases r1 with v1 | e
  · dsimp only at he
    obtain ⟨t2,b2,k,ev,A⟩ := h1.use F G e1 (by intro h; cases h) hc1 hs hk hv hi hh hg
    rcases hf : bvlSem.find_code dest v1 s1.code with _ | ⟨args,x⟩
    · rw [hf] at he; cases he; exact absurd rfl hr
    · rw [hf] at he
      dsimp only at he
      obtain ⟨m,cx,lx,mx,k1,k2,k3,k4,k5⟩ := find_rel F A.rel hf
      split at he
      · rename_i hlt
        cases he
        refine ⟨{t2 with clock := 0},b2,k,?_,A.rel.zero,A.agree⟩
        rw [ev_call,if_neg (by intro h; simp at h),ev]
        dsimp only [mres,semanticPrimitivesProps.map_result]
        rw [k5]
        dsimp only
        rw [if_pos (by rw [← A.rel.clock]; exact hlt)]
        rfl
      · rename_i hge
        have hcx := CL.cons k1 (.nil _)
        simp only [List.append_nil] at hcx
        obtain ⟨t3,b3,kk,ev3,B⟩ := (h2 x args s1 (bvlSem.evaluate_clock _ _ _ _ _ e1) hge).use F G he hr hcx
          (A.rel.dec _) (A.sok.dec _) (fun v hm => A.rok v (k4 v hm)) k2 k3 A.glob
        have hge' : ticks + 1 ≤ t2.clock := by rw [← A.rel.clock]; omega
        refine ⟨t3,b3,k+kk,call_out ev k5 hge' (ev_comp ev3 hr),B.rel,?_⟩
        intro a ha
        rw [A.agree a ha,B.agree a (A.dom a ha)]
  · cases he
    obtain ⟨t2,b2,k,ev,A⟩ := h1.use F G e1 hr hc1 hs hk hv hi hh hg
    refine ⟨t2,b2,k,?_,A.rel,A.agree⟩
    rw [ev_call,if_neg (by intro h; simp at h),ev]
    rcases e with v | a <;> rfl

omit G in
theorem thunk_rel {b} {s : bvlSem.state (Nat × κ) φ} {t : bviSem.state κ φ} (hs : SR adj b s t) {v : V} {m w}
    (h : bvlSem.dest_thunk v s.refs = .IsThunk m w) :
    bviSem.dest_thunk (adj b v) t.refs = .IsThunk m (adj b w) := by
  cases v with
  | RefPtr f r =>
    simp only [bvlSem.dest_thunk] at h
    have hr := hs.refs r
    split at h
    · cases h
    · rename_i m' x hl
      split at h
      · cases h
      · rename_i hf
        cases h
        rw [hl] at hr
        dsimp only at hr
        rw [F.ref]
        simp only [bviSem.dest_thunk]
        rw [hr]
        dsimp only
        rw [if_neg hf]
    · cases h
  | _ => cases h

theorem sim_force (loc v : Nat) (env) (s : bvlSem.state (Nat × κ) φ)
    (h2 : ∀ x args, s.clock ≠ 0 → Sim adj ok [x] args (bvlSem.dec_clock 1 s)) :
    Sim adj ok [.Force loc v] env s := by
  intro n ys l n2 res s2 t1 b1 he hr hc hs hk hv hi hh hg
  obtain ⟨y,rfl,hc'⟩ := hc.sing
  cases hc'
  rw [bvlSem.evaluate_def.2.2.2.2.2.2.2.2.2.1] at he
  split at he
  · cases he; exact absurd rfl hr
  rename_i hlt
  have hlt : v < env.length := Classical.not_not.1 hlt
  have hlt' : ¬ ¬ v < (env.map (adj b1)).length := by simpa using hlt
  dsimp only at he
  split at he
  · rename_i w hw
    cases he
    refine ⟨t1,b1,0,?_,hs,fun _ _ => rfl⟩
    rw [inc0,ev_force,if_neg hlt',EL_map F _ _ _ hlt,thunk_rel F hs hw]
    rfl
  · rename_i f hw
    rcases hf : bvlSem.find_code (some loc) [EL v env,f] s.code with _ | ⟨args,x⟩
    · rw [hf] at he; cases he; exact absurd rfl hr
    · rw [hf] at he
      dsimp only at he
      obtain ⟨m,cx,lx,mx,k1,k2,k3,k4,k5⟩ := find_rel F hs hf
      have hth := thunk_rel F hs hw
      split at he
      · rename_i hz
        cases he
        refine ⟨{t1 with clock := 0},b1,0,?_,hs.zero,fun _ _ => rfl⟩
        rw [inc0,ev_force,if_neg hlt',EL_map F _ _ _ hlt,hth]
        dsimp only
        rw [show [adj b1 (EL v env),adj b1 f] = [EL v env,f].map (adj b1) from rfl]
        rw [show some (nm loc) = (some loc).map nm from rfl,k5]
        dsimp only
        rw [if_pos (by rw [← hs.clock]; exact hz)]
        rfl
      · rename_i hz
        have hcx := CL.cons k1 (.nil _)
        simp only [List.append_nil] at hcx
        have hokv := hv _ (EL_mem F env v hlt)
        have hokf : ok s.refs f := by
          rcases hev : EL v env with i | i | ⟨t,vs⟩ | i | ⟨g,r⟩ <;> rw [hev] at hw <;> try cases hw
          simp only [bvlSem.dest_thunk] at hw
          have h3 := hk.2 r
          split at hw
          · cases hw
          · rename_i hl
            split at hw
            · cases hw
            · cases hw
              rw [hl] at h3
              exact h3
          · cases hw
        obtain ⟨t3,b3,kk,ev3,B⟩ := (h2 x args hz).use F G he hr hcx (hs.dec _) (hk.dec _)
          (by
            intro w hm
            have := k4 w hm
            simp only [List.mem_cons,List.not_mem_nil,or_false] at this
            rcases this with rfl | rfl
            · exact hokv
            · exact hokf) k2 k3 hg
        have hz' : t1.clock ≠ 0 := by rw [← hs.clock]; exact hz
        refine ⟨t3,b3,kk,?_,B.rel,B.agree⟩
        rw [ev_force,if_neg hlt',EL_map F _ _ _ hlt]
        rw [show (bviProps.inc_clock kk t1).refs = t1.refs from rfl,hth]
        dsimp only
        rw [show [adj b1 (EL v env),adj b1 f] = [EL v env,f].map (adj b1) from rfl]
        rw [show (bviProps.inc_clock kk t1).code = t1.code from rfl]
        rw [show some (nm loc) = (some loc).map nm from rfl,k5]
        dsimp only
        rw [if_neg (by show ¬ t1.clock + kk = 0; omega)]
        have : bviSem.dec_clock 1 (bviProps.inc_clock kk t1) = bviProps.inc_clock kk (bviSem.dec_clock 1 t1) := by
          simp only [bviSem.dec_clock,bviProps.inc_clock]
          rw [show t1.clock + kk - 1 = t1.clock - 1 + kk by omega]
        rw [this,ev_comp ev3 hr]
        rcases res with v | (e | a) <;> rfl
  · cases he; exact absurd rfl hr

omit F G in
theorem vars_ok : ∀ (ys : List bvl.exp), ys.all (fun x => decide (bvlProps.isVar x)) →
    bvl_handleProof.handle_ok ys
  | [], _ => by rw [bvl_handleProof.handle_ok]; trivial
  | [y], h => by
    cases y <;> simp [bvlProps.isVar] at h
    rw [bvl_handleProof.handle_ok]; trivial
  | y :: z :: ys, h => by
    rw [bvl_handleProof.handle_ok]
    simp only [List.all_cons,Bool.and_eq_true] at h
    exact ⟨vars_ok [y] (by simpa using h.1),vars_ok (z :: ys) (by
      simp only [List.all_cons,Bool.and_eq_true]; exact h.2)⟩
termination_by ys => ys.length

omit F G in
theorem vars_noraise : ∀ (ys : List bvl.exp), ys.all (fun x => decide (bvlProps.isVar x)) →
    ∀ {env} {s s1 : bvlSem.state (Nat × κ) φ} {r : BVLres}, bvlSem.evaluate (ys,env,s) = (r,s1) →
    ∀ {v}, r ≠ Rerr (Rraise v)
  | [], _, env, s, s1, r, h, v => by
    rw [bvlSem.evaluate_def.1] at h; cases h; intro h; cases h
  | [y], hy, env, s, s1, r, h, v => by
    cases y <;> simp [bvlProps.isVar] at hy
    rw [bvlSem.evaluate_def.2.2.1] at h
    split at h <;> cases h <;> intro h <;> cases h
  | y :: z :: ys, hy, env, s, s1, r, h, v => by
    simp only [List.all_cons,Bool.and_eq_true] at hy
    rw [bvlSem.evaluate_def.2.1] at h
    rcases e1 : bvlSem.evaluate ([y],env,s) with ⟨r1,s2⟩
    rw [e1] at h
    have k1 := @vars_noraise [y] (by simpa using hy.1) _ _ _ _ e1 v
    rcases r1 with v1 | e
    · dsimp only at h
      rcases e2 : bvlSem.evaluate (z::ys,env,s2) with ⟨r2,s3⟩
      rw [e2] at h
      have k2 := @vars_noraise (z::ys) (by simp only [List.all_cons,Bool.and_eq_true]; exact hy.2) _ _ _ _ e2 v
      rcases r2 with v2 | e
      · cases h; intro h; cases h
      · cases h; exact k2
    · cases h; exact k1
termination_by ys => ys.length

/-- code outside the arguments of a function does not matter -/
def Bound (κ φ : Type) : Prop := ∀ y vs (s : bvlSem.state (Nat × κ) φ) env,
  bvlProps.bVarBound vs.length [y] → bvlSem.evaluate ([y],vs ++ env,s) = bvlSem.evaluate ([y],vs,s)

variable (HB : Bound κ φ)
include HB

theorem body_run {ys : List bvl.exp} {y : bvl.exp} {env vs} {s s1 s2 : bvlSem.state (Nat × κ) φ} {res : BVLres}
    (h1 : Sim adj ok ys env s)
    (h2 : ∀ vs (s' : bvlSem.state (Nat × κ) φ), s'.clock ≤ s.clock → Sim adj ok [y] vs s')
    (e1 : bvlSem.evaluate (ys,env,s) = (Rval vs,s1))
    (e2 : bvlSem.evaluate ([y],vs ++ env,s1) = (res,s2)) (hr : res ≠ Rerr (Rabort Rtype_error))
    (hvar : ys.all (fun x => decide (bvlProps.isVar x))) (hbd : bvlProps.bVarBound ys.length [y])
    (hh : bvl_handleProof.handle_ok [y])
    {n n1 n2 c1 c2 l1 l2} (hc1 : CL n ys c1 l1 n1) (hc2 : CE n1 y c2 l2 n2) {t1 : bviSem.state κ φ} {b1}
    (hs : SR adj b1 s t1) (hk : SOK ok s) (hv : ∀ v ∈ env, ok s.refs v)
    (i1 : Inst l1 t1.code) (i2 : Inst l2 t1.code) (hg : IS_SOME t1.global) {L : Nat}
    (hL : Inst [(L,ys.length,bvi_let.compile_exp c2)] t1.code) :
    ∃ t2 b2 k t3 b3 k3,
      bviSem.evaluate (c1,env.map (adj b1),bviProps.inc_clock k t1) = (Rval (vs.map (adj b2)),t2) ∧
      bviSem.evaluate ([bvi_let.compile_exp c2],vs.map (adj b2),bviProps.inc_clock k3 t2) = (mres adj b3 res,t3) ∧
      bvlSem.find_code (some L) (vs.map (adj b2)) t2.code = some (vs.map (adj b2),bvi_let.compile_exp c2) ∧
      SR adj b3 s2 t3 ∧ SOK ok s2 ∧ resok ok s2.refs res ∧ (∀ a, FDOM s.refs a → b1 a = b3 a) ∧
      (∀ v, ok s.refs v → ok s2.refs v) ∧ (∀ l, Inst l t1.code → Inst l t3.code) ∧ IS_SOME t3.global ∧
      s2.clock ≤ s.clock ∧ (∀ a, FDOM s.refs a → FDOM s2.refs a) := by
  obtain ⟨t2,b2,k,ev,A⟩ := h1.use F G e1 (by intro h; cases h) hc1 hs hk hv i1 (vars_ok _ hvar) hg
  have hlen := bvlProps.evaluate_IMP_LENGTH _ _ _ _ _ e1
  rw [HB _ _ _ _ (by rw [← hlen]; exact hbd)] at e2
  have hc2' := CL.cons hc2 (.nil _)
  simp only [List.append_nil] at hc2'
  have hck := bvlSem.evaluate_clock _ _ _ _ _ e1
  obtain ⟨t3,b3,k3,ev3,B⟩ := (h2 vs s1 hck).use F G e2 hr hc2' A.rel A.sok A.rok (A.inst _ i2) hh A.glob
  obtain ⟨md,hmd⟩ := A.inst _ hL _ (List.mem_singleton.2 rfl)
  refine ⟨t2,b2,k,t3,b3,k3,ev,ev_comp ev3 hr,?_,B.rel,B.sok,B.rok,?_,fun v h => B.okm v (A.okm v h),
    fun l h => B.inst l (A.inst l h),B.glob,Nat.le_trans (bvlSem.evaluate_clock _ _ _ _ _ e2) hck,
    fun a h => B.dom a (A.dom a h)⟩
  · simp only [bvlSem.find_code]
    rw [hmd]
    dsimp only
    rw [if_pos (by rw [List.length_map]; exact hlen.symm)]
  · intro a ha
    rw [A.agree a ha,B.agree a (A.dom a ha)]

omit F G HB in
/-- run a call of an auxiliary function, up to its result -/
theorem call_aux {c1 : List bvi.exp} {x : bvi.exp} {h : Option bvi.exp} {E vs : List V} {t1 t2 : bviSem.state κ φ}
    {k k3 L : Nat} (e1 : bviSem.evaluate (c1,E,bviProps.inc_clock k t1) = (Rval vs,t2))
    (hf : bvlSem.find_code (some L) vs t2.code = some (vs,x)) :
    bviSem.evaluate ([.Call 0 (some L) c1 h],E,bviProps.inc_clock (k+(1+k3)) t1) =
      match bviSem.evaluate ([x],vs,bviProps.inc_clock k3 t2) with
      | (.Rerr (.Rraise (.Exn v)),t) =>
        if h = none then (Rerr (Rraise (.Exn v)),t) else
          match bviSem.evaluate ([HOL.THE h],v::E,t) with
          | (.Rerr (.Rraise (.Ret _)),s2) => (Rerr (Rabort Rtype_error),s2)
          | res => res
      | (.Rerr (.Rraise (.Ret _)),t) => (Rerr (Rabort Rtype_error),t)
      | res => res := by
  rw [ev_call,if_neg (by intro h; simp at h),← inc_inc,ev_add e1 (by intro h; cases h)]
  dsimp only
  rw [show (bviProps.inc_clock (1+k3) t2).code = t2.code from rfl,hf]
  dsimp only
  rw [if_neg (by show ¬ t2.clock + (1+k3) < 0+1; omega)]
  have : bviSem.dec_clock (0+1) (bviProps.inc_clock (1+k3) t2) = bviProps.inc_clock k3 t2 := by
    simp only [bviSem.dec_clock,bviProps.inc_clock]
    rw [show t2.clock + (1+k3) - (0+1) = t2.clock + k3 by omega]
  rw [this]
  rcases bviSem.evaluate ([x],vs,bviProps.inc_clock k3 t2) with ⟨_ | ((_ | _) | _),_⟩ <;> rfl

theorem sim_let0 (ys) (y : bvl.exp) (env) (s : bvlSem.state (Nat × κ) φ)
    (h1 : Sim adj ok ys env s)
    (h2 : ∀ vs (s' : bvlSem.state (Nat × κ) φ), s'.clock ≤ s.clock → Sim adj ok [y] vs s') :
    Sim adj ok [.Let [] (.Let ys y)] env s := by
  intro n zs l n2 res s2 t1 b1 he hr hc hs hk hv hi hh hg
  obtain ⟨z,rfl,hc'⟩ := hc.sing
  cases hc' with
  | let1 h => exact absurd rfl h
  | @let0 _ _ c1 c2 l1 l2 n1 m hc1 hc2 =>
  rw [bvlSem.evaluate_def.2.2.2.2.1,bvlSem.evaluate_def.1] at he
  dsimp only at he
  rw [List.nil_append,bvlSem.evaluate_def.2.2.2.2.1] at he
  rw [bvl_handleProof.handle_ok,if_pos (by rfl)] at hh
  obtain ⟨⟨hvar,hbd⟩,hho⟩ := hh
  have hho := hho ys y rfl
  have i1 : Inst l1 t1.code := fun p hp => hi p (List.mem_append_left _ (List.mem_append_left _ hp))
  have i2 : Inst l2 t1.code := fun p hp => hi p (List.mem_append_left _ (List.mem_append_right _ hp))
  have i3 := fun p hp => hi p (List.mem_append_right _ hp)
  rcases e1 : bvlSem.evaluate (ys,env,s) with ⟨r1,s1⟩
  rw [e1] at he
  rcases r1 with vs | e
  · dsimp only at he
    obtain ⟨t2,b2,k,t3,b3,k3,a1,a2,a3,a4,-,-,a5,-⟩ :=
      body_run F G HB h1 h2 e1 he hr hvar hbd hho hc1 hc2 hs hk hv i1 i2 hg i3
    refine ⟨t3,b3,_,(call_aux (k3 := k3) a1 a3).trans ?_,a4,a5⟩
    rw [a2]
    rcases res with v | (e | a) <;> rfl
  · cases he
    obtain ⟨t2,b2,k,ev,A⟩ := h1.use F G e1 hr hc1 hs hk hv i1 (vars_ok _ hvar) hg
    refine ⟨t2,b2,k,?_,A.rel,A.agree⟩
    rw [ev_call,if_neg (by intro h; simp at h),ev]
    rcases e with v | a <;> rfl

theorem sim_handle (ys) (y x2 : bvl.exp) (env) (s : bvlSem.state (Nat × κ) φ)
    (h1 : Sim adj ok ys env s)
    (h2 : ∀ vs (s' : bvlSem.state (Nat × κ) φ), s'.clock ≤ s.clock → Sim adj ok [y] vs s')
    (h3 : ∀ vs (s' : bvlSem.state (Nat × κ) φ), s'.clock ≤ s.clock → Sim adj ok [x2] vs s') :
    Sim adj ok [.Handle (.Let ys y) x2] env s := by
  intro n zs l n2 res s2 t1 b1 he hr hc hs hk hv hi hh hg
  obtain ⟨z,rfl,hc'⟩ := hc.sing
  cases hc' with
  | @handle _ _ _ c1 c2 c3 l1 l2 l3 n1 m1 m hc1 hc2 hc3 =>
  rw [bvlSem.evaluate_def.2.2.2.2.2.2.1,bvlSem.evaluate_def.2.2.2.2.1] at he
  rw [bvl_handleProof.handle_ok] at hh
  obtain ⟨hvar,hbd,hho,hh3⟩ := hh
  have i1 : Inst l1 t1.code := fun p hp =>
    hi p (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hp)))
  have i2 : Inst l2 t1.code := fun p hp =>
    hi p (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hp)))
  have i3 : Inst l3 t1.code := fun p hp => hi p (List.mem_append_left _ (List.mem_append_right _ hp))
  have i4 := fun p hp => hi p (List.mem_append_right _ hp)
  rcases e1 : bvlSem.evaluate (ys,env,s) with ⟨r1,s1⟩
  rw [e1] at he
  rcases r1 with vs | e
  · dsimp only at he
    rcases e2 : bvlSem.evaluate ([y],vs ++ env,s1) with ⟨r2,s3⟩
    rw [e2] at he
    have hr2 : r2 ≠ Rerr (Rabort Rtype_error) := by
      rintro rfl; cases he; exact hr rfl
    obtain ⟨t2,b2,k,t3,b3,k3,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12⟩ :=
      body_run F G HB h1 h2 e1 e2 hr2 hvar hbd hho hc1 hc2 hs hk hv i1 i2 hg i4
    rcases r2 with v | (v | a)
    · cases he
      refine ⟨t3,b3,_,(call_aux (k3 := k3) a1 a3).trans ?_,a4,a7⟩
      rw [a2]; rfl
    · dsimp only at he
      have hc3' := CL.cons hc3 (.nil _)
      simp only [List.append_nil] at hc3'
      obtain ⟨t4,b4,k4,ev4,D⟩ := (h3 (v::env) s3 a11).use F G he hr hc3' a4 a5
        (by
          intro w hm
          rcases List.mem_cons.1 hm with rfl | hm
          · exact a6
          · exact a8 w (hv w hm)) (a9 _ i3) hh3 a10
      refine ⟨t4,b4,_,(call_aux (k3 := k3+k4) a1 a3).trans ?_,D.rel,?_⟩
      · rw [← inc_inc,ev_add a2 (by intro h; cases h)]
        dsimp only [mres,semanticPrimitivesProps.map_result,semanticPrimitivesProps.map_error_result]
        rw [if_neg (by intro h; cases h)]
        rw [F.adj_map a7 hv]
        rw [show HOL.THE (some c3) = c3 from rfl,← List.map_cons,ev4]
        rcases res with v | (e | a) <;> rfl
      · intro a ha
        rw [a7 a ha,D.agree a (a12 a ha)]
    · cases he
      refine ⟨t3,b3,_,(call_aux (k3 := k3) a1 a3).trans ?_,a4,a7⟩
      rw [a2]; rfl
  · have he' : (Rerr e,s1) = (res,s2) := by
      rcases e with v | a
      · -- variables do not raise
        exact absurd rfl (vars_noraise _ hvar e1)
      · exact he
    cases he'
    obtain ⟨t2,b2,k,ev,A⟩ := h1.use F G e1 hr hc1 hs hk hv i1 (vars_ok _ hvar) hg
    refine ⟨t2,b2,k,?_,A.rel,A.agree⟩
    rw [ev_call,if_neg (by intro h; simp at h),ev]
    rcases e with v | a <;> rfl

theorem core (O : OpSim κ φ adj ok) : ∀ k m xs env (s : bvlSem.state (Nat × κ) φ),
    s.clock ≤ k → bvl.Aux.exps_size xs ≤ m → Sim adj ok xs env s := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k IHk =>
  intro m
  induction m with
  | zero =>
    intro xs env s hk hm
    cases xs with
    | nil => exact sim_nil F env s
    | cons x xs => simp only [bvl.Aux.exps_size] at hm; omega
  | succ m IHm =>
    intro xs env s hk hm
    have szp := size_pos
    match xs with
    | [] => exact sim_nil F env s
    | x :: y :: xs =>
      simp only [bvl.Aux.exps_size] at hm
      have := szp x
      have := szp y
      refine sim_cons F G x y xs env s (IHm _ _ _ hk ?_) (fun s' h => IHm _ _ _ (Nat.le_trans h hk) ?_) <;>
        simp only [bvl.Aux.exps_size] <;> omega
    | [.Var v] => exact sim_var F v env s
    | [.If a b c] =>
      simp only [bvl.Aux.exps_size,bvl.exp_size] at hm
      have := szp a
      have := szp b
      have := szp c
      refine sim_if F G a b c env s (IHm _ _ _ hk ?_) (fun s' h => IHm _ _ _ (Nat.le_trans h hk) ?_)
        (fun s' h => IHm _ _ _ (Nat.le_trans h hk) ?_) <;>
        simp only [bvl.Aux.exps_size] <;> omega
    | [.Raise a] =>
      simp only [bvl.Aux.exps_size,bvl.exp_size] at hm
      refine sim_raise F G a env s (IHm _ _ _ hk ?_)
      simp only [bvl.Aux.exps_size]; omega
    | [.Tick a] =>
      refine sim_tick F G a env s (fun hz => IHk (k-1) (by omega) _ _ _ _ ?_ (Nat.le_refl _))
      show s.clock - 1 ≤ k - 1
      omega
    | [.Force a b] =>
      refine sim_force F G a b env s (fun x args hz => IHk (k-1) (by omega) _ _ _ _ ?_ (Nat.le_refl _))
      show s.clock - 1 ≤ k - 1
      omega
    | [.Op op xs] =>
      simp only [bvl.Aux.exps_size,bvl.exp_size] at hm
      exact sim_op F G O op xs env s (IHm _ _ _ hk (by omega))
    | [.Call ticks dest xs] =>
      simp only [bvl.Aux.exps_size,bvl.exp_size] at hm
      refine sim_call F G ticks dest xs env s (IHm _ _ _ hk (by omega))
        (fun x args s' h hz => IHk (k-1) (by omega) _ _ _ _ ?_ (Nat.le_refl _))
      show s'.clock - (ticks+1) ≤ k - 1
      omega
    | [.Let (a::xs) e] =>
      simp only [bvl.Aux.exps_size,bvl.exp_size] at hm
      have := szp a
      refine sim_let F G (a::xs) e env s (by simp) (IHm _ _ _ hk ?_)
        (fun vs s' h => IHm _ _ _ (Nat.le_trans h hk) ?_) <;>
        simp only [bvl.Aux.exps_size] <;> omega
    | [.Let [] e] =>
      by_cases h : ∃ ys y, e = .Let ys y
      · obtain ⟨ys,y,rfl⟩ := h
        simp only [bvl.Aux.exps_size,bvl.exp_size] at hm
        refine sim_let0 F G HB ys y env s (IHm _ _ _ hk ?_)
          (fun vs s' h => IHm _ _ _ (Nat.le_trans h hk) ?_)
        · omega
        · simp only [bvl.Aux.exps_size]; omega
      · intro n zs l n2 res s2 t1 b1 he hr hc hs hk hv hi hh hg
        rw [bvl_handleProof.handle_ok,if_pos (by rfl)] at hh
        cases e <;> first | exact absurd ⟨_,_,rfl⟩ h | exact hh.1.elim
    | [.Handle x1 x2] =>
      by_cases h : ∃ ys y, x1 = .Let ys y
      · obtain ⟨ys,y,rfl⟩ := h
        simp only [bvl.Aux.exps_size,bvl.exp_size] at hm
        refine sim_handle F G HB ys y x2 env s (IHm _ _ _ hk ?_)
          (fun vs s' h => IHm _ _ _ (Nat.le_trans h hk) ?_)
          (fun vs s' h => IHm _ _ _ (Nat.le_trans h hk) ?_)
        · omega
        · simp only [bvl.Aux.exps_size]; omega
        · simp only [bvl.Aux.exps_size]; omega
      · intro n zs l n2 res s2 t1 b1 he hr hc hs hk hv hi hh hg
        cases x1 <;> first
          | exact absurd ⟨_,_,rfl⟩ h
          | (rw [bvl_handleProof.handle_ok] at hh; exact hh.elim; done)
          | (simp [bvl_handleProof.handle_ok] at hh; done)

end
end Aux.M11PartF
