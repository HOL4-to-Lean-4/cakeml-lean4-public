import CakeML.Aux.M11PartC.BviTailScan
import CakeML.Aux.M11PartC.BviTr

/-! The simulation for the introduction of tail recursion, for an abstract state relation -/

open Classical
noncomputable section
namespace Aux.M11PartC.BviSim
open HOL bvi bvi_tailrec backend_common
open semanticPrimitives (result error_result Rval Rerr Rabort Rraise Rtype_error Rtimeout_error)
open Aux.M11PartC.BviEv Aux.M11PartC.BviTail
local notation "evaluate" => bviSem.evaluate
set_option maxHeartbeats 1000000

variable {κ κ' φ : Type}

/-! the accumulator -/

def numOf : bvlSem.v → Int | .Number k => k | _ => 0
def lstOf (v : bvlSem.v) : List bvlSem.v := (bvlSem.v_to_list v).getD []

/-- the accumulator `a` combined with the value `v` -/
def opv : assoc_op → bvlSem.v → bvlSem.v → bvlSem.v
  | .Plus, a, v => .Number (numOf v + numOf a)
  | .Times, a, v => .Number (numOf v * numOf a)
  | .Append, a, v => bvlSem.list_to_v (lstOf v ++ lstOf a)
  | .Noop, _, v => v

def idv : assoc_op → bvlSem.v
  | .Plus => .Number 0 | .Times => .Number 1 | .Append => .Block nil_tag [] | .Noop => .Number 6333

theorem lst_ltv (l : List bvlSem.v) : lstOf (bvlSem.list_to_v l) = l := by rw [lstOf, ltv_vtl]; rfl

theorem opv_ok (op : assoc_op) (h : op ≠ .Noop) (a v : bvlSem.v) : tyOk (op_type op) (opv op a v) := by
  cases op with
  | Plus => exact num_ok _
  | Times => exact num_ok _
  | Append => exact ⟨fun h => (by cases h), fun _ => ⟨_, ltv_vtl _⟩⟩
  | Noop => exact absurd rfl h

theorem opv_id (op : assoc_op) (v : bvlSem.v) (h : tyOk (op_type op) v) : opv op (idv op) v = v := by
  cases op with
  | Plus => obtain ⟨k, rfl⟩ := h.1 rfl; simp [opv, idv, numOf]
  | Times => obtain ⟨k, rfl⟩ := h.1 rfl; simp [opv, idv, numOf]
  | Append =>
    obtain ⟨ys, hy⟩ := h.2 rfl
    have h1 : lstOf v = ys := by rw [lstOf, hy]; rfl
    have h2 : lstOf (.Block nil_tag []) = [] := by rw [lstOf, vtl_nil, if_pos rfl]; rfl
    rw [opv, idv, h1, h2, List.append_nil]
    exact BviTail.list_to_v_imp _ _ hy
  | Noop => rfl

theorem idv_ok (op : assoc_op) : tyOk (op_type op) (idv op) := by
  cases op with
  | Plus => exact num_ok _
  | Times => exact num_ok _
  | Append => exact ⟨fun h => (by cases h), fun _ => ⟨[], by rw [idv, vtl_nil, if_pos rfl]⟩⟩
  | Noop => exact tyOk_Any _

theorem opv_assoc (op : assoc_op) (a b v : bvlSem.v) : opv op (opv op a b) v = opv op a (opv op b v) := by
  cases op with
  | Plus => simp only [opv, numOf, Int.add_assoc]
  | Times => simp only [opv, numOf, Int.mul_assoc]
  | Append => simp only [opv, lst_ltv, List.append_assoc]
  | Noop => rfl

theorem opv_app (op : assoc_op) (h : op ≠ .Noop) (a v : bvlSem.v) (ha : tyOk (op_type op) a)
    (hv : tyOk (op_type op) v) (s : bviSem.state κ φ) :
    bviSem.do_app (to_op op) [v,a] s = Rval (opv op a v,s) := by
  cases op with
  | Plus =>
    obtain ⟨k, rfl⟩ := ha.1 rfl
    obtain ⟨j, rfl⟩ := hv.1 rfl
    exact int_app .Add (by simp) (by simp) (by simp) _ s
  | Times =>
    obtain ⟨k, rfl⟩ := ha.1 rfl
    obtain ⟨j, rfl⟩ := hv.1 rfl
    exact int_app .Mult (by simp) (by simp) (by simp) _ s
  | Append =>
    obtain ⟨k, hk⟩ := ha.2 rfl
    obtain ⟨j, hj⟩ := hv.2 rfl
    rw [to_op, append_app, opv, lstOf, lstOf, hk, hj]; rfl
  | Noop => exact absurd rfl h

theorem opv_comm (op : assoc_op) (h : op ≠ .Append) (h2 : op ≠ .Noop) (a v : bvlSem.v) : opv op a v = opv op v a := by
  cases op with
  | Plus => simp only [opv, Int.add_comm]
  | Times => simp only [opv, Int.mul_comm]
  | Append => exact absurd rfl h
  | Noop => exact absurd rfl h2

theorem op_err (op : assoc_op) (vs : List bvlSem.v) (s : bviSem.state κ φ) (e)
    (h : bviSem.do_app (to_op op) vs s = Rerr e) : e = Rabort Rtype_error := by
  cases op with
  | Plus =>
    rw [to_op, int_app .Add (by simp) (by simp) (by simp)] at h
    split at h <;> cases h; rfl
  | Times =>
    rw [to_op, int_app .Mult (by simp) (by simp) (by simp)] at h
    split at h <;> cases h; rfl
  | Noop =>
    rw [to_op, int_app .Mod (by simp) (by simp) (by simp)] at h
    split at h <;> cases h; rfl
  | Append =>
    rcases vs with _|⟨x,_|⟨y,_|⟨z,xs⟩⟩⟩
    · have h' : (Rerr (Rabort Rtype_error) : result (bvlSem.v × bviSem.state κ φ) _) = Rerr e := by
        rw [← h, to_op, bviSem.do_app, if_neg (by simp)]; rfl
      cases h'; rfl
    · have h' : (Rerr (Rabort Rtype_error) : result (bvlSem.v × bviSem.state κ φ) _) = Rerr e := by
        rw [← h, to_op, bviSem.do_app, if_neg (by simp)]; rfl
      cases h'; rfl
    · rw [to_op, append_app] at h
      split at h <;> cases h; rfl
    · have h' : (Rerr (Rabort Rtype_error) : result (bvlSem.v × bviSem.state κ φ) _) = Rerr e := by
        rw [← h, to_op, bviSem.do_app, if_neg (by simp)]; rfl
      cases h'; rfl

/-- the result of applying the operation to the accumulator and a result -/
def appR (op : assoc_op) (a : bvlSem.v) (r : bviSem.bvi_result) : bviSem.bvi_result :=
  match r with | .Rval vs => Rval [opv op a (HD vs)] | .Rerr e => Rerr e

/-! the state relation -/

/-- `n` is the name of the optimised version of `loc` in the code `c` -/
def Opt {μ : Type} (loc arity : Nat) (x : bvi.exp) (n : Nat) (c : HOL.num_map (Nat × bvi.exp × μ)) (op : assoc_op) :
    Prop :=
  op ≠ .Noop ∧ (scan_expr_sing (List.replicate arity .Any) loc x).2.2.2 = some op ∧
  (scan_expr_sing (List.replicate arity .Any) loc x).2.1 = op_type op ∧
  ∃ md, sptree.lookup n c = some (arity+1,(rewrite loc n op arity (List.replicate arity .Any) x).2,md)

structure Sim (SR : bviSem.state κ φ → bviSem.state κ' φ → Prop) : Prop where
  clk : ∀ {s t}, SR s t → t.clock = s.clock
  refs : ∀ {s t}, SR s t → t.refs = s.refs
  setclk : ∀ {s t} k, SR s t → SR {s with clock := k} {t with clock := k}
  app : ∀ {s t op vs v s2}, SR s t → bviSem.do_app op vs s = Rval (v,s2) →
    ∃ t2, bviSem.do_app op vs t = Rval (v,t2) ∧ SR s2 t2
  err : ∀ {s t op vs e}, SR s t → bviSem.do_app op vs s = Rerr e → e ≠ Rabort Rtype_error →
    bviSem.do_app op vs t = Rerr e
  code : ∀ {s t loc arity x md}, SR s t → sptree.lookup loc s.code = some (arity,x,md) →
    sptree.lookup loc t.code = some (arity,x,md) ∨
    ∃ op n e md2, sptree.lookup loc t.code = some (arity,e,md2) ∧ Opt loc arity x n t.code op ∧
      ∀ (vs : List bvlSem.v) (u : bviSem.state κ' φ), vs.length = arity → evaluate ([e],vs,u) =
        evaluate ([(rewrite loc n op arity (List.replicate arity .Any) x).2],vs ++ [idv op] ++ vs,u)

variable (SR : bviSem.state κ φ → bviSem.state κ' φ → Prop)

abbrev TE : bviSem.bvi_result := Rerr (Rabort Rtype_error)

def R1 (xs : List bvi.exp) (s : bviSem.state κ φ) : Prop :=
  ∀ env1 env2 s' r t, SR s s' → env1 <+: env2 → evaluate (xs,env1,s) = (r,t) → r ≠ TE →
    ∃ t', evaluate (xs,env2,s') = (r,t') ∧ SR t t'

def R2 (x : bvi.exp) (s : bviSem.state κ φ) : Prop :=
  ∀ env1 env2 s' r t loc n op arity e md ts a op1, SR s s' → env1 <+: env2 → env2[env1.length]? = some a →
    op ≠ .Noop → tyOk (op_type op) a → tyR env1 ts → sptree.lookup loc s.code = some (arity,e,md) →
    Opt loc arity e n s'.code op → (scan_expr_sing ts loc x).2.2.2 = some op1 →
    (scan_expr_sing ts loc x).2.1 = op_type op → evaluate ([x],env1,s) = (r,t) → r ≠ TE →
    ∃ t', evaluate ([(rewrite loc n op env1.length ts x).2],env2,s') = (appR op a r,t') ∧ SR t t'

variable {SR}

theorem opt_mono {loc arity : Nat} {x : bvi.exp} {n : Nat} {op : assoc_op} {xs env} {s t : bviSem.state κ φ} {r}
    (h : Opt loc arity x n s.code op) (he : evaluate (xs,env,s) = (r,t)) : Opt loc arity x n t.code op := by
  obtain ⟨h1, h2, h3, md, h4⟩ := h
  exact ⟨h1, h2, h3, md, BviTr.ev_code n _ _ _ _ _ _ he h4⟩

theorem rep_tyR (vs : List bvlSem.v) : tyR vs (List.replicate vs.length .Any) := by
  refine ⟨by simp, ?_⟩
  intro i v t _ ht
  rw [List.getElem?_replicate] at ht
  split at ht <;> cases ht
  exact tyOk_Any _

theorem sim_dec (H : Sim SR) (k : Nat) {s : bviSem.state κ φ} {s' : bviSem.state κ' φ} (hs : SR s s') :
    SR (bviSem.dec_clock k s) (bviSem.dec_clock k s') := by
  have := H.setclk (s.clock - k) hs
  unfold bviSem.dec_clock
  rw [H.clk hs]; exact this

/-- function bodies -/
theorem body_sim (H : Sim SR) (c : Nat)
    (IH : ∀ s, s.clock < c → ∀ x, R1 SR [x] s ∧ R2 SR x s) (s : bviSem.state κ φ) (s' : bviSem.state κ' φ)
    (hc : s.clock ≤ c) (hs : SR s s') (k : Nat) (d : Option Nat) (vs : List bvlSem.v) (r t)
    (h : bodyRes k d vs s = (r,t)) (hr : r ≠ TE) : ∃ t', bodyRes k d vs s' = (r,t') ∧ SR t t' := by
  -- the body found in the source, with the matching body in the target
  have key : ∀ args x, bvlSem.find_code d vs s.code = some (args,x) →
      ∃ x', bvlSem.find_code d vs s'.code = some (args,x') ∧ ∀ u u' r t, u.clock < c → SR u u' →
        u.code = s.code → u'.code = s'.code →
        evaluate ([x],args,u) = (r,t) → r ≠ TE → ∃ t', evaluate ([x'],args,u') = (r,t') ∧ SR t t' := by
    have base : ∀ loc args arity x md, sptree.lookup loc s.code = some (arity,x,md) → args.length = arity →
        ∃ x' md2, sptree.lookup loc s'.code = some (arity,x',md2) ∧ ∀ u u' r t, u.clock < c → SR u u' →
        u.code = s.code → u'.code = s'.code →
        evaluate ([x],args,u) = (r,t) → r ≠ TE → ∃ t', evaluate ([x'],args,u') = (r,t') ∧ SR t t' := by
      intro loc args arity x md hl ha
      rcases H.code hs hl with h1 | ⟨op, n, e, md2, h1, h2, h3⟩
      · refine ⟨x, md, h1, ?_⟩
        intro u u' r t hu huu _ _ he hr
        exact (IH u hu x).1 args args u' r t huu (List.prefix_refl _) he hr
      · refine ⟨e, md2, h1, ?_⟩
        intro u u' r t hu huu hc1 hc2 he hr
        subst ha
        obtain ⟨t', h4, h5⟩ := (IH u hu x).2 args (args ++ [idv op] ++ args) u' r t loc n op args.length x md
          (List.replicate args.length .Any) (idv op) op huu
          (by rw [List.append_assoc]; exact List.prefix_append _ _) (by simp) h2.1 (idv_ok op) (rep_tyR args)
          (by rw [hc1]; exact hl) (by rw [hc2]; exact h2) h2.2.1 h2.2.2.1 he hr
        refine ⟨t', ?_, h5⟩
        rw [h3 _ _ rfl, h4]
        cases r with
        | Rerr e => rfl
        | Rval ws =>
          obtain ⟨w, rfl⟩ := ev_one he
          have h6 := ((scan_ty loc).1 x _ args u t w (rep_tyR args) he).2
          rw [h2.2.2.1] at h6
          simp only [appR, HD, opv_id op w h6]
    intro args x hf
    cases d with
    | some loc =>
      simp only [bvlSem.find_code] at hf ⊢
      split at hf
      · rename_i arity y md hl
        split at hf
        · rename_i ha
          cases hf
          obtain ⟨x', md2, h1, h2⟩ := base loc vs arity x md hl ha
          exact ⟨x', by rw [h1]; simp [ha], h2⟩
        · cases hf
      · cases hf
    | none =>
      simp only [bvlSem.find_code] at hf ⊢
      split at hf
      · cases hf
      · rename_i hn
        rw [if_neg hn]
        split at hf
        · rename_i loc hla
          split at hf
          · rename_i arity y md hl
            split at hf
            · rename_i ha
              cases hf
              obtain ⟨x', md2, h1, h2⟩ := base loc (FRONT vs) arity x md hl
                (by rw [_root_.Aux.FRONT_eq, List.length_dropLast]; omega)
              exact ⟨x', by rw [h1]; simp [ha], h2⟩
            · cases hf
          · cases hf
        · cases hf
  unfold bodyRes at h ⊢
  rcases hf : bvlSem.find_code d vs s.code with _|⟨args,x⟩ <;> rw [hf] at h <;> simp only at h
  · cases h; exact absurd rfl hr
  · obtain ⟨x', h1, h2⟩ := key args x hf
    rw [h1]
    simp only
    rw [H.clk hs]
    split at h
    · rename_i hk
      rw [if_pos hk]
      cases h
      exact ⟨_, rfl, H.setclk 0 hs⟩
    · rename_i hk
      rw [if_neg hk]
      refine h2 (bviSem.dec_clock (k+1) s) _ r t ?_ (sim_dec H _ hs) rfl rfl h hr
      simp only [bviSem.dec_clock]; omega

/-! the plain simulation -/

theorem ne_TE_noRet {q : bviSem.bvi_result × bviSem.state κ φ} {r t} (h : noRet q = (r,t)) (hr : r ≠ TE) :
    q = (r,t) := by
  rcases q with ⟨_|⟨⟨_|_⟩|_⟩,_⟩ <;> simp only [noRet] at h <;> cases h <;> first | rfl | exact absurd rfl hr

theorem step1 (H : Sim SR) (c : Nat) (IH : ∀ s, s.clock < c → ∀ x, R1 SR [x] s ∧ R2 SR x s) :
    (∀ x, ∀ s, s.clock ≤ c → R1 SR [x] s) ∧ (∀ xs, ∀ s, s.clock ≤ c → R1 SR xs s) := by
  apply bvi_ind _ _ (fun o => ∀ x, o = some x → ∀ s, s.clock ≤ c → R1 SR [x] s)
  case hvar =>
    intro n s hc env1 env2 s' r t hs hp he hr
    rw [ev_Var] at he ⊢
    split at he
    · rename_i v hv
      cases he
      obtain ⟨ex, rfl⟩ := hp
      obtain ⟨hn, _⟩ := List.getElem?_eq_some_iff.1 hv
      rw [List.getElem?_append_left hn, hv]
      exact ⟨s', rfl, hs⟩
    · cases he; exact absurd rfl hr
  case hif =>
    intro x1 x2 x3 h1 h2 h3 s hc env1 env2 s' r t hs hp he hr
    rw [ev_If] at he ⊢
    rcases ha : evaluate ([x1],env1,s) with ⟨vs|e,s1⟩ <;> rw [ha] at he <;> simp only at he
    · obtain ⟨s1', h4, h5⟩ := h1 s hc env1 env2 s' _ _ hs hp ha (by simp)
      rw [h4]; simp only
      have hc1 : s1.clock ≤ c := by have := bvi_clock [x1] env1 s; rw [ha] at this; exact Nat.le_trans this hc
      split at he
      · rename_i hb; rw [if_pos hb]; exact h2 s1 hc1 env1 env2 s1' r t h5 hp he hr
      · rename_i hb; rw [if_neg hb]
        split at he
        · rename_i hb; rw [if_pos hb]; exact h3 s1 hc1 env1 env2 s1' r t h5 hp he hr
        · cases he; exact absurd rfl hr
    · cases he
      obtain ⟨s1', h4, h5⟩ := h1 s hc env1 env2 s' _ _ hs hp ha hr
      rw [h4]; exact ⟨s1', rfl, h5⟩
  case hlet =>
    intro xs x h1 h2 s hc env1 env2 s' r t hs hp he hr
    rw [ev_Let] at he ⊢
    rcases ha : evaluate (xs,env1,s) with ⟨vs|e,s1⟩ <;> rw [ha] at he <;> simp only at he
    · obtain ⟨s1', h4, h5⟩ := h1 s hc env1 env2 s' _ _ hs hp ha (by simp)
      rw [h4]; simp only
      have hc1 : s1.clock ≤ c := by have := bvi_clock xs env1 s; rw [ha] at this; exact Nat.le_trans this hc
      exact h2 s1 hc1 _ _ s1' r t h5 ((List.prefix_append_right_inj vs).2 hp) he hr
    · cases he
      obtain ⟨s1', h4, h5⟩ := h1 s hc env1 env2 s' _ _ hs hp ha hr
      rw [h4]; exact ⟨s1', rfl, h5⟩
  case hraise =>
    intro x h1 s hc env1 env2 s' r t hs hp he hr
    rw [ev_Raise] at he ⊢
    rcases ha : evaluate ([x],env1,s) with ⟨vs|e,s1⟩ <;> rw [ha] at he <;> simp only at he
    · cases he
      obtain ⟨s1', h4, h5⟩ := h1 s hc env1 env2 s' _ _ hs hp ha (by simp)
      rw [h4]; exact ⟨s1', rfl, h5⟩
    · cases he
      obtain ⟨s1', h4, h5⟩ := h1 s hc env1 env2 s' _ _ hs hp ha hr
      rw [h4]; exact ⟨s1', rfl, h5⟩
  case htick =>
    intro x h1 s hc env1 env2 s' r t hs hp he hr
    rw [ev_Tick] at he ⊢
    rw [H.clk hs]
    split at he
    · rename_i h0; cases he; rw [if_pos h0]; exact ⟨s', rfl, hs⟩
    · rename_i h0; rw [if_neg h0]
      refine h1 _ ?_ env1 env2 _ r t ?_ hp he hr
      · simp only [bviSem.dec_clock]; omega
      · simp only [bviSem.dec_clock]; rw [H.clk hs]; exact H.setclk _ hs
  case hcall =>
    intro k d xs hd h1 h2 s hc env1 env2 s' r t hs hp he hr
    rw [ev_Call] at he ⊢
    split at he
    · cases he; exact absurd rfl hr
    · rename_i hb; rw [if_neg hb]
      rcases ha : evaluate (xs,env1,s) with ⟨vs|e,s1⟩ <;> rw [ha] at he <;> simp only at he
      · obtain ⟨s1', h4, h5⟩ := h1 s hc env1 env2 s' _ _ hs hp ha (by simp)
        rw [h4]; simp only
        have hc1 : s1.clock ≤ c := by have := bvi_clock xs env1 s; rw [ha] at this; exact Nat.le_trans this hc
        rcases hq : bodyRes k d vs s1 with ⟨r2,s2⟩
        have hr2 : r2 ≠ TE := by
          rintro rfl; rw [hq] at he; simp only [callRes] at he; cases he; exact hr rfl
        obtain ⟨s2', h6, h7⟩ := body_sim H c IH s1 s1' hc1 h5 k d vs r2 s2 hq hr2
        rw [h6]
        rw [hq] at he
        have hc2 : s2.clock ≤ c := by
          have : s2.clock ≤ s1.clock := by
            unfold bodyRes at hq
            split at hq
            · cases hq; exact Nat.le_refl _
            · split at hq
              · cases hq; exact Nat.zero_le _
              · have h9 := congrArg (fun q => q.2.clock) hq
                simp only at h9
                rename_i args x _ _
                have h8 := bvi_clock [x] args (bviSem.dec_clock (k+1) s1)
                simp only [bviSem.dec_clock] at h8 h9
                omega
          omega
        rcases r2 with v|(v|v)|v <;> simp only [callRes] at he ⊢
        · cases he; exact ⟨s2', rfl, h7⟩
        · cases hd with
          | none => simp only [handRes] at he ⊢; cases he; exact ⟨s2', rfl, h7⟩
          | some y =>
            simp only [handRes] at he ⊢
            have he := ne_TE_noRet he hr
            obtain ⟨t', h8, h9⟩ := h2 y rfl s2 hc2 (v::env1) (v::env2) s2' r t h7 (List.cons_prefix_cons.2 ⟨rfl, hp⟩) he hr
            rw [h8]
            refine ⟨t', ?_, h9⟩
            have hz := he
            rcases r with w|(w|w)|w <;> simp only [noRet]
            -- a `Ret` result of the handler would be a type error
            rename_i hq2
            rw [he] at hq2
            simp only [noRet] at hq2
            cases hq2
        · cases he; exact absurd rfl hr
        · cases he; exact ⟨s2', rfl, h7⟩
      · cases he
        obtain ⟨s1', h4, h5⟩ := h1 s hc env1 env2 s' _ _ hs hp ha hr
        rw [h4]; exact ⟨s1', rfl, h5⟩
  case hforce =>
    intro l n s hc env1 env2 s' r t hs hp he hr
    rw [ev_Force] at he ⊢
    split at he
    · rename_i w hv
      obtain ⟨ex, rfl⟩ := hp
      obtain ⟨hn, _⟩ := List.getElem?_eq_some_iff.1 hv
      rw [List.getElem?_append_left hn, hv]
      simp only [forceResI] at he ⊢
      rw [H.refs hs]
      split at he
      · cases he; exact ⟨s', rfl, hs⟩
      · have h1 := ne_TE_noRet he hr
        obtain ⟨t', h2, h3⟩ := body_sim H c IH s s' hc hs 0 _ _ r t h1 hr
        rw [h1] at he
        refine ⟨t', ?_, h3⟩
        rw [h2]
        rcases r with v|(v|v)|v <;> simp only [noRet] at he ⊢
        cases he
      · cases he; exact absurd rfl hr
    · cases he; exact absurd rfl hr
  case hop =>
    intro op xs h1 s hc env1 env2 s' r t hs hp he hr
    rw [ev_Op] at he ⊢
    rcases ha : evaluate (xs,env1,s) with ⟨vs|e,s1⟩ <;> rw [ha] at he <;> simp only at he
    · obtain ⟨s1', h4, h5⟩ := h1 s hc env1 env2 s' _ _ hs hp ha (by simp)
      rw [h4]; simp only
      rcases hq : bviSem.do_app op vs.reverse s1 with ⟨v,s2⟩|e <;> rw [hq] at he <;> simp only at he
      · cases he
        obtain ⟨s2', h6, h7⟩ := H.app h5 hq
        rw [h6]; exact ⟨s2', rfl, h7⟩
      · cases he
        rw [H.err h5 hq (by rintro rfl; exact hr rfl)]
        exact ⟨s1', rfl, h5⟩
    · cases he
      obtain ⟨s1', h4, h5⟩ := h1 s hc env1 env2 s' _ _ hs hp ha hr
      rw [h4]; exact ⟨s1', rfl, h5⟩
  case hletcall =>
    intro rets k d xs y h1 h2 s hc env1 env2 s' r t hs hp he hr
    rw [ev_LetCall] at he ⊢
    rcases ha : evaluate (xs,env1,s) with ⟨vs|e,s1⟩ <;> rw [ha] at he <;> simp only at he
    · obtain ⟨s1', h4, h5⟩ := h1 s hc env1 env2 s' _ _ hs hp ha (by simp)
      rw [h4]; simp only
      have hc1 : s1.clock ≤ c := by have := bvi_clock xs env1 s; rw [ha] at this; exact Nat.le_trans this hc
      rcases hq : bodyRes k (some d) vs s1 with ⟨r2,s2⟩
      have hr2 : r2 ≠ TE := by
        rintro rfl; rw [hq] at he; simp only [letRes] at he; cases he; exact hr rfl
      obtain ⟨s2', h6, h7⟩ := body_sim H c IH s1 s1' hc1 h5 k _ vs r2 s2 hq hr2
      rw [h6]
      rw [hq] at he
      have hc2 : s2.clock ≤ c := by
        have : s2.clock ≤ s1.clock := by
          unfold bodyRes at hq
          split at hq
          · cases hq; exact Nat.le_refl _
          · split at hq
            · cases hq; exact Nat.zero_le _
            · have h9 := congrArg (fun q => q.2.clock) hq
              simp only at h9
              rename_i args x _ _
              have h8 := bvi_clock [x] args (bviSem.dec_clock (k+1) s1)
              simp only [bviSem.dec_clock] at h8 h9
              omega
        omega
      rcases r2 with v|(v|v)|v <;> simp only [letRes] at he ⊢
      · cases he; exact absurd rfl hr
      · cases he; exact ⟨s2', rfl, h7⟩
      · split at he
        · rename_i hl; rw [if_pos hl]
          exact h2 s2 hc2 _ _ s2' r t h7 ((List.prefix_append_right_inj v).2 hp) he hr
        · cases he; exact absurd rfl hr
      · cases he; exact ⟨s2', rfl, h7⟩
    · cases he
      obtain ⟨s1', h4, h5⟩ := h1 s hc env1 env2 s' _ _ hs hp ha hr
      rw [h4]; exact ⟨s1', rfl, h5⟩
  case hret =>
    intro xs h1 s hc env1 env2 s' r t hs hp he hr
    rw [ev_Return] at he ⊢
    rcases ha : evaluate (xs,env1,s) with ⟨vs|e,s1⟩ <;> rw [ha] at he <;> simp only at he
    · cases he
      obtain ⟨s1', h4, h5⟩ := h1 s hc env1 env2 s' _ _ hs hp ha (by simp)
      rw [h4]; exact ⟨s1', rfl, h5⟩
    · cases he
      obtain ⟨s1', h4, h5⟩ := h1 s hc env1 env2 s' _ _ hs hp ha hr
      rw [h4]; exact ⟨s1', rfl, h5⟩
  case hnil =>
    intro s hc env1 env2 s' r t hs hp he hr
    rw [ev_nil] at he ⊢
    cases he; exact ⟨s', rfl, hs⟩
  case hcons =>
    intro x xs h1 h2 s hc env1 env2 s' r t hs hp he hr
    rw [ev_cons] at he ⊢
    rcases ha : evaluate ([x],env1,s) with ⟨vs|e,s1⟩ <;> rw [ha] at he <;> simp only at he
    · obtain ⟨s1', h4, h5⟩ := h1 s hc env1 env2 s' _ _ hs hp ha (by simp)
      rw [h4]; simp only
      have hc1 : s1.clock ≤ c := by have := bvi_clock [x] env1 s; rw [ha] at this; exact Nat.le_trans this hc
      rcases hb : evaluate (xs,env1,s1) with ⟨ws|e,s2⟩ <;> rw [hb] at he <;> simp only at he
      · cases he
        obtain ⟨s2', h6, h7⟩ := h2 s1 hc1 env1 env2 s1' _ _ h5 hp hb (by simp)
        rw [h6]; exact ⟨s2', rfl, h7⟩
      · cases he
        obtain ⟨s2', h6, h7⟩ := h2 s1 hc1 env1 env2 s1' _ _ h5 hp hb hr
        rw [h6]; exact ⟨s2', rfl, h7⟩
    · cases he
      obtain ⟨s1', h4, h5⟩ := h1 s hc env1 env2 s' _ _ hs hp ha hr
      rw [h4]; exact ⟨s1', rfl, h5⟩
  case hnone => intro x h; cases h
  case hsome => intro x h y hy; cases hy; exact h

/-! the rewritten expressions -/

/-- the operation applied to the accumulator and an expression -/
theorem apply_sim {x : bvi.exp} {s : bviSem.state κ φ} (h1 : R1 SR [x] s)
    {env1 env2 : List bvlSem.v} {s' : bviSem.state κ' φ} {r t} {op : assoc_op} {a : bvlSem.v} (hs : SR s s')
    (hp : env1 <+: env2) (ha : env2[env1.length]? = some a) (hop : op ≠ .Noop) (hta : tyOk (op_type op) a)
    (he : evaluate ([x],env1,s) = (r,t)) (hr : r ≠ TE) (hty : ∀ v, r = Rval [v] → tyOk (op_type op) v) :
    ∃ t', evaluate ([apply_op op (.Var env1.length) x],env2,s') = (appR op a r,t') ∧ SR t t' := by
  obtain ⟨t', h2, h3⟩ := h1 env1 env2 s' r t hs hp he hr
  refine ⟨t', ?_, h3⟩
  rw [apply_op, ev_bin, ev_Var, ha]
  simp only
  rw [h2]
  cases r with
  | Rerr e => rfl
  | Rval vs =>
    obtain ⟨v, rfl⟩ := ev_one he
    simp only [HD]
    rw [opv_app op hop a v hta (hty v rfl)]; rfl

theorem dec_split {t1 t2 t : v_ty} (h : decide_ty t1 t2 = t) (ht : t ≠ .Any) : t1 = t ∧ t2 = t := by
  cases t1 <;> cases t2 <;> simp [decide_ty] at h <;> subst h <;> first | exact ⟨rfl, rfl⟩ | exact absurd rfl ht

theorem step2 (H : Sim SR) (c : Nat) (IH : ∀ s, s.clock < c → ∀ x, R1 SR [x] s ∧ R2 SR x s)
    (S1 : (∀ x, ∀ s, s.clock ≤ c → R1 SR [x] s) ∧ (∀ xs, ∀ s, s.clock ≤ c → R1 SR xs s)) :
    ∀ x, ∀ s, s.clock ≤ c → R2 SR x s := by
  refine (bvi_ind (fun x => ∀ s, s.clock ≤ c → R2 SR x s) (fun _ => True) (fun _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).1
  · intro k s hc env1 env2 s' r t loc n op arity e md ts a op1 hs hp ha hop hta hts hl ho hsc
    rw [scan_Var] at hsc; cases hsc
  · intro x1 x2 x3 _ h2 h3 s hc env1 env2 s' r t loc n op arity e md ts a op1 hs hp ha hop hta hts hl ho hsc hsty he hr
    have hAny : op_type op ≠ .Any := by cases op <;> simp [op_type] at hop ⊢
    rw [scan_If] at hsc hsty
    simp only at hsc hsty
    rw [hsc] at hsty
    simp only [ifTy] at hsty
    obtain ⟨hty2, hty3⟩ := dec_split hsty hAny
    obtain ⟨hty3, _⟩ := dec_split hty3 hAny
    rw [ev_If] at he
    rw [rw_If]
    simp only
    rw [ev_If]
    rcases hx1 : evaluate ([x1],env1,s) with ⟨vs|e1,s1⟩ <;> rw [hx1] at he <;> simp only at he
    rotate_left
    · cases he
      obtain ⟨s1', h4, h5⟩ := S1.1 x1 s hc env1 env2 s' _ _ hs hp hx1 hr
      rw [h4]; exact ⟨s1', rfl, h5⟩
    obtain ⟨w, rfl⟩ := ev_one hx1
    obtain ⟨s1', h4, h5⟩ := S1.1 x1 s hc env1 env2 s' _ _ hs hp hx1 (by simp)
    rw [h4]; simp only
    have hc1 : s1.clock ≤ c := by have := bvi_clock [x1] env1 s; rw [hx1] at this; exact Nat.le_trans this hc
    have hts1 := ((scan_ty loc).1 x1 ts env1 s s1 w hts hx1).1
    have hl1 := BviTr.ev_code loc _ _ _ _ _ _ hx1 hl
    have ho1 := opt_mono ho h4
    -- one branch
    have branch : ∀ x, (∀ s, s.clock ≤ c → R2 SR x s) →
        (scan_expr_sing (scan_expr_sing ts loc x1).1 loc x).2.1 = op_type op →
        evaluate ([x],env1,s1) = (r,t) → ∃ t', evaluate ([if (rewrite loc n op env1.length (scan_expr_sing ts loc x1).1 x).1
          then (rewrite loc n op env1.length (scan_expr_sing ts loc x1).1 x).2
          else apply_op op (.Var env1.length) x],env2,s1') = (appR op a r,t') ∧ SR t t' := by
      intro x hx hty hev
      split
      · rename_i hrw
        cases hsx : (scan_expr_sing (scan_expr_sing ts loc x1).1 loc x).2.2.2 with
        | none => exact absurd hrw ((rewrite_scan loc n op x _ _).1 hsx)
        | some op2 =>
          exact hx s1 hc1 env1 env2 s1' r t loc n op arity e md _ a op2 h5 hp ha hop hta hts1 hl1 ho1 hsx hty hev hr
      · refine apply_sim (S1.1 x s1 hc1) h5 hp ha hop hta hev hr ?_
        rintro v rfl
        have := ((scan_ty loc).1 x _ env1 s1 t v hts1 hev).2
        rwa [hty] at this
    split at he
    · rename_i hb; rw [if_pos hb]; exact branch x2 h2 hty2 he
    · rename_i hb; rw [if_neg hb]
      split at he
      · rename_i hb; rw [if_pos hb]; exact branch x3 h3 hty3 he
      · cases he; exact absurd rfl hr
  · intro xs x _ hx s hc env1 env2 s' r t loc n op arity e md ts a op1 hs hp ha hop hta hts hl ho hsc hsty he hr
    rw [scan_Let] at hsc hsty
    simp only at hsc hsty
    rw [ev_Let] at he
    rw [rw_Let]
    simp only
    rw [ev_Let]
    rcases hx1 : evaluate (xs,env1,s) with ⟨vs|e1,s1⟩ <;> rw [hx1] at he <;> simp only at he
    rotate_left
    · cases he
      obtain ⟨s1', h4, h5⟩ := S1.2 xs s hc env1 env2 s' _ _ hs hp hx1 hr
      rw [h4]; exact ⟨s1', rfl, h5⟩
    obtain ⟨s1', h4, h5⟩ := S1.2 xs s hc env1 env2 s' _ _ hs hp hx1 (by simp)
    rw [h4]; simp only
    have hc1 : s1.clock ≤ c := by have := bvi_clock xs env1 s; rw [hx1] at this; exact Nat.le_trans this hc
    obtain ⟨ht1, ht2, _⟩ := (scan_ty loc).2 xs ts env1 s s1 vs hts hx1
    have hl1 := BviTr.ev_code loc _ _ _ _ _ _ hx1 hl
    have ho1 := opt_mono ho h4
    have hlen : env1.length + xs.length = (vs ++ env1).length := by
      rw [List.length_append, ev_len hx1]; omega
    rw [hlen]
    refine hx s1 hc1 (vs ++ env1) (vs ++ env2) s1' r t loc n op arity e md _ a op1 h5
      ((List.prefix_append_right_inj vs).2 hp) ?_ hop hta (app_tyR _ _ _ _ ht2 ht1) hl1 ho1 hsc hsty he hr
    rw [List.length_append, List.getElem?_append_right (by omega), ← ha]
    congr 1; omega
  · intro x _ s hc env1 env2 s' r t loc n op arity e md ts a op1 hs hp ha hop hta hts hl ho hsc
    rw [scan_Raise] at hsc; cases hsc
  · intro x hx s hc env1 env2 s' r t loc n op arity e md ts a op1 hs hp ha hop hta hts hl ho hsc hsty he hr
    rw [scan_Tick] at hsc hsty
    rw [rw_Tick]
    rw [ev_Tick] at he ⊢
    rw [H.clk hs]
    split at he
    · rename_i h0; cases he; rw [if_pos h0]; exact ⟨s', rfl, hs⟩
    · rename_i h0; rw [if_neg h0]
      refine hx (bviSem.dec_clock 1 s) ?_ env1 env2 _ r t loc n op arity e md ts a op1 (sim_dec H 1 hs)
        hp ha hop hta hts hl ho hsc hsty he hr
      simp only [bviSem.dec_clock]; omega
  · intro k d xs h _ _ s hc env1 env2 s' r t loc n op arity e md ts a op1 hs hp ha hop hta hts hl ho hsc
    rw [scan_Call] at hsc; cases hsc
  · intro l k s hc env1 env2 s' r t loc n op arity e md ts a op1 hs hp ha hop hta hts hl ho hsc
    rw [scan_Force] at hsc; cases hsc
  · intro o xs _ s hc env1 env2 s' r t loc n op arity e md ts a op1 hs hp ha hop hta hts hl ho hsc hsty he hr
    by_cases hck : (check_op ts op loc (.Op o xs)).isSome
    rotate_left
    · rw [rw_Op_none _ _ _ _ _ _ _ hck]
      refine apply_sim (S1.1 _ s hc) hs hp ha hop hta he hr ?_
      rintro v rfl
      have := ((scan_ty loc).1 _ _ env1 s t v hts he).2
      rwa [hsty] at this
    obtain ⟨_, rfl, k, args, y, hy, hxs, hrw⟩ := rw_Op_some loc n op env1.length ts o xs hck
    rw [hrw]
    -- the pure argument
    obtain ⟨b, hb1, hbt⟩ := ok_val (κ := κ) (φ := φ) y ts env1 _ hy hts
    have hyR : ∀ u' : bviSem.state κ' φ, evaluate ([y],env2,u') = (Rval [b],u') := by
      obtain ⟨ex, rfl⟩ := hp
      obtain ⟨b2, hb2, _⟩ := ok_val (κ := κ') (φ := φ) y (ts ++ List.replicate ex.length .Any) (env1 ++ ex) _
        (ok_ext _ _ _ _ hy) (app_tyR _ _ _ _ hts (rep_tyR ex))
      obtain ⟨u2, h4, _⟩ := S1.1 y s hc env1 (env1 ++ ex) s' _ _ hs (List.prefix_append _ _) (hb1 s) (by simp)
      rw [hb2] at h4
      cases h4
      exact hb2
    -- the source evaluates the call and applies the operation to `b`
    have hsrc : ∃ rc tc, evaluate ([.Call k (some loc) args none],env1,s) = (rc,tc) ∧ rc ≠ TE ∧ t = tc ∧
        appR op b rc = r := by
      rcases hcl : evaluate ([.Call k (some loc) args none],env1,s) with ⟨rc,tc⟩
      have hord : (match rc with
          | .Rval vs => (∃ v, vs = [v] ∧ (op ≠ .Append ∧ (match bviSem.do_app (to_op op) [b,v] tc with
                | .Rerr err => (Rerr err,tc) | .Rval (x,s) => (Rval [x],s)) = (r,t) ∨
              (match bviSem.do_app (to_op op) [v,b] tc with
                | .Rerr err => (Rerr err,tc) | .Rval (x,s) => (Rval [x],s)) = (r,t)))
          | .Rerr e => (Rerr e,tc) = (r,t)) := by
        rcases hxs with ⟨rfl, hap⟩ | rfl
        · rw [ev_bin, hcl] at he
          cases rc with
          | Rerr e => exact he
          | Rval vs =>
            obtain ⟨v, rfl⟩ := ev_one hcl
            simp only at he
            rw [hb1 tc] at he
            exact ⟨v, rfl, Or.inl ⟨hap, he⟩⟩
        · rw [ev_bin, hb1 s] at he
          simp only at he
          rw [hcl] at he
          cases rc with
          | Rerr e => exact he
          | Rval vs =>
            obtain ⟨v, rfl⟩ := ev_one hcl
            exact ⟨v, rfl, Or.inr he⟩
      refine ⟨rc, tc, rfl, ?_⟩
      cases rc with
      | Rerr e => cases hord; exact ⟨hr, rfl, rfl⟩
      | Rval vs =>
        obtain ⟨v, rfl, h1⟩ := hord
        refine ⟨by simp, ?_⟩
        rcases h1 with ⟨hap, h1⟩ | h1
        · rcases hd : bviSem.do_app (to_op op) [b,v] tc with ⟨w,s2⟩|err <;> rw [hd] at h1 <;> simp only at h1
          · have h2 := (op_inv _ _ _ _ _ hd).2.2
            rw [opv_app op hop v b (h2 v (by simp)) (h2 b (by simp))] at hd
            cases hd; cases h1
            exact ⟨rfl, by simp only [appR, HD]; rw [opv_comm op hap hop]⟩
          · rw [op_err _ _ _ _ hd] at h1; cases h1; exact absurd rfl hr
        · rcases hd : bviSem.do_app (to_op op) [v,b] tc with ⟨w,s2⟩|err <;> rw [hd] at h1 <;> simp only at h1
          · have h2 := (op_inv _ _ _ _ _ hd).2.2
            rw [opv_app op hop b v (h2 b (by simp)) (h2 v (by simp))] at hd
            cases hd; cases h1
            exact ⟨rfl, rfl⟩
          · rw [op_err _ _ _ _ hd] at h1; cases h1; exact absurd rfl hr
    obtain ⟨rc, tc, hcl, hrc, rfl, hreq⟩ := hsrc
    have happ : appR op a r = appR op (opv op a b) rc := by
      rw [← hreq]
      cases rc with
      | Rerr e => rfl
      | Rval vs => simp only [appR, HD]; rw [opv_assoc]
    rw [happ]
    -- the call
    rw [ev_Call, if_neg (by simp)] at hcl
    rw [ev_Call, if_neg (by simp), ev_append]
    rcases hx1 : evaluate (args,env1,s) with ⟨vs|e1,s1⟩ <;> rw [hx1] at hcl <;> simp only at hcl
    rotate_left
    · cases hcl
      obtain ⟨s1', h4, h5⟩ := S1.2 args s hc env1 env2 s' _ _ hs hp hx1 hrc
      rw [h4]; exact ⟨s1', rfl, h5⟩
    obtain ⟨s1', h4, h5⟩ := S1.2 args s hc env1 env2 s' _ _ hs hp hx1 (by simp)
    rw [h4]; simp only
    have hacc : evaluate ([apply_op op (.Var env1.length) y],env2,s1') = (Rval [opv op a b],s1') := by
      rw [apply_op, ev_bin, ev_Var, ha]
      simp only
      rw [hyR]
      simp only [HD]
      rw [opv_app op hop a b hta hbt]
    rw [hacc]; simp only
    have hc1 : s1.clock ≤ c := by have := bvi_clock args env1 s; rw [hx1] at this; exact Nat.le_trans this hc
    have hl1 := BviTr.ev_code loc _ _ _ _ _ _ hx1 hl
    have ho1 := opt_mono ho h4
    obtain ⟨_, ho2, ho3, md2, ho4⟩ := id ho1
    rcases hq : bodyRes k (some loc) vs s1 with ⟨r2,s2⟩
    have hr2 : r2 ≠ TE := by
      rintro rfl; rw [hq] at hcl; simp only [callRes] at hcl; cases hcl; exact hrc rfl
    have hbody : ∃ s2', bodyRes k (some n) (vs ++ [opv op a b]) s1' = (appR op (opv op a b) r2,s2') ∧ SR s2 s2' := by
      unfold bodyRes at hq ⊢
      simp only [bvlSem.find_code] at hq ⊢
      rw [hl1] at hq
      rw [ho4]
      simp only at hq ⊢
      by_cases hlen : vs.length = arity
      · rw [if_pos hlen] at hq
        rw [if_pos (by simp [hlen])]
        simp only at hq ⊢
        rw [H.clk h5]
        split at hq
        · rename_i hk; rw [if_pos hk]; cases hq; exact ⟨_, rfl, H.setclk 0 h5⟩
        · rename_i hk; rw [if_neg hk]
          have hSR : SR (bviSem.dec_clock (k+1) s1) (bviSem.dec_clock (k+1) s1') := by
            simp only [bviSem.dec_clock]; rw [H.clk h5]; exact H.setclk _ h5
          have hlt : (bviSem.dec_clock (k+1) s1).clock < c := by simp only [bviSem.dec_clock]; omega
          subst hlen
          exact (IH _ hlt e).2 vs (vs ++ [opv op a b]) _ r2 s2 loc n op vs.length e md _ (opv op a b) op hSR
            (List.prefix_append _ _) (by simp) hop (opv_ok op hop _ _) (rep_tyR vs) hl1 ho1 ho2 ho3 hq hr2
      · rw [if_neg hlen] at hq; cases hq; exact absurd rfl hr2
    obtain ⟨s2', h6, h7⟩ := hbody
    rw [h6]
    rw [hq] at hcl
    rcases r2 with v|(v|v)|v <;> simp only [callRes, handRes, appR] at hcl ⊢
    · cases hcl; exact ⟨s2', rfl, h7⟩
    · cases hcl; exact ⟨s2', rfl, h7⟩
    · cases hcl; exact absurd rfl hrc
    · cases hcl; exact ⟨s2', rfl, h7⟩
  · intro rets k d xs h _ _ s hc env1 env2 s' r t loc n op arity e md ts a op1 hs hp ha hop hta hts hl ho hsc
    rw [scan_LetCall] at hsc; cases hsc
  · intro xs _ s hc env1 env2 s' r t loc n op arity e md ts a op1 hs hp ha hop hta hts hl ho hsc
    rw [scan_Return] at hsc; cases hsc
  all_goals intros; trivial

theorem sim (H : Sim SR) : ∀ s x, R1 SR [x] s ∧ R2 SR x s := by
  have key : ∀ c s, s.clock = c → ∀ x, R1 SR [x] s ∧ R2 SR x s := by
    intro c
    induction c using Nat.strongRecOn with
    | ind c ih =>
      intro s hs x
      have IH : ∀ s, s.clock < c → ∀ x, R1 SR [x] s ∧ R2 SR x s := fun s hs => ih _ hs s rfl
      have S1 := step1 H c IH
      exact ⟨S1.1 x s (by omega), step2 H c IH S1 x s (by omega)⟩
  exact fun s => key _ s rfl

theorem sim_list (H : Sim SR) (xs : List bvi.exp) (s : bviSem.state κ φ) : R1 SR xs s :=
  (step1 H s.clock (fun s _ => sim H s)).2 xs s (Nat.le_refl _)

end Aux.M11PartC.BviSim
