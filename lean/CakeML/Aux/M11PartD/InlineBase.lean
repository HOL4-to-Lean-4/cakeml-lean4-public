import CakeML.Compiler.Backend.BviInline
import CakeML.Compiler.Backend.Semantics.BviProps
import CakeML.Aux.M4PartA.Limits

open Classical
noncomputable section
namespace Aux.M11PartD
open HOL bviSem bvi_inline
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error Rffi_error)
set_option maxHeartbeats 1000000

theorem mapInsert {α β : Type} (f : α → β) (k : Nat) (a : α) (t : spt α) :
    sptree.map f (sptree.insert k a t) = sptree.insert k (f a) (sptree.map f t) := by
  induction k using Nat.strongRecOn generalizing t with
  | _ k ih =>
    rcases _root_.Aux.key_cases k with rfl | ⟨m,rfl⟩ | ⟨m,rfl⟩
    · cases t <;> simp only [_root_.Aux.insert_zero,sptree.map]
    · have := ih m (by omega)
      cases t <;> simp only [_root_.Aux.insert_odd,sptree.map,this]
    · have := ih m (by omega)
      cases t <;> simp only [_root_.Aux.insert_even,sptree.map,this]

theorem mapUnion {α β : Type} (f : α → β) (a b : spt α) :
    sptree.map f (sptree.union a b) = sptree.union (sptree.map f a) (sptree.map f b) := by
  induction a generalizing b <;> cases b <;> simp only [sptree.union, sptree.map, *]

theorem domainMap {α β : Type} (f : α → β) (a : spt α) :
    sptree.domain (sptree.map f a) = sptree.domain a := by
  funext k
  apply propext
  rw [_root_.Aux.domain_iff,_root_.Aux.domain_iff,_root_.Aux.lookup_map]
  cases sptree.lookup k a <;> simp

theorem mapFromAList {α β : Type} (f : α → β) (l : List (Nat × α)) :
    sptree.map f (sptree.fromAList l) = sptree.fromAList (l.map (fun p => (p.1,f p.2))) := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [sptree.fromAList,List.map_cons,mapInsert,ih]

theorem subsptOf {α : Type} (s t : spt α)
    (h : ∀ k v, sptree.lookup k s = some v → sptree.lookup k t = some v) :
    sptree.subspt s t := by
  induction s generalizing t with
  | LN => simp only [sptree.subspt]
  | LS a =>
    simp only [sptree.subspt]
    rw [← _root_.Aux.lookup_zero_center]
    exact h _ _ (_root_.Aux.lookup_LS_zero a)
  | BN a b iha ihb =>
    simp only [sptree.subspt]
    refine ⟨iha _ (fun j v hj => ?_),ihb _ (fun j v hj => ?_)⟩
    · rw [← _root_.Aux.lookup_even_left]
      exact h _ _ (by rw [_root_.Aux.lookup_BN_even]; exact hj)
    · rw [← _root_.Aux.lookup_odd_right]
      exact h _ _ (by rw [_root_.Aux.lookup_BN_odd]; exact hj)
  | BS a x b iha ihb =>
    simp only [sptree.subspt]
    refine ⟨?_,iha _ (fun j v hj => ?_),ihb _ (fun j v hj => ?_)⟩
    · rw [← _root_.Aux.lookup_zero_center]
      exact h _ _ (_root_.Aux.lookup_BS_zero _ _ _)
    · rw [← _root_.Aux.lookup_even_left]
      exact h _ _ (by rw [_root_.Aux.lookup_BS_even]; exact hj)
    · rw [← _root_.Aux.lookup_odd_right]
      exact h _ _ (by rw [_root_.Aux.lookup_BS_odd]; exact hj)

theorem evalMkTick {κ φ : Type} (e : bvi.exp) (env) (s : state κ φ) (n : Nat) :
    evaluate ([bvi_mk_tick n e],env,s) =
      if s.clock < n then (Rerr (Rabort Rtimeout_error),{s with clock := 0})
      else evaluate ([e],env,dec_clock n s) := by
  have eTick := (evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.2.1
  induction n generalizing s with
  | zero => rw [if_neg (Nat.not_lt_zero _)]; rfl
  | succ n ih =>
    rw [bvi_mk_tick,eTick]
    by_cases h : s.clock = 0
    · rw [if_pos h,if_pos (by omega),← h]
    · rw [if_neg h,ih]
      have hc : (dec_clock 1 s).clock = s.clock - 1 := rfl
      have hd : dec_clock n (dec_clock 1 s) = dec_clock (n+1) s := by
        simp only [dec_clock]
        congr 1
        omega
      by_cases h2 : s.clock < n+1
      · rw [if_pos h2,if_pos (by omega)]; rfl
      · rw [if_neg h2,if_neg (by omega),hd]

theorem evalExpand {κ φ : Type} (xs a) (s : state κ φ) (env)
    (h : (evaluate (xs,a,s)).1 ≠ Rerr (Rabort Rtype_error)) :
    evaluate (xs,a ++ env,s) = evaluate (xs,a,s) := by
  rcases he : evaluate (xs,a,s) with ⟨r,s'⟩
  rw [he] at h
  obtain ⟨t,h1,rfl⟩ := evalSim (α := κ) (β := κ) (φ := φ) False True Eq
    (by rintro s _ rfl; rfl)
    (by rintro s _ rfl; exact ⟨Nat.le_refl _,fun _ => rfl⟩)
    (by rintro s _ rfl d vs; exact ⟨fun _ h => h,fun _ h => h⟩)
    (by rintro s _ n rfl _; rfl)
    (by rintro s _ _ rfl; rfl)
    (by rintro s _ op vs x s' rfl h; exact ⟨_,h,rfl⟩)
    (by rintro s _ op vs e rfl h _; exact h)
    xs a s env False.elim r s' s he rfl ⟨h,fun _ => trivial⟩
  exact h1

/-- A semantics that does not fail has only timeouts and FFI errors. -/
theorem semNotFail {α φ : Type} (io : ffi.ffi_state φ) (c) (co : Nat → α × _) (cc) (pe) (aw) (st : Nat)
    (h : semantics io c co cc pe aw st ≠ ffi.Fail) :
    ¬ ∃ k e, (evaluate ([.Call 0 (some st) [] none],[],initial_state io c co cc pe aw k)).1 = Rerr e ∧
      e ≠ Rabort Rtimeout_error ∧ ∀ f, e ≠ Rabort (Rffi_error f) := by
  intro hx
  apply h
  unfold semantics
  exact if_pos hx

theorem runBump {α φ : Type} (io : ffi.ffi_state φ) (c) (co : Nat → α × _) (cc) (pe) (aw) (xs env)
    (k ck : Nat) (r) (s : state α φ)
    (h : evaluate (xs,env,initial_state io c co cc pe aw k) = (r,s))
    (hr : r ≠ Rerr (Rabort Rtimeout_error)) :
    evaluate (xs,env,initial_state io c co cc pe aw (k+ck)) = (r,bump ck s) :=
  evalBump ck _ _ _ _ _ h hr

/-- Two terminating runs of the same program agree. -/
theorem runUnique {α φ : Type} (io : ffi.ffi_state φ) (c) (co : Nat → α × _) (cc) (pe) (aw) (xs env)
    (k1 k2 : Nat) (r1 r2) (s1 s2 : state α φ)
    (h1 : evaluate (xs,env,initial_state io c co cc pe aw k1) = (r1,s1))
    (h2 : evaluate (xs,env,initial_state io c co cc pe aw k2) = (r2,s2))
    (n1 : r1 ≠ Rerr (Rabort Rtimeout_error)) (n2 : r2 ≠ Rerr (Rabort Rtimeout_error)) :
    r1 = r2 ∧ s1.ffi = s2.ffi := by
  have a1 := runBump io c co cc pe aw xs env k1 k2 r1 s1 h1 n1
  have a2 := runBump io c co cc pe aw xs env k2 k1 r2 s2 h2 n2
  rw [Nat.add_comm k2 k1,a1] at a2
  exact ⟨congrArg Prod.fst a2,congrArg (fun p => p.2.ffi) a2⟩

/-- Equal semantics when every run of the first program is matched by a run with more clock. -/
theorem semRefine {α β φ : Type} (io : ffi.ffi_state φ) (c c') (co : Nat → α × _) (co' : Nat → β × _)
    (cc) (cc') (pe) (aw) (st : Nat)
    (h : ∀ k, ∃ ck,
      (evaluate ([.Call 0 (some st) [] none],[],initial_state io c co cc pe aw k)).1 =
      (evaluate ([.Call 0 (some st) [] none],[],initial_state io c' co' cc' pe aw (k+ck))).1 ∧
      (evaluate ([.Call 0 (some st) [] none],[],initial_state io c co cc pe aw k)).2.ffi =
      (evaluate ([.Call 0 (some st) [] none],[],initial_state io c' co' cc' pe aw (k+ck))).2.ffi) :
    semantics io c co cc pe aw st = semantics io c' co' cc' pe aw st := by
  have back : ∀ k,
      (evaluate ([.Call 0 (some st) [] none],[],initial_state io c' co' cc' pe aw k)).1 ≠
        Rerr (Rabort Rtimeout_error) →
      (evaluate ([.Call 0 (some st) [] none],[],initial_state io c co cc pe aw k)).1 =
      (evaluate ([.Call 0 (some st) [] none],[],initial_state io c' co' cc' pe aw k)).1 ∧
      (evaluate ([.Call 0 (some st) [] none],[],initial_state io c co cc pe aw k)).2.ffi =
      (evaluate ([.Call 0 (some st) [] none],[],initial_state io c' co' cc' pe aw k)).2.ffi := by
    intro k hk
    obtain ⟨ck,h1,h2⟩ := h k
    rw [runBump io c' co' cc' pe aw _ _ k ck _ _ rfl hk] at h1 h2
    exact ⟨h1,h2⟩
  unfold semantics
  dsimp only
  refine ite_congr ?_ (fun _ => rfl) (fun _ => ?_)
  · apply propext
    constructor
    · rintro ⟨k,e,h1,h2⟩
      obtain ⟨ck,h3,_⟩ := h k
      exact ⟨k+ck,e,h3 ▸ h1,h2⟩
    · rintro ⟨k,e,h1,h2⟩
      refine ⟨k,e,?_,h2⟩
      rw [(back k (by rw [h1]; intro hx; cases hx; exact h2.1 rfl)).1]
      exact h1
  congr 1
  · congr 1
    funext res
    apply propext
    constructor
    · rintro ⟨k,s,r,o,h1,h2,h3⟩
      obtain ⟨ck,ha,hb⟩ := h k
      rw [h1] at ha hb
      exact ⟨k+ck,_,r,o,Prod.ext ha.symm rfl,h2,by rw [h3,← hb]⟩
    · rintro ⟨k,s,r,o,h1,h2,h3⟩
      obtain ⟨ha,hb⟩ := back k (by rw [h1]; rintro rfl; exact h2)
      rw [h1] at ha hb
      exact ⟨k,_,r,o,Prod.ext ha rfl,h2,by rw [h3,hb]⟩
  · funext _
    refine congrArg ffi.Diverge (M4PartA.lub_eq _ _ (fun k => ?_) (fun k => ?_))
    · obtain ⟨ck,_,hb⟩ := h k
      exact ⟨k+ck,by rw [hb]; exact prefRefl _⟩
    · obtain ⟨ck,_,hb⟩ := h k
      refine ⟨k,?_⟩
      rw [hb]
      exact evalIOBump ck _ _ _ _ _ rfl

end Aux.M11PartD
