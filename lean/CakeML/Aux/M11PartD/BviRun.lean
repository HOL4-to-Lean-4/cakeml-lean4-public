import CakeML.Aux.M11PartD.BviDoApp
import CakeML.Aux.M11PartD.BviPreserve
import CakeML.Aux.M11PartD.BviSim
import CakeML.Aux.M11PartD.BviIO

open Classical
noncomputable section
namespace Aux.M11PartD
open HOL bviSem
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error Rffi_error)
set_option maxHeartbeats 1000000

theorem appBump {κ φ : Type} (k : Nat) (op : closLang.op) (args : List bvlSem.v) (s : state κ φ) :
    (∀ x s', do_app op args s = Rval (x,s') → do_app op args (bump k s) = Rval (x,bump k s')) ∧
    (∀ e, do_app op args s = Rerr e → do_app op args (bump k s) = Rerr e) := by
  obtain ⟨h1,h2⟩ := appClock op args s (s.clock+k)
  constructor
  · intro x s' h
    have := h1 _ _ h
    rw [← do_app_const h] at this
    unfold bump
    rw [← do_app_const h]
    exact this
  · exact h2

/-- Extra clock is not used by a run that does not time out. -/
theorem evalBump {κ φ : Type} (k : Nat) (xs env) (s : state κ φ) (r s')
    (h : evaluate (xs,env,s) = (r,s')) (hr : r ≠ Rerr (Rabort Rtimeout_error)) :
    evaluate (xs,env,bump k s) = (r,bump k s') := by
  have := evalSim (α := κ) (β := κ) (φ := φ) True False (fun a b => b = bump k a)
    (by rintro s _ rfl; rfl)
    (by rintro s _ rfl; exact ⟨Nat.le_add_right _ _,False.elim⟩)
    (by rintro s _ rfl d vs; exact ⟨fun _ h => h,fun _ h => h⟩)
    (by
      rintro s _ n rfl hn
      simp only [dec_clock,bump]
      congr 1
      omega)
    (fun _ _ h => h.elim)
    (by rintro s _ op vs x s' rfl h; exact ⟨_,(appBump k op vs s).1 _ _ h,rfl⟩)
    (by rintro s _ op vs e rfl h _; exact (appBump k op vs s).2 _ h)
    xs env s [] (fun _ => rfl) r s' _ h rfl ⟨fun _ => trivial,hr⟩
  obtain ⟨t',h1,rfl⟩ := this
  rw [List.append_nil] at h1
  exact h1

theorem prefRefl {α : Type} (l : List α) : isPREFIX l l :=
  (_root_.Aux.PD_isPREFIX_iff _ _).mpr (List.prefix_refl _)
theorem prefTrans {α : Type} (a b c : List α) (h : isPREFIX a b) (k : isPREFIX b c) :
    isPREFIX a c :=
  (_root_.Aux.PD_isPREFIX_iff _ _).mpr
    (((_root_.Aux.PD_isPREFIX_iff _ _).mp h).trans ((_root_.Aux.PD_isPREFIX_iff _ _).mp k))

theorem evalIO {κ φ : Type} (xs env) (s : state κ φ) (r s')
    (h : evaluate (xs,env,s) = (r,s')) : isPREFIX s.ffi.io_events s'.ffi.io_events :=
  evalPreserve (fun a b : state κ φ => isPREFIX a.ffi.io_events b.ffi.io_events)
    (fun _ => prefRefl _) (fun _ _ _ => prefTrans _ _ _) (fun _ _ => prefRefl _)
    (fun _ _ _ _ _ h => appIO _ _ _ _ _ h) xs env s r s' h

theorem evalIOBump {κ φ : Type} (k : Nat) (xs env) (s : state κ φ) (r s')
    (h : evaluate (xs,env,s) = (r,s')) :
    isPREFIX s'.ffi.io_events (evaluate (xs,env,bump k s)).2.ffi.io_events :=
  evalBumpMono k (fun a b : state κ φ => isPREFIX a.ffi.io_events b.ffi.io_events)
    (fun _ => prefRefl _) (fun _ _ _ => prefTrans _ _ _) (fun _ _ => prefRefl _)
    (fun _ _ => prefRefl _)
    (fun _ _ _ _ _ h => appIO _ _ _ _ _ h) (fun xs env s => evalIO xs env s _ _ rfl)
    (evalBump k) xs env s r s' h

theorem evalGlobal {κ φ : Type} (xs env) (s : state κ φ) (r s')
    (h : evaluate (xs,env,s) = (r,s')) : IS_SOME s.global → IS_SOME s'.global :=
  evalPreserve (fun a b : state κ φ => IS_SOME a.global → IS_SOME b.global)
    (fun _ h => h) (fun _ _ _ h k i => k (h i)) (fun _ _ h => h)
    (by
      intro op vs s x t h
      by_cases hI : op = .Install
      · subst hI
        rw [doAppInstall] at h
        rw [installFrame _ _ _ _ h]
        exact fun a => a
      · exact (bviFrame _ _ _ _ _ hI h).2) xs env s r s' h

/-- The code table only grows by what the compile oracle provides. -/
theorem evalCode {κ φ : Type} (xs env) (s : state κ φ) (r s')
    (h : evaluate (xs,env,s) = (r,s')) : ∃ n,
    s'.compile_oracle = misc.shift_seq n s.compile_oracle ∧
    s'.code = ((GENLIST s.compile_oracle n).map (fun q => sptree.fromAList q.2)).foldl
      sptree.union s.code := by
  refine evalPreserve (fun a b : state κ φ => ∃ n,
    b.compile_oracle = misc.shift_seq n a.compile_oracle ∧
    b.code = ((GENLIST a.compile_oracle n).map (fun q => sptree.fromAList q.2)).foldl
      sptree.union a.code) (fun _ => ⟨0,rfl,rfl⟩) ?_ (fun _ _ => ⟨0,rfl,rfl⟩) ?_ xs env s r s' h
  · rintro a b d ⟨m,hm,cm⟩ ⟨n,hn,cn⟩
    have gen : GENLIST a.compile_oracle (m+n) =
        GENLIST a.compile_oracle m ++ GENLIST b.compile_oracle n := by
      have sn {α : Type} (l : List α) (x : α) : SNOC x l = l ++ [x] := by
        induction l <;> simp [SNOC, *]
      clear cn hn
      induction n with
      | zero => simp [GENLIST]
      | succ n ih =>
        rw [Nat.add_succ, GENLIST,ih,GENLIST,sn,sn,List.append_assoc,hm]
        simp [misc.shift_seq,Nat.add_comm]
    refine ⟨m+n,?_,?_⟩
    · rw [hn,hm]; funext i; simp [misc.shift_seq,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    · rw [cn,cm,gen,List.map_append,List.foldl_append]
  · intro op vs s x t h
    by_cases hI : op = .Install
    · subst hI
      rw [doAppInstall] at h
      rw [installFrame _ _ _ _ h]
      exact ⟨1,rfl,rfl⟩
    · rw [(bviFrame _ _ _ _ _ hI h).1]
      exact ⟨0,rfl,rfl⟩

theorem subsptRefl {α : Type} (a : spt α) : sptree.subspt a a := by
  induction a <;> simp [sptree.subspt,sptree.spt_center,sptree.spt_left,sptree.spt_right, *]

theorem subsptUnion {α : Type} (a b d : spt α) (h : sptree.subspt a b) :
    sptree.subspt a (sptree.union b d) := by
  have bot (x y : spt α) : sptree.subspt x .LN → sptree.subspt x y := by
    induction x generalizing y <;>
      simp [sptree.subspt,sptree.spt_center,sptree.spt_left,sptree.spt_right] <;> grind
  induction a generalizing b d <;> cases b <;> cases d <;>
    simp_all [sptree.subspt,sptree.union,sptree.spt_left,sptree.spt_right,sptree.spt_center] <;> grind

theorem evalCodeMono {κ φ : Type} (xs env) (s : state κ φ) (r s')
    (h : evaluate (xs,env,s) = (r,s')) : sptree.subspt s.code s'.code := by
  obtain ⟨n,_,h⟩ := evalCode xs env s r s' h
  rw [h]
  generalize (GENLIST s.compile_oracle n).map (fun q => sptree.fromAList q.2) = ls
  have go : ∀ (b) (_ : sptree.subspt s.code b), sptree.subspt s.code (ls.foldl sptree.union b) := by
    induction ls with
    | nil => exact fun _ h => h
    | cons x xs ih => exact fun b h => ih _ (subsptUnion _ _ x h)
  exact go _ (subsptRefl _)

/-- `semantics` only depends on the results and events of the runs. -/
theorem semEq {α β φ : Type} (io : ffi.ffi_state φ) (c c') (co : Nat → α × _) (co' : Nat → β × _)
    (cc) (cc') (pe pe') (aw aw') (st : Nat)
    (h : ∀ k,
      (evaluate ([.Call 0 (some st) [] none],[],initial_state io c co cc pe aw k)).1 =
      (evaluate ([.Call 0 (some st) [] none],[],initial_state io c' co' cc' pe' aw' k)).1 ∧
      (evaluate ([.Call 0 (some st) [] none],[],initial_state io c co cc pe aw k)).2.ffi.io_events =
      (evaluate ([.Call 0 (some st) [] none],[],initial_state io c' co' cc' pe' aw' k)).2.ffi.io_events) :
    semantics io c co cc pe aw st = semantics io c' co' cc' pe' aw' st := by
  unfold semantics
  dsimp only
  refine ite_congr ?_ (fun _ => rfl) (fun _ => ?_)
  · apply propext
    constructor
    · rintro ⟨k,e,h1,h2⟩
      exact ⟨k,e,(h k).1 ▸ h1,h2⟩
    · rintro ⟨k,e,h1,h2⟩
      exact ⟨k,e,(h k).1.symm ▸ h1,h2⟩
  congr 1
  · congr 1
    funext res
    apply propext
    constructor
    · rintro ⟨k,s,r,o,h1,h2,h3⟩
      obtain ⟨ha,hb⟩ := h k
      rw [h1] at ha hb
      exact ⟨k,_,r,o,Prod.ext ha.symm rfl,h2,by rw [h3,← hb]⟩
    · rintro ⟨k,s,r,o,h1,h2,h3⟩
      obtain ⟨ha,hb⟩ := h k
      rw [h1] at ha hb
      exact ⟨k,_,r,o,Prod.ext ha rfl,h2,by rw [h3,hb]⟩
  · funext _
    congr 3
    funext k
    rw [(h k).2]

end Aux.M11PartD
