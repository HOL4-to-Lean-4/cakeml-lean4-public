import CakeML.Aux.M11PartF.BviEval
import CakeML.Aux.M11PartF.Labels
import CakeML.Aux.PartA.Spt

/-! The start-up stub of BVL-to-BVI, run by the BVI evaluator. -/
open Classical
noncomputable section
namespace Aux.M11PartF
open HOL bvi bviSem backend_common
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error Rffi_error)
set_option maxRecDepth 4096
variable {κ φ : Type}

theorem num_nat (n : Nat) : HOL.Num (n : Int) = n := by
  have h : ∃ m : Nat, (if (0:Int) ≤ (n:Int) then (n:Int) = (m:Int) else (n:Int) = -(m:Int)) :=
    ⟨n, by simp⟩
  have := Classical.epsilon_spec h
  rw [if_pos (Int.natCast_nonneg n)] at this
  exact (Int.ofNat.inj this).symm

theorem ev_const (i : Int) (hi : small_enough_int i) (s : bviSem.state κ φ) (env : List bvlSem.v) :
    bviSem.evaluate ([.Op (.IntOp (.Const i)) []],env,s) = (Rval [.Number i],s) := by
  rw [ev_op,ev_nil]
  simp [bviSem.do_app,bviSem.do_app_aux,hi]

theorem stub_look (start kk : Nat) (code : List (Nat × Nat × bvi.exp × metadata)) :
    sptree.lookup bvl_to_bvi.InitGlobals_location
      (sptree.fromAList (bvl_to_bvi.stubs start kk ++ code)) =
    some ((bvl_to_bvi.InitGlobals_code start kk).1,(bvl_to_bvi.InitGlobals_code start kk).2,
      Metadata (mlstring.mlit "start") [Stub]) := by
  rw [Aux.lookup_fromAList]
  simp only [bvl_to_bvi.stubs,List.cons_append,ALOOKUP]
  rw [if_neg (by decide),if_pos trivial]

theorem small_nat {n : Nat} (h : n ≤ 10000) : small_enough_int (n : Int) := by
  unfold small_enough_int
  constructor <;> omega

theorem fresh_empty : LEAST (fun p => ¬ FDOM (FEMPTY : fmap Nat (bvlSem.ref bvlSem.v)) p) = 0 := by
  apply Aux.LEAST_eq
  exact ⟨by simp [FDOM,FEMPTY],by intro m hm; omega⟩

theorem fupd_same {α β : Type} (f : fmap α β) (k : α) (a b : β) :
    FUPDATE (FUPDATE f (k,a)) (k,b) = FUPDATE f (k,b) := by
  unfold FUPDATE
  congr 1
  funext x
  by_cases h : x = k <;> simp [h]

/-- What a handler that returns the exception value makes of a call result. -/
def caught : bvi_result → bvi_result
  | .Rerr (.Rraise (.Exn v)) => Rval [v]
  | r => r

theorem call_caught (l : Nat) (t : bviSem.state κ φ) (env : List bvlSem.v) :
    bviSem.evaluate ([.Call 0 (some l) [] (some (.Var 0))],env,t) =
      (caught (bviSem.evaluate ([.Call 0 (some l) [] none],[],t)).1,
       (bviSem.evaluate ([.Call 0 (some l) [] none],[],t)).2) ∧
    ∀ e, caught (bviSem.evaluate ([.Call 0 (some l) [] none],[],t)).1 ≠ Rerr (Rraise e) := by
  rw [ev_call,ev_call,ev_nil,ev_nil]
  simp only [reduceCtorEq,false_and,if_false,if_true]
  cases bvlSem.find_code (some l) ([] : List bvlSem.v) t.code with
  | none => exact ⟨rfl,by intro e h; simp [caught] at h⟩
  | some p =>
    obtain ⟨args,x⟩ := p
    dsimp only
    by_cases hc : t.clock < 0+1
    · simp only [if_pos hc]
      exact ⟨rfl,by intro e h; simp [caught] at h⟩
    · simp only [if_neg hc]
      rcases bviSem.evaluate ([x],args,bviSem.dec_clock (0+1) t) with ⟨r,s⟩
      rcases r with v | (⟨v | v⟩ | a)
      · exact ⟨rfl,by intro e h; simp [caught] at h⟩
      · constructor
        · dsimp only
          rw [show HOL.THE (some (bvi.exp.Var 0)) = .Var 0 from rfl,ev_var,if_pos (by simp)]
          rfl
        · intro e h; simp [caught] at h
      · exact ⟨rfl,by intro e h; simp [caught] at h⟩
      · exact ⟨rfl,by intro e h; simp [caught] at h⟩

theorem stubs_run
    (cc : κ → List (Nat × Nat × bvi.exp × metadata) → Option (mlstring.mlstring × List HOL.word64 × κ))
    (co : Nat → κ × List (Nat × Nat × bvi.exp × metadata)) (aw : asm.arch_width)
    (kk start : Nat) (ffi0 : ffi.ffi_state φ) (code : List (Nat × Nat × bvi.exp × metadata)) (k : Nat)
    (pe : Nat → Nat → Prop) (t0 : bviSem.state κ φ)
    (ht : t0 =
      { global := some 0, ffi := ffi0, clock := k, compile := cc, compile_oracle := co, arch_width := aw,
        code := sptree.fromAList (bvl_to_bvi.stubs start kk ++ code), ptr_eq_oracle := pe,
        refs := HOL.FUPDATE HOL.FEMPTY (0,.ValueArray ([.Number 1] ++
          List.replicate (min (max kk 1) bvl_to_bvi.InitGlobals_max - 1) (.Number 0))) }) :
    bviSem.evaluate ([.Call 0 (some bvl_to_bvi.InitGlobals_location) [] none],[],
      bviSem.initial_state ffi0 (sptree.fromAList (bvl_to_bvi.stubs start kk ++ code)) co cc pe aw (k+1)) =
    (caught (bviSem.evaluate ([.Call 0 (some start) [] none],[],t0)).1,
      (bviSem.evaluate ([.Call 0 (some start) [] none],[],t0)).2) := by
  have hcode : (bvl_to_bvi.InitGlobals_code start kk).2 =
      .Let [.Op (.MemOp .RefArray) [.Op (.IntOp (.Const 0)) [],
          .Op (.IntOp (.Const ((min (max kk 1) bvl_to_bvi.InitGlobals_max : Nat) : Int))) []]]
        (.Let [.Op (.MemOp .Update) [.Op (.IntOp (.Const 1)) [],.Op (.IntOp (.Const 0)) [],.Var 0]]
          (.Let [.Op (.GlobOp .SetGlobalsPtr) [.Var 1]] (.Call 0 (some start) [] (some (.Var 0))))) := rfl
  generalize hm : min (max kk 1) bvl_to_bvi.InitGlobals_max = m at ht hcode
  have hm1 : m ≤ 10000 := by rw [← hm]; exact Nat.min_le_right _ _
  have hm2 : 1 ≤ m := by rw [← hm]; exact Nat.le_min.2 ⟨by omega,by decide⟩
  let s0 : bviSem.state κ φ :=
    bviSem.initial_state ffi0 (sptree.fromAList (bvl_to_bvi.stubs start kk ++ code)) co cc pe aw k
  let s1 : bviSem.state κ φ :=
    {s0 with refs := FUPDATE FEMPTY (0,.ValueArray (List.replicate m (.Number 0)))}
  let s2 : bviSem.state κ φ :=
    {s0 with refs := FUPDATE FEMPTY (0,.ValueArray ([.Number 1] ++ List.replicate (m-1) (.Number 0)))}
  have c0 : small_enough_int 0 := small_nat (n := 0) (by omega)
  have c1 : small_enough_int 1 := small_nat (n := 1) (by omega)
  -- the array is allocated at address 0
  have e1 : bviSem.evaluate ([.Op (.MemOp .RefArray) [.Op (.IntOp (.Const 0)) [],
      .Op (.IntOp (.Const (m : Int))) []]],[],s0) = (Rval [.RefPtr True 0],s1) := by
    rw [ev_op,ev_cons,ev_const _ c0]
    dsimp only
    rw [ev_const _ (small_nat hm1)]
    simp only [HD,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
    simp only [bviSem.do_app,bviSem.do_app_aux,bvlSem.do_app,reduceCtorEq,if_false]
    rw [if_pos (Int.natCast_nonneg m)]
    simp only [bvi_to_bvl,bvl_to_bvi]
    have hf : LEAST (fun p => ¬ (p ∈ FDOM s0.refs)) = 0 := fresh_empty
    rw [hf,num_nat,Aux.REPLICATE_eq]
    rfl
  -- its first element becomes 1
  have e2 : bviSem.evaluate ([.Op (.MemOp .Update) [.Op (.IntOp (.Const 1)) [],
      .Op (.IntOp (.Const 0)) [],.Var 0]],[.RefPtr True 0],s1) = (Rval [bvlSem.Unit],s2) := by
    rw [ev_op,ev_cons,ev_const _ c1]
    dsimp only
    rw [ev_cons,ev_const _ c0]
    dsimp only
    rw [ev_var,if_pos (by simp)]
    simp only [HD,EL,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
    simp only [bviSem.do_app,bviSem.do_app_aux,bvlSem.do_app,reduceCtorEq,if_false]
    have hl : FLOOKUP (bvi_to_bvl s1).refs 0 = some (.ValueArray (List.replicate m (.Number 0))) := by
      simp [bvi_to_bvl,s1,FLOOKUP,FUPDATE]
    rw [hl]
    dsimp only
    rw [if_pos ⟨Int.le_refl 0,by rw [show LENGTH _ = _ from List.length_replicate]; omega⟩]
    have hn : HOL.Num 0 = 0 := num_nat 0
    rw [hn,Aux.LUPDATE_eq]
    have hs : (List.replicate m (bvlSem.v.Number 0)).set 0 (.Number 1) =
        [.Number 1] ++ List.replicate (m-1) (.Number 0) := by
      obtain ⟨j,rfl⟩ : ∃ j, m = j+1 := ⟨m-1,by omega⟩
      simp [List.replicate_succ]
    rw [hs]
    simp only [bvi_to_bvl,bvl_to_bvi,s1,s2,fupd_same]
  -- the pointer is registered
  have e3 : bviSem.evaluate ([.Op (.GlobOp .SetGlobalsPtr) [.Var 1]],[bvlSem.Unit,.RefPtr True 0],s2) =
      (Rval [bvlSem.Unit],t0) := by
    rw [ev_op,ev_var,if_pos (by simp)]
    have hv : EL 1 [bvlSem.Unit,bvlSem.v.RefPtr True 0] = .RefPtr True 0 := rfl
    rw [hv]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append]
    simp only [bviSem.do_app,bviSem.do_app_aux,reduceCtorEq,if_false,if_true]
    rw [ht]
    rfl
  have e4 := call_caught start t0 [bvlSem.Unit,bvlSem.Unit,.RefPtr True 0]
  rw [ev_call,ev_nil]
  simp only [reduceCtorEq,false_and,if_false,if_true]
  have hfind : bvlSem.find_code (some bvl_to_bvi.InitGlobals_location) ([] : List bvlSem.v)
      (bviSem.initial_state ffi0 (sptree.fromAList (bvl_to_bvi.stubs start kk ++ code)) co cc pe aw (k+1)).code =
      some ([],(bvl_to_bvi.InitGlobals_code start kk).2) := by
    simp only [bvlSem.find_code]
    rw [show (bviSem.initial_state ffi0 (sptree.fromAList (bvl_to_bvi.stubs start kk ++ code)) co cc pe aw (k+1)).code
      = sptree.fromAList (bvl_to_bvi.stubs start kk ++ code) from rfl,stub_look]
    rfl
  rw [hfind]
  dsimp only
  have hck : ¬ (bviSem.initial_state ffi0
      (sptree.fromAList (bvl_to_bvi.stubs start kk ++ code)) co cc pe aw (k+1)).clock < 0+1 :=
    show ¬ k+1 < 0+1 by omega
  rw [if_neg hck]
  have hs0 : bviSem.dec_clock (0+1) (bviSem.initial_state ffi0
      (sptree.fromAList (bvl_to_bvi.stubs start kk ++ code)) co cc pe aw (k+1)) = s0 := rfl
  have hrun : bviSem.evaluate ([(bvl_to_bvi.InitGlobals_code start kk).2],[],s0) =
      (caught (bviSem.evaluate ([.Call 0 (some start) [] none],[],t0)).1,
       (bviSem.evaluate ([.Call 0 (some start) [] none],[],t0)).2) := by
    rw [hcode,ev_let,e1]
    dsimp only
    rw [List.append_nil,ev_let,e2]
    dsimp only
    rw [ev_let,List.singleton_append,e3]
    exact e4.1
  rw [hs0,hrun]
  have h5 := e4.2
  generalize caught (bviSem.evaluate ([.Call 0 (some start) [] none],[],t0)).1 = r at h5
  rcases r with v | (e | a)
  · rfl
  · exact absurd rfl (h5 e)
  · rfl

end Aux.M11PartF
