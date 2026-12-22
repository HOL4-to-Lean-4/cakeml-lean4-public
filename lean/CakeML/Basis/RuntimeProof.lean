import CakeML.Characteristic.CfMain
import CakeML.Characteristic.CfLetAuto
import CakeML.Translator.MlTranslator
import CakeML.Basis.Pure.Mlstring
import CakeML.Basis.RuntimeFFI
import CakeML.Basis.RuntimeProg

noncomputable section
open Classical
namespace RuntimeProof
open HOL cfHeapsBase mlstring
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: RUNTIME = IOx runtime_ffi_part () -/
def RUNTIME := IOx runtimeFFI.runtime_ffi_part ()


/- HOL4: FFI_part_hprop RUNTIME -/
theorem RUNTIME_FFI_part_hprop : cfMain.FFI_part_hprop RUNTIME := by
  rintro h ⟨events,a,b,⟨he,_⟩,ha,_⟩
  rw [← he]
  unfold set_sep.one at ha
  rw [ha]
  exact ⟨_,_,_,_,Or.inl (Or.inl rfl)⟩

end RuntimeProof

namespace Aux.M6PartB
open ffi RuntimeProof RuntimeProg cf Aux.M5PartD Classical HOL mlstring ast «namespace» semanticPrimitives evaluate ml_prog std_prelude cfDiv cfHeapsBase cfApp cfStore cfNormalise set_sep
variable {φ : Type}

theorem exitOracle (p : ffi_proj φ) (s : state φ) (i k : heap) (bs : List word8)
    (hs : SPLIT (st2heap p s) (i,k)) (hi : RUNTIME i) :
    call_FFI s.ffi (ExtCall (mlit "exit")) [] bs =
      FFI_final (Final_event (ExtCall (mlit "exit")) [] bs FFI_diverged) := by
  obtain ⟨ev,hev⟩ := hi
  rw [Aux.M5PartB.starComm] at hev
  have mem := starMem p s _ i k _ hs hev
  rcases mem with hm|hm
  · exact False.elim (FFI_part_NOT_IN_store2heap_aux _ _ _ _ _ _ hm)
  obtain ⟨ok,part,_⟩ := (ffiSpec _ _ _ _ _ _).mp hm
  have he : s.ffi.oracle (ExtCall (mlit "exit")) s.ffi.ffi_state [] bs = Oracle_final FFI_diverged := by
    refine ok.2.2.2.1 _ _ _ _ _ _ ⟨part,by simp [runtimeFFI.runtime_ffi_part],?_⟩
    simp [mk_ffi_next,runtimeFFI.runtime_ffi_part,ALOOKUP,runtimeFFI.decode,runtimeFFI.ffi_exit,
      ffi_resultMAP]
  rw [call_FFI,if_pos (by intro he; cases he),he]

theorem exitEval (e : sem_env v) (s : state φ) (i : Int)
    (hl : nsLookup e.v (Short (mlit "i")) = some (Litv (IntLit i)))
    (hlook : store_lookup (LENGTH s.refs) (s.refs ++ [W8array [i2w i]]) = some (W8array [i2w i]))
    (ho : call_FFI s.ffi (ExtCall (mlit "exit")) [] [i2w i] =
      FFI_final (Final_event (ExtCall (mlit "exit")) [] [i2w i] FFI_diverged)) :
    evaluate.evaluate s e [ast.Let (some (mlit "y")) (ast.App (ast.FromTo IntT (WordT W8)) [ast.Var (Short (mlit "i"))]) (ast.Let (some (mlit "x")) (ast.App Aw8alloc [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "y"))]) (ast.App (FFI (mlit "exit")) [ast.Lit (ast.StrLit (mlit "")), ast.Var (Short (mlit "x"))]))] =
    ({s with refs := s.refs ++ [W8array [i2w i]]},
      Rerr (Rabort (Rffi_error (Final_event (ExtCall (mlit "exit")) [] [i2w i] FFI_diverged)))) := by
  have hv := exp2v_list_evaluate [Var (Short (mlit "i"))] [Litv (IntLit i)] e s
    (by simp [exp2v_list,exp2v,hl])
  have op : do_app (s.refs,s.ffi) (FromTo IntT (WordT W8)) [Litv (IntLit i)] =
      some ((s.refs,s.ffi),Rval (Litv (Word8 (i2w i)))) := by
    apply (Aux.caseFromTo _ _ _ _ _).mpr
    exact ⟨_,_,_,[],rfl,rfl,Or.inr ⟨Sum.inr (Litv (Word8 (i2w i))),rfl,by simp [do_conversion,the_Litv_IntLit],rfl⟩,by simp [check_type]⟩
  have ev1 : evaluate.evaluate s e [App (FromTo IntT (WordT W8)) [Var (Short (mlit "i"))]] =
      (s,Rval [Litv (Word8 (i2w i))]) := by
    rw [evaluate.evaluate.eq_9,
      show REVERSE [Var (Short (mlit "i"))] = [Var (Short (mlit "i"))] from rfl,hv]
    simp [fix_clock,op,list_result,REVERSE]
  let e' : sem_env v := {e with v := nsOptBind (some (mlit "y")) (Litv (Word8 (i2w i))) e.v}
  have h2 := exp2v_list_evaluate [Var (Short (mlit "y")),Lit (IntLit 1)]
    [Litv (Word8 (i2w i)),Litv (IntLit 1)] e' s (by
      cases e with | mk vs c => cases vs; simp [e',nsOptBind,exp2v_list,exp2v,nsBind,nsLookup,ALOOKUP])
  have ha : do_app (s.refs,s.ffi) Aw8alloc [Litv (IntLit 1),Litv (Word8 (i2w i))] =
      some ((s.refs ++ [W8array [i2w i]],s.ffi),Rval (Loc True (LENGTH s.refs))) := by
    have one : Num 1 = 1 := by
      have h1 : (1 : Int) = ↑(Num 1) := Classical.epsilon_spec (p := fun n : Nat => (1 : Int) = ↑n) ⟨1,rfl⟩
      omega
    delta do_app
    simp [absNum,one,store_alloc,REPLICATE]
  have ev2 : evaluate.evaluate s e' [App Aw8alloc [Lit (IntLit 1),Var (Short (mlit "y"))]] =
      ({s with refs := s.refs ++ [W8array [i2w i]]},Rval [Loc True (LENGTH s.refs)]) := by
    rw [evaluate.evaluate.eq_9,
      show REVERSE [Lit (IntLit 1),Var (Short (mlit "y"))] = [Var (Short (mlit "y")),Lit (IntLit 1)] from rfl,h2]
    simp [fix_clock,
      show REVERSE [Litv (Word8 (i2w i)),Litv (IntLit 1)] = [Litv (IntLit 1),Litv (Word8 (i2w i))] from rfl,
      ha,list_result]
  rw [evaluate.evaluate.eq_13,(fix_clock_evaluate _ _ _ []).1,ev1]
  simp only [HD]
  rw [evaluate.evaluate.eq_13,(fix_clock_evaluate _ _ _ []).1,ev2]
  simp only [HD]
  apply ffiEval _ _ _ _ _ (Litv (StrLit (mlit ""))) (Loc True (LENGTH s.refs)) rfl _
    _ _ (Rerr (Rabort (Rffi_error (Final_event (ExtCall (mlit "exit")) [] [i2w i] FFI_diverged))))
  · rw [ffiOp]; simp only [hlook,show MAP (n2w ∘ ORD) (explode (mlit "")) = ([] : List word8) from rfl,ho]
  · cases e with | mk vs c => cases vs; simp [exp2v,nsOptBind,nsBind,nsLookup,ALOOKUP]

end Aux.M6PartB

namespace RuntimeProof
open HOL cfHeapsBase mlstring
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

open Aux.M6PartB Aux.M5PartD cfStore RuntimeProg cfApp semanticPrimitives set_sep ast «namespace» in
/- HOL4: INT i iv ==>
   app (p:'ffi ffi_proj) Runtime_exit_v [iv]
     (RUNTIME)
     (POSTf n. λc b. RUNTIME * &(n = «exit» /\ c = [] /\ b = [i2w i])) -/
theorem Runtime_exit_spec (i : Int) (iv : semanticPrimitives.v) (p : ffi_proj φ) :
    ml_translator.INT i iv →
    cfApp.app p RuntimeProg.Runtime_exit_v [iv] RUNTIME
      (POSTf fun n c b => set_sep.STAR RUNTIME
        (set_sep.cond (n = mlit "exit" ∧ c = [] ∧ b = [i2w i]))) := by
  intro h
  unfold ml_translator.INT at h
  subst iv
  rw [app]
  intro j k s hs hi
  have ho := exitOracle p s j k [i2w i] hs hi
  obtain ⟨l,hl,hown⟩ := allocCell (H := RUNTIME) hs hi (W8array [i2w i])
  obtain ⟨m,hm,hlook⟩ := readCell hl hown
  cases hm
  obtain ⟨a,b,hab,ha,_⟩ := hown
  have sp : SPLIT3 (st2heap p {s with refs := s.refs ++ [W8array [i2w i]]}) (a,k,b) := by
    apply SPLIT3_swap23
    refine ⟨hab.1 ▸ hl.1,hab.2,?_,?_⟩
    all_goals
      funext x
      apply propext
      constructor
      · rintro ⟨hx,hk⟩
        have bad : INTER l k x := ⟨by rw [← hab.1]; first | exact Or.inl hx | exact Or.inr hx,hk⟩
        rw [show INTER l k = EMPTY from hl.2] at bad
        exact bad
      · exact fun h => False.elim h
  simp only [Runtime_exit_v,do_opapp,ALL_DISTINCT,MAP,List.map_cons,List.map_nil,find_recfun]
  simp
  refine ⟨_,_,FFIDiv (mlit "exit") [] [i2w i],a,b,_,sp,⟨rfl,rfl⟩,?_,s.clock,{s with refs := s.refs ++ [W8array [i2w i]]},?_,rfl,rfl,rfl⟩
  · exact ⟨a,EMPTY,(SPLIT_emp2 _ _).mpr rfl,ha,rfl,rfl,rfl,rfl⟩
  · refine exitEval _ s i ?_ hlook ho
    simp only [ml_translator.INT_v]
    apply (show ∀ vs : env_val, nsLookup (nsBind (mlit "i") (Litv (IntLit i)) vs)
      (Short (mlit "i")) = some (Litv (IntLit i)) by
        intro vs; cases vs; simp [nsBind,nsLookup,ALOOKUP])

/- HOL4: UNIT_TYPE u uv ==>
   app (p:'ffi ffi_proj) ^(fetch_v "Runtime.abort" st) [uv]
     (RUNTIME)
     (POSTf n. λc b. RUNTIME * &(n = «exit» /\ c = [] /\ b = [1w])) -/
theorem Runtime_abort_spec (u : Unit) (uv : semanticPrimitives.v) (p : ffi_proj φ) :
    ml_translator.UNIT_TYPE u uv →
    cfApp.app p RuntimeProg.Runtime_abort_v [uv] RUNTIME
      (POSTf fun n c b => set_sep.STAR RUNTIME
        (set_sep.cond (n = mlit "exit" ∧ c = [] ∧ b = [(1 : word8)]))) := by
  intro h
  unfold ml_translator.UNIT_TYPE at h
  subst uv
  have spec := Runtime_exit_spec 1 (semanticPrimitives.Litv (ast.IntLit 1)) p rfl
  rw [cfApp.app] at spec ⊢
  intro i k s hs hi
  obtain ⟨e,a,r,j,g,t,sp,op,post,ev⟩ := spec i k s hs hi
  have hr : r = FFIDiv (mlit "exit") [] [i2w 1] := by
    cases r <;> simp [POSTf, POST, set_sep.cond] at post
    obtain ⟨_,_,_,_,_,rfl,rfl,rfl⟩ := post
    rfl
  subst r
  obtain ⟨n,z,hz,ht,hx,hh⟩ := ev
  have one : i2w 1 = (1 : word8) := by
    have he : Num 1 = 1 := by
      have h1 : (1 : Int) = ↑(Num 1) := Classical.epsilon_spec (p := fun n : Nat => (1 : Int) = ↑n) ⟨1,rfl⟩
      omega
    simp [i2w,he,n2w]
  rw [← one]
  unfold RuntimeProg.Runtime_abort_v
  simp [semanticPrimitives.do_opapp,MAP,ALL_DISTINCT,semanticPrimitives.find_recfun]
  refine ⟨_,_,FFIDiv (mlit "exit") [] [i2w 1],j,g,t,sp,⟨rfl,rfl⟩,post,n+1,z,?_,ht,hx,hh⟩
  unfold cfApp.evaluate_ck
  rw [evaluate.evaluate, (evaluate.fix_clock_evaluate _ _ _ []).1]
  rw [evaluate.evaluate.eq_7]
  have here' (vs : «namespace».«namespace» mlstring mlstring semanticPrimitives.v) (m : mlstring) (x : semanticPrimitives.v) :
      «namespace».nsLookup («namespace».nsBind m x vs) («namespace».Short m) = some x := by
    cases vs; simp [«namespace».nsBind,«namespace».nsLookup,ALOOKUP]
  rw [here']
  simp only [ml_translator.UNIT_v,HD]
  rw [evaluate.evaluate_match.eq_2]
  simp [ALL_DISTINCT,ast.pat_bindings,ast.pats_bindings,semanticPrimitives.pmatch,semanticPrimitives.pmatch_list,semanticPrimitives.can_pmatch_all]
  rw [evaluate.evaluate, (evaluate.fix_clock_evaluate _ _ _ []).1]
  rw [show REVERSE [ast.Var («namespace».Short (mlit "exit")), ast.Lit (ast.IntLit 1)] =
    [ast.Lit (ast.IntLit 1), ast.Var («namespace».Short (mlit "exit"))] by rfl]
  rw [evaluate.evaluate.eq_2, (evaluate.fix_clock_evaluate _ _ _ []).1,evaluate.evaluate]
  simp only [HD]
  rw [evaluate.evaluate.eq_7]
  have lookup (xs : List (ast.varN × semanticPrimitives.v)) (ms : List (ast.modN × «namespace».«namespace» ast.modN ast.varN semanticPrimitives.v)) (a b : semanticPrimitives.v) :
      «namespace».nsLookup («namespace».Bind ((mlit "u",a)::(mlit "abort",b)::
        (mlit "exit",RuntimeProg.Runtime_exit_v)::xs) ms) («namespace».Short (mlit "exit")) =
        some RuntimeProg.Runtime_exit_v := by
    have ne : mlit "u" ≠ mlit "exit" := by
      intro h
      have z := congrArg (fun (v : mlstring) => match v with | .implode l => l.length) h
      exact absurd (show 1 = 4 from z) (by decide)
    have ne' : mlit "abort" ≠ mlit "exit" := by
      intro h
      have z := congrArg (fun (v : mlstring) => match v with | .implode l => l.length) h
      exact absurd (show 5 = 4 from z) (by decide)
    simp [«namespace».nsLookup,ALOOKUP,ne,ne']
  generalize he : «namespace».nsLookup _ («namespace».Short (mlit "exit")) = v'
  have hv : v' = some RuntimeProg.Runtime_exit_v := by
    rw [← he]
    apply lookup
  rw [hv]
  simp [REVERSE,op]
  exact hz

/- HOL4: !cl1 cl2. HPROP_INJ (RUNTIME) (RUNTIME) (T) -/
theorem RUNTIME_HPROP_INJ : ∀ (_cl1 : α) (_cl2 : β), cfLetAuto.HPROP_INJ RUNTIME RUNTIME True := by
  intro a b s _ g t _
  constructor
  · intro h
    exact ⟨EMPTY,s,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,trivial⟩,h⟩
  · rintro ⟨x,y,hs,⟨hx,_⟩,hy⟩
    subst x
    exact (SPLIT_emp1 _ _ |>.mp hs) ▸ hy

end RuntimeProof
