import CakeML.Translator.Monadic.MlMonadTranslatorBase
import CakeML.Characteristic.CfApp
namespace Aux.M6PartA
open HOL mlstring ast «namespace» semanticPrimitives ml_prog cfHeapsBase cfStore cfApp set_sep evaluate ml_monad_translatorBase
open ml_translator hiding Eq And
open Classical
set_option maxHeartbeats 1000000
variable {φ : Type}

theorem lookupWrite (env : sem_env v) (n m : mlstring) (x : v) :
    nsLookup (write n x env).v (Short m) =
      if n = m then some x else nsLookup env.v (Short m) := by
  rcases env with ⟨⟨_,_⟩,_⟩
  simp [write, nsBind, nsLookup, ALOOKUP]

theorem deref (p : ffi_proj φ) (env : sem_env v) (n : mlstring) (rv xv : v) :
    app_basic p (Closure env n (App Opderef [Var (Short n)])) rv (REF rv xv)
      (POSTv fun y => STAR (set_sep.cond (xv = y)) (REF rv xv)) := by
  intro i k s hs hi
  obtain ⟨l, _, _, _, ⟨_, rfl⟩, _⟩ := (show ∃ l, STAR (set_sep.cond (rv = Loc True l)) (cell l (Refv xv)) i from hi)
  have h : STAR (REF (Loc True l) xv) (fun h => h = k) (st2heap p s) := ⟨i,k,hs,hi,rfl⟩
  have hl := store2heap_IN_LENGTH _ _ _ (st2heap_REF_MEM _ _ _ _ _ h)
  have he := STATE_EXTRACT_FROM_HPROP_REF _ _ _ _ _ h []
  rw [List.append_nil] at he
  refine ⟨write n (Loc True l) env, App Opderef [Var (Short n)], .Val xv, i, EMPTY, _,
    SPLIT3_of_SPLIT_emp3 _ _ _ hs, ?_, ?_, ?_⟩
  · simp [do_opapp, write]
  · exact ⟨EMPTY,i,(SPLIT_emp1 _ _).2 rfl,⟨rfl,rfl⟩,hi⟩
  · refine ⟨s.clock,s,?_,rfl,rfl,rfl⟩
    unfold evaluate_ck
    rw [evaluate.eq_9]
    have hdo : do_app (s.refs, s.ffi) Opderef [Loc True l] = some ((s.refs,s.ffi), Rval xv) := by
      change (match store_lookup l s.refs with
        | some (Refv x) => some ((s.refs,s.ffi), Rval x)
        | _ => none) = _
      simp [store_lookup, hl, he]
    have hv : evaluate s (write n (Loc True l) env) [Var (Short n)] = (s,Rval [Loc True l]) := by
      rw [show Var (Short n) = Ident (Short n) from rfl, evaluate.eq_7, lookupWrite, if_pos rfl]
    rw [show REVERSE [Var (Short n)] = [Var (Short n)] by simp [REVERSE], hv]
    simp [REVERSE, fix_clock, hdo, list_result]

theorem assign (p : ffi_proj φ) (env : sem_env v) (n m : mlstring) (hne : m ≠ n) (rv xv yv : v) :
    app p (Closure env n (Fun m (App Opassign [Var (Short n), Var (Short m)]))) [rv,yv] (REF rv xv)
      (POSTv fun w => STAR (set_sep.cond (UNIT_TYPE () w)) (REF rv yv)) := by
  rw [app]
  intro i k s hs hi
  let body := App Opassign [Var (Short n), Var (Short m)]
  refine ⟨write n rv env, Fun m body, .Val (Closure (write n rv env) m body), i, EMPTY, _,
    SPLIT3_of_SPLIT_emp3 _ _ _ hs, by simp [do_opapp,write,body], ?_, ?_⟩
  · refine ⟨REF rv xv,i,EMPTY,(SPLIT_emp2 _ _).2 rfl,hi,rfl,?_⟩
    rw [app]
    intro i k s hs hi
    obtain ⟨l, _, _, _, ⟨_, rfl⟩, _⟩ := (show ∃ l, STAR (set_sep.cond (rv = Loc True l)) (cell l (Refv xv)) i from hi)
    have h : STAR (REF (Loc True l) xv) (fun h => h = k) (st2heap p s) := ⟨i,k,hs,hi,rfl⟩
    have hl := store2heap_IN_LENGTH _ _ _ (st2heap_REF_MEM _ _ _ _ _ h)
    have he := STATE_EXTRACT_FROM_HPROP_REF _ _ _ _ _ h []
    rw [List.append_nil] at he

    obtain ⟨j,k',hs',hj,rfl⟩ := STATE_UPDATE_HPROP_REF _ _ _ _ _ yv h
    refine ⟨write m yv (write n (Loc True l) env), body, .Val (Conv none []), j, EMPTY, _,
      SPLIT3_of_SPLIT_emp3 _ _ _ hs', by simp [do_opapp,write], ?_, ?_⟩
    · exact ⟨EMPTY,j,(SPLIT_emp1 _ _).2 rfl,⟨rfl,rfl⟩,hj⟩
    · refine ⟨s.clock,{s with refs := LUPDATE (Refv yv) l s.refs},?_,rfl,rfl,rfl⟩
      unfold evaluate_ck body
      rw [evaluate.eq_9]
      have hdo : do_app (s.refs, s.ffi) Opassign [Loc True l,yv] =
          some ((LUPDATE (Refv yv) l s.refs,s.ffi), Rval (Conv none [])) := by
        change (match store_assign l (Refv yv) s.refs with
          | some rs => some ((rs,s.ffi), Rval (Conv none []))
          | none => none) = _
        simp [store_assign, hl, he, store_v_same_type]
      have hv : evaluate s (write m yv (write n (Loc True l) env)) [Var (Short m),Var (Short n)] = (s,Rval [yv,Loc True l]) := by
        unfold Var
        rw [evaluate.eq_2, evaluate.eq_7, lookupWrite, if_pos rfl]
        simp [fix_clock]
        rw [evaluate.eq_7, lookupWrite, if_neg hne, lookupWrite, if_pos rfl]
        rfl
      rw [show REVERSE [Var (Short n),Var (Short m)] = [Var (Short m),Var (Short n)] by simp [REVERSE], hv]
      simp [REVERSE, fix_clock, hdo, list_result]
  · exact ⟨s.clock,s,evaluate.eq_8 _ _ _ _,rfl,rfl,rfl⟩
end Aux.M6PartA
